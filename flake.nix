{
  nixConfig = {
    extra-substituters = [
      "https://wvhulle.cachix.org"
    ];
    extra-trusted-public-keys = [
      "wvhulle.cachix.org-1:heXx8DZMiRsKUx6l1TxNoF+Nmtmz66QEdsonQzc1ir0="
    ];
  };

  description = "Lean Prism";

  inputs = {
    lean4.url = "github:wvhulle/lean4";
    lean4-nix.url = "github:lenianiva/lean4-nix";
    nixpkgs.follows = "lean4-nix/nixpkgs";
  };

  outputs =
    {
      nixpkgs,
      lean4,
      lean4-nix,
      ...
    }:
    let
      system = "x86_64-linux";

      pluginFileName = "liblean_x2dprism_LeanPrism_shared.so";

      pkgs = import nixpkgs { inherit system; };

      forkLean = lean4.packages.${system}.lake;

      lake2nix = pkgs.callPackage lean4-nix.lake {
        lean.lean-all = forkLean;
      };

      lakeDeps = lake2nix.buildDeps { src = ./.; };

      buildLakeTargets =
        {
          name,
          targets,
          lakeArtifacts ? null,
          afterBuild ? "",
        }:
        lake2nix.mkPackage (
          {
            inherit name lakeDeps;
            src = ./.;
            installArtifacts = true;
            buildPhase = ''
              runHook preBuild
              lake build ${targets}
              ${afterBuild}
              runHook postBuild
            '';
          }
          // pkgs.lib.optionalAttrs (lakeArtifacts != null) { inherit lakeArtifacts; }
        );

      lean-prism-library = buildLakeTargets {
        name = "lean-prism-library";
        targets = "LeanPrism";
      };

      lean-prism-executable-and-server-plugin = buildLakeTargets {
        name = "lean-prism-executable-and-server-plugin";
        targets = "lean-prism lean-server-plugin";
        lakeArtifacts = lean-prism-library;
      };

      lean-prism = pkgs.runCommand "lean-prism" { meta.mainProgram = "lean-prism"; } ''
        install -Dm755 ${lean-prism-executable-and-server-plugin}/.lake/build/bin/lean-prism $out/bin/lean-prism
        install -Dm644 ${lean-prism-executable-and-server-plugin}/.lake/build/lib/${pluginFileName} $out/lib/${pluginFileName}
      '';

      print-proof-graph-json = buildLakeTargets {
        name = "print-proof-graph-json";
        targets = "print-proof-graph-json";
        lakeArtifacts = lean-prism-library;
      };

      lean-prism-unit-tests = buildLakeTargets {
        name = "lean-prism-unit-tests";
        targets = "lean-prism-unit-tests";
        lakeArtifacts = lean-prism-library;
        afterBuild = "lake test";
      };
    in
    {
      packages.${system} = {
        inherit lean-prism-library lean-prism print-proof-graph-json;
        default = lean-prism;
      };

      checks.${system} = {
        inherit
          lean-prism-library
          lean-prism
          print-proof-graph-json
          lean-prism-unit-tests
          ;
      };

      devShells.${system} = rec {
        managed-fork = pkgs.mkShell {
          packages = [ forkLean ];
        };

        unmanaged-vanilla = pkgs.mkShell {
          packages = [ pkgs.elan ];
        };

        unmanaged-fork = pkgs.mkShell {
          packages = with pkgs; [
            gcc
            llvmPackages.bintools
          ];

          shellHook = ''
            export ELAN=""
            export PATH="$PWD/../lean4/build/release/bin:$PATH"
          '';
        };

        default = unmanaged-fork;
      };
    };
}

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
      pkgs = import nixpkgs { inherit system; };

      forkLean = lean4.packages.${system}.lake;

      lake2nix = pkgs.callPackage lean4-nix.lake {
        lean.lean-all = forkLean;
      };

      lakeDeps = lake2nix.buildDeps { src = ./.; };

      buildLakeTargets =
        {
          name,
          lakeCommand,
          lakeArtifacts ? null,
        }:
        lake2nix.mkPackage (
          {
            inherit name lakeDeps;
            src = ./.;
            installArtifacts = true;
            buildPhase = ''
              runHook preBuild
              ${lakeCommand}
              runHook postBuild
            '';
          }
          // pkgs.lib.optionalAttrs (lakeArtifacts != null) { inherit lakeArtifacts; }
        );

      library = buildLakeTargets {
        name = "lean-prism-library";
        lakeCommand = "lake build LeanPrism";
      };

      server = buildLakeTargets {
        name = "lean-prism-server";
        lakeCommand = "lake build lean-prism";
        lakeArtifacts = library;
      };

      print-json = buildLakeTargets {
        name = "lean-prism-print-json";
        lakeCommand = "lake build print-json";
        lakeArtifacts = library;
      };

      unit-tests = buildLakeTargets {
        name = "lean-prism-unit-tests";
        lakeCommand = "lake test";
        lakeArtifacts = library;
      };
    in
    {
      packages.${system} = {
        inherit library server print-json;
        default = server;
      };

      checks.${system} = {
        build-library = library;
        build-server = server;
        build-print-json = print-json;
        inherit unit-tests;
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

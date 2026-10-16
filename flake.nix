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
    lean4-nix.url = "github:lenianiva/lean4-nix";
    nixpkgs.follows = "lean4-nix/nixpkgs";
  };

  outputs =
    {
      nixpkgs,
      lean4-nix,
      ...
    }:
    let
      system = "x86_64-linux";

      toolchainTag = builtins.head (
        builtins.match "[[:space:]]*leanprover/lean4:([^[:space:]]+)[[:space:]]*" (
          builtins.readFile ./lean-toolchain
        )
      );

      vendoredManifestOverlay =
        manifest: final: prev:
        (manifest.overlay final prev)
        // {
          lean = (final.callPackage "${lean4-nix}/lib/toolchain.nix" { }).fetchBinaryLean manifest;
        };

      leanOverlay =
        if lean4-nix.tags ? ${toolchainTag} then
          lean4-nix.readToolchainFile ./lean-toolchain
        else
          vendoredManifestOverlay (import ./lean-toolchain-manifests/${toolchainTag}.nix lean4-nix);

      pkgs = import nixpkgs {
        inherit system;
        overlays = [ leanOverlay ];
      };

      lake2nix = pkgs.callPackage lean4-nix.lake { };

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
        managed-stock = pkgs.mkShell {
          packages = [ pkgs.lean.lean-all ];
        };

        unmanaged-vanilla = pkgs.mkShell {
          packages = [ pkgs.elan ];
        };

        default = unmanaged-vanilla;
      };
    };
}

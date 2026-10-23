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
    weir.url = "git+https://codeberg.org/wvhulle/weir";
  };

  outputs =
    {
      nixpkgs,
      lean4-nix,
      weir,
      ...
    }:
    let
      system = "x86_64-linux";

      pluginFileName = "liblean_x2dprism_LeanPrism_shared.so";

      inherit
        (weir.lib.leanProject {
          src = ./.;
          inherit nixpkgs lean4-nix system;
        })
        pkgs
        buildLakeTargets
        ;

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

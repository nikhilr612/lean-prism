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
    lean-prism-lean-v4-31-0 = {
      url = "git+https://codeberg.org/wvhulle/lean-prism?ref=lean/v4.31.0";
      inputs.lean4-nix.follows = "lean4-nix";
      inputs.weir.follows = "weir";
    };
    lean-prism-lean-v4-33-0 = {
      url = "git+https://codeberg.org/wvhulle/lean-prism?ref=lean/v4.33.0";
      inputs.lean4-nix.follows = "lean4-nix";
      inputs.weir.follows = "weir";
    };
  };

  outputs =
    {
      nixpkgs,
      lean4-nix,
      weir,
      ...
    }@inputs:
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

      lean-prism = weir.lib.bundleReleasePlugins pkgs {
        name = "lean-prism";
        lakeBuild = lean-prism-executable-and-server-plugin;
        inherit pluginFileName;
        releases = with inputs; [
          lean-prism-lean-v4-31-0
          lean-prism-lean-v4-33-0
        ];
      };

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

      apps.${system} = import ./nix/ci-tasks.nix {
        inherit pkgs;
        mkApp = drv: {
          type = "app";
          program = pkgs.lib.getExe drv;
        };
      };

      devShells.${system} = rec {
        managed-stock = pkgs.mkShell {
          packages = [ pkgs.lean.lean-all ];
        };

        unmanaged-vanilla = pkgs.mkShell {
          packages = [ pkgs.elan ];
        };

        default = managed-stock;
      };
    };
}

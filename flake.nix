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
    lean-prism-lean-v4-31-0.url = "git+https://codeberg.org/wvhulle/lean-prism?ref=lean/v4.31.0";
    lean-prism-lean-v4-33-0.url = "git+https://codeberg.org/wvhulle/lean-prism?ref=lean/v4.33.0";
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

      inherit (pkgs) lib;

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

      shellScriptApp = applicationName: applicationDescription: scriptArgs: {
        type = "app";
        meta.description = applicationDescription;
        program = lib.getExe (pkgs.writeShellApplication ({ name = applicationName; } // scriptArgs));
      };

      exportBuiltPathsHook = pkgs.writeShellApplication {
        name = "export-built-paths-hook";
        text = ''
          exported_paths_dir="$CI_WORKSPACE/.nix-built-paths"
          mkdir -p "$exported_paths_dir"
          read -ra built_paths <<< "$OUT_PATHS"
          nix copy --quiet --to "file://$exported_paths_dir?compression=zstd" "''${built_paths[@]}"
          printf '%s\n' "''${built_paths[@]}" >> "$exported_paths_dir/paths.txt"
        '';
      };

      buildAndExportPaths = pkgs.writeShellApplication {
        name = "build-and-export-paths";
        text = ''
          export NIX_CONFIG="''${NIX_CONFIG:-}
          post-build-hook = ${lib.getExe exportBuiltPathsHook}"
          nix build --quiet --print-build-logs --no-link "$@"
        '';
      };

      importExportedPaths = pkgs.writeShellApplication {
        name = "import-exported-paths";
        text = ''
          exported_paths_dir="$CI_WORKSPACE/.nix-built-paths"
          if [[ ! -s "$exported_paths_dir/paths.txt" ]]; then
            echo "No exported paths to import"
            exit 0
          fi
          mapfile -t built_paths < "$exported_paths_dir/paths.txt"
          nix copy --quiet --no-check-sigs --from "file://$exported_paths_dir" "''${built_paths[@]}"
        '';
      };
    in
    {
      packages.${system} = {
        inherit lean-prism-library lean-prism print-proof-graph-json;
        default = lean-prism;
      };

      apps.${system} = {
        build-and-export-paths = {
          type = "app";
          meta.description = "Build flake outputs and export newly built paths to the CI workspace";
          program = lib.getExe buildAndExportPaths;
        };

        build-unless-cached =
          shellScriptApp "build-unless-cached"
            "Build a flake output and export it to the CI workspace unless it is already in Cachix"
            {
              text = ''
                built_output=$(nix eval --quiet --raw "$1.outPath")
                if nix path-info --quiet --store https://wvhulle.cachix.org "$built_output" > /dev/null 2>&1; then
                  echo "$built_output is already in Cachix"
                  exit 0
                fi
                ${lib.getExe buildAndExportPaths} "$1"
              '';
            };

        import-exported-paths = {
          type = "app";
          meta.description = "Import paths exported to the CI workspace by an earlier step";
          program = lib.getExe importExportedPaths;
        };

        upload-exported-paths =
          shellScriptApp "upload-exported-paths"
            "Push paths exported to the CI workspace to the wvhulle Cachix cache"
            {
              runtimeInputs = [ pkgs.cachix ];
              text = ''
                exported_paths_dir="$CI_WORKSPACE/.nix-built-paths"
                if [[ ! -s "$exported_paths_dir/paths.txt" ]]; then
                  echo "No newly built paths to upload"
                  exit 0
                fi
                ${lib.getExe importExportedPaths}
                mapfile -t built_paths < "$exported_paths_dir/paths.txt"
                cachix push wvhulle "''${built_paths[@]}"
              '';
            };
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

        default = managed-stock;
      };
    };
}

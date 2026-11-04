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

      nuScriptTool =
        {
          scriptFile,
          toolName,
          runtimeInputs ? [ ],
          wrapperArgs ? [ ],
        }:
        pkgs.runCommand toolName
          {
            nativeBuildInputs = [ pkgs.makeBinaryWrapper ];
            meta.mainProgram = toolName;
          }
          ''
            makeWrapper ${pkgs.lib.getExe pkgs.nushell} $out/bin/${toolName} \
              --add-flags ${scriptFile} \
              --add-flags ${toolName} \
              ${
                pkgs.lib.optionalString (
                  runtimeInputs != [ ]
                ) "--prefix PATH : ${pkgs.lib.makeBinPath runtimeInputs}"
              } \
              ${pkgs.lib.escapeShellArgs wrapperArgs}
          '';

      nixBuiltPathsTool = toolArgs: nuScriptTool (toolArgs // { scriptFile = ./ci/nix-built-paths.nu; });

      ciTaskTests =
        pkgs.runCommand "lean-prism-ci-task-tests" { nativeBuildInputs = [ pkgs.nushell ]; }
          ''
            nu ${./ci}/test-ci-tasks.nu
            touch $out
          '';

      exportBuiltPathsHook = nixBuiltPathsTool { toolName = "export-built-paths-hook"; };

      exportingBuildTool =
        toolArgs:
        nixBuiltPathsTool (
          toolArgs
          // {
            wrapperArgs = [
              "--set"
              "EXPORT_HOOK_PROGRAM"
              (pkgs.lib.getExe exportBuiltPathsHook)
            ];
          }
        );

      flakeAppFromTool = appDescription: toolDerivation: {
        type = "app";
        meta.description = appDescription;
        program = pkgs.lib.getExe toolDerivation;
      };
    in
    {
      packages.${system} = {
        inherit lean-prism-library lean-prism print-proof-graph-json;
        default = lean-prism;
      };

      apps.${system} = {
        build-and-export-paths =
          flakeAppFromTool "Build flake outputs and export newly built paths to the CI workspace"
            (exportingBuildTool {
              toolName = "build-and-export-paths";
            });
        build-unless-cached =
          flakeAppFromTool
            "Build a flake output and export it to the CI workspace unless it is already in Cachix"
            (exportingBuildTool {
              toolName = "build-unless-cached";
            });
        import-exported-paths =
          flakeAppFromTool "Import paths exported to the CI workspace by an earlier step"
            (nixBuiltPathsTool {
              toolName = "import-exported-paths";
            });
        upload-exported-paths =
          flakeAppFromTool "Push paths exported to the CI workspace to the wvhulle Cachix cache"
            (nixBuiltPathsTool {
              toolName = "upload-exported-paths";
              runtimeInputs = [ pkgs.cachix ];
            });
      };

      checks.${system} = {
        ci-task-tests = ciTaskTests;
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

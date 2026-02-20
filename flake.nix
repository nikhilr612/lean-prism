{
  description = "Lean Prism development environment with sandboxed claude-code";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    jail-nix.url = "sourcehut:~alexdavid/jail.nix";
    # lean4.url = "git+file:///home/wvhulle/Code/lean4";
    lean4.url = "git+file:///home/wvhulle/Code/lean4-formatter";
    lean4-nix.url = "github:lenianiva/lean4-nix";
    tree-sitter-lean.url = "github:wvhulle/tree-sitter-lean";
  };

  outputs =
    {
      self,
      nixpkgs,
      jail-nix,
      lean4,
      lean4-nix,
      tree-sitter-lean,
    }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs {
        inherit system;
        config.allowUnfree = true;
      };
      jail = jail-nix.lib.init pkgs;

      claude-code-sandboxed = jail "claude-code" pkgs.claude-code (
        {
          rw-bind,
          try-rw-bind,
          network,
          mount-cwd,
          noescape,
          ...
        }:
        [
          network
          mount-cwd
          (rw-bind "../lean-tui" "../lean-tui")
          (rw-bind "../lean4" "../lean4")
          (try-rw-bind (noescape "~/.claude") (noescape "~/.claude"))
        ]
      );

      lake2nix = pkgs.callPackage lean4-nix.lake {
        lean = {
          lean-all = lean4.packages.${system}.lake;
        };
      };

      tree-sitter-lean-grammar = tree-sitter-lean.packages.${system}.default;

      yamlFormat = pkgs.formats.yaml { };

      sgconfigFile = yamlFormat.generate "sgconfig.yml" {
        ruleDirs = [ "rules" ];
        testConfigs = [ { testDir = "rule-tests"; } ];
        customLanguages.lean = {
          libraryPath = "${tree-sitter-lean-grammar}/lean.so";
          extensions = [ "lean" ];
          expandoChar = "_";
        };
      };
    in
    {
      packages.${system}.default = lake2nix.mkPackage {
        name = "lean-prism";
        src = ./.;
      };

      devShells.${system} = {
        default = pkgs.mkShell {
          packages = with pkgs; [
            claude-code-sandboxed
            lean4.packages.${system}.lake
            ast-grep
          ];

          shellHook = ''
            ln -sf ${sgconfigFile} sgconfig.yml
          '';
        };

        # Use locally-built lean4-formatter — no flake rebuild on source changes.
        # Requires: make -j -C ../lean4-formatter/build/release
        local = pkgs.mkShell {
          packages = with pkgs; [
            claude-code-sandboxed
            ast-grep
            gcc
            llvmPackages.bintools
          ];

          shellHook = ''
            ln -sf ${sgconfigFile} sgconfig.yml
            export PATH="$PWD/../lean4-formatter/build/release/stage1/bin:$PATH"
          '';
        };
      };
    };
}

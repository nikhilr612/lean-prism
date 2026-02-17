{
  description = "Lean Prism development environment with sandboxed claude-code";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    jail-nix.url = "sourcehut:~alexdavid/jail.nix";
    lean4.url = "git+file:///home/wvhulle/Code/lean4";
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

      tree-sitter-lean-grammar = tree-sitter-lean.packages.${system}.grammar;

      yamlFormat = pkgs.formats.yaml { };

      sgconfigFile = yamlFormat.generate "sgconfig.yml" {
        ruleDirs = [ "__PWD__/rules" ];
        testConfigs = [ { testDir = "__PWD__/rule-tests"; } ];
        customLanguages.lean = {
          libraryPath = "${tree-sitter-lean-grammar}/lean.so";
          extensions = [ "lean" ];
          expandoChar = "_";
        };
      };

      sg = pkgs.writeShellScriptBin "sg" ''
        config_file=$(mktemp --suffix=.yml)
        trap "rm -f $config_file" EXIT
        ${pkgs.gnused}/bin/sed "s|__PWD__|$PWD|g" ${sgconfigFile} > "$config_file"
        exec ${pkgs.ast-grep}/bin/ast-grep --config "$config_file" "$@"
      '';
    in
    {
      packages.${system}.default = lake2nix.mkPackage {
        name = "lean-prism";
        src = ./.;
      };

      devShells.${system}.default = pkgs.mkShell {

        packages = [
          claude-code-sandboxed
          lean4.packages.${system}.lake
          sg
        ];
      };
    };
}

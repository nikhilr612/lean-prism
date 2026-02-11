{
  description = "Lean Prism development environment with sandboxed claude-code";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    jail-nix.url = "sourcehut:~alexdavid/jail.nix";
  };

  outputs =
    {
      self,
      nixpkgs,
      jail-nix,
    }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs {
        inherit system;
        config.allowUnfree = true;
      };
      jail = jail-nix.lib.init pkgs;

      # https://alexdav.id/projects/jail-nix/combinators/#try-rw-bind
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
    in
    {
      devShells.${system}.default = pkgs.mkShell {
        packages = [
          claude-code-sandboxed
          pkgs.elan
        ];
      };
    };
}

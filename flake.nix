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
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    lean4.url = "github:wvhulle/lean4";
    lean4-nix.url = "github:lenianiva/lean4-nix";
  };

  outputs =
    {
      self,
      nixpkgs,
      lean4,
      lean4-nix,
    }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; };

      lake2nix = pkgs.callPackage lean4-nix.lake {
        lean = {
          lean-all = lean4.packages.${system}.lake;
        };
      };
    in
    {
      packages.${system}.default = lake2nix.mkPackage {
        name = "lean-prism";
        src = ./.;
      };

      devShells.${system}.default = pkgs.mkShell {
        packages = [
          lean4.packages.${system}.lake
        ];
      };
    };
}

lean4-nix:
(import "${lean4-nix}/manifests/v4.28.0.nix")
// {
  tag = "v4.28.0-rc1";
  rev = "3b0f2862196c6a8af9eb0025ee650252694013dd";
  toolchain = {
    x86_64-linux = {
      url = "https://github.com/leanprover/lean4/releases/download/v4.28.0-rc1/lean-4.28.0-rc1-linux.tar.zst";
      hash = "sha256-o7ATogIz9RhS6+teVJZymKN6/wVVRhcKQPHnkjS7n00=";
    };
  };
}

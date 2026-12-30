{
  description = "Pick your 10 favorite photos out of hundreds";

  inputs.nixpkgs.url = "https://channels.nixos.org/nixpkgs-unstable/nixexprs.tar.zst";

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      each = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
    in {
      packages = each (pkgs: {
        default = pkgs.writeShellApplication {
          name = "photopicker";
          runtimeInputs = [
            (pkgs.python3.withPackages (ps: [ ps.pillow ps.pillow-heif ]))
            pkgs.ffmpeg-headless
          ];
          text = ''exec python3 ${self}/photopicker.py "$@"'';
        };
      });
    };
}

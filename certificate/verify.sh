#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake env lean --version
# The list is embedded with include_str. Re-elaborate our project even after a data-only change.
# Keep the pinned dependencies and their binary caches.
lake clean fermat_even_z_certificate
lake build

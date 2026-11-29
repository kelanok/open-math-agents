#!/usr/bin/env bash
# Invoke through the pinned formal-conjectures project's `lake env`.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
python3 mk.py
python3 - <<'PYHASH'
from pathlib import Path
from hashlib import sha256
assert sha256(Path('FullBridge.lean').read_bytes()).hexdigest() == 'a0235cab2a136ef1f737bb0833f33b85d0f15d7f9c97c84ac9147e5684b68d5f'
PYHASH
lean -j1 -o FullBridge.olean FullBridge.lean
lean -j1 -o Glue.olean Glue.lean
python3 strict75.py
lean -j1 -o Strict75.olean Strict75.lean
if [[ "${1:-}" == smoke ]]; then
  python3 replay.py smoke
else
  python3 replay.py
  python3 finish.py
  lean -j1 Complete.lean
fi

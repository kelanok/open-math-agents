"""Audit the full replay tree and instantiate the strict bound with its root."""
from pathlib import Path
from hashlib import sha256
import re

nodes = Path('nodes').read_bytes()
assert sha256(nodes).hexdigest() == '36dfbdaed178d66e879b4c503f3eb8ea6bcddb24e9b211d930014be486b0424d'
rows = nodes.decode().splitlines()
assert len(rows) == 431865
assert max(int(row.split(' ', 1)[0]) for row in rows) == 45
final = Path('Final.lean').read_text()
root = re.search(r'OMA.from_replay (Replayed\.r\d+)', final).group(1)
module = re.search(r'^import (G\d+)', final).group(1)
Path('Complete.lean').write_text(
    f'import {module}\nimport Strict75\n'
    'theorem OMA.solution :\n'
    '    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2.H3 :=\n'
    f'  OMA.from_replay {root}\n\n'
    'theorem OMA.solution_gap75 (P : Finset ℕ)\n'
    '    (hA : (∀ p ∈ P, p.Prime ∧ 3 < p) ∧ (∑ p ∈ P, (p+1).factorization 3) ≤ 4 ∧\n'
    '      ∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0)\n'
    '    (h23 : 23 ∉ P) (h137 : 137 ∉ P) (h547 : 547 ∉ P)\n'
    '    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h17 : 17 ∉ P)\n'
    '    (hlt : 128 * ∏ p ∈ P, (p+1) < 243 * ∏ p ∈ P, p) :\n'
    '    (2^75+1) * (128 * ∏ p ∈ P, (p+1)) < 2^75 * (243 * ∏ p ∈ P, p) :=\n'
    f'  FeSplit.gap75_of_hard {root} P hA h23 h137 h547 h5 h7 h11 h13 h17 hlt\n\n'
    '#print axioms OMA.solution\n#print axioms OMA.solution_gap75\n'
)
print('Verified replay tree: 431865 states, maximum depth 45, published SHA-256.')

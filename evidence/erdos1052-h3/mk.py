from pathlib import Path
from hashlib import sha256
raw=Path('H4.lean').read_bytes()
assert sha256(raw).hexdigest()=='26c926649a25633b9ae7b5ed65f7dca3cfb09d201f66d01209f19ca257dfb324'
lines=raw.decode().splitlines()
fmt=lambda a,b:'\n'.join(lines[a-7:b-6])+'\n'
header=fmt(7,3596)+'''\n-- The generic abundance verifier above is adapted from PR 89267.
namespace FeCand
open FeCert FeSplit
abbrev C : SharpCheck.Cfg := FeCheck.cfgOf 7 5 75 FeTab.tab_7_5_75
def Q (P : Finset ℕ) : Prop := (P.filter (· ≤ 17) = {5, 7, 11, 13}) ∧ True
'''
header+=fmt(3606,3611)
body='''
def hard : FeFast.State := (8064, 5005, [13,11,5], 13, 2)
def skip17 : FeFast.State := (145152, 85085, [17,13,11,5], 17, 4)
def x1 : FeFast.State := (10368,6545,[17,11,7,5],17,4)
def x2 : FeFast.State := (11520,7315,[19,11,7],19,2)
def x3 : FeFast.State := (672,455,[13,5],13,1)
def x4 : FeFast.State := (864,595,[17,7,5],17,3)
theorem out0 : RefutedP Q C skip17 := excl_le (fun P h => h.1) (by decide) (by decide +kernel)
theorem out1 : RefutedP Q C x1 := excl_le (fun P h => h.1) (by decide) (by decide +kernel)
theorem out2 : RefutedP Q C x2 := excl_gt (fun P h => h.1) (by decide) (by decide +kernel)
theorem out3 : RefutedP Q C x3 := excl_le (fun P h => h.1) (by decide) (by decide +kernel)
theorem out4 : RefutedP Q C x4 := excl_le (fun P h => h.1) (by decide) (by decide +kernel)
theorem nearRoot : ck [hard,x1,x2,x3,x4] FeCheck.rootState ≠ 0 := by decide +kernel

theorem root_of_computation (h : ck [skip17] hard ≠ 0) : RefutedP Q (oddCfg 7 5 75) FeCheck.rootState := by
  unfold FeCert.oddCfg
  rw [FeTab.tab_7_5_75_ok]
  exact refP nearRoot ⟨refP h ⟨out0,trivial⟩,out1,out2,out3,out4,trivial⟩
end FeCand
'''
last=fmt(3688,len(lines)+6).replace('.H4','.H3').replace("theorem OMA.solution :", "theorem OMA.solution_of_checked (h : FeCand.ck [FeCand.skip17] FeCand.hard ≠ 0) :").replace("FeCand.root'","(FeCand.root_of_computation h)").replace('exact cases17 ⟨q, by omega⟩ hp hgt','rcases cases17 ⟨q, by omega⟩ hp hgt with h | h | h | h | h\n    · exact Or.inl h\n    · exact Or.inr (Or.inl h)\n    · exact Or.inr (Or.inr (Or.inl h))\n    · exact Or.inr (Or.inr (Or.inr h))\n    · exact False.elim (h17 (h ▸ hq))').replace('(rfl | rfl | rfl | rfl | rfl)','(rfl | rfl | rfl | rfl)')
Path('FullBridge.lean').write_text(header+body+last)
glue=body[body.index('theorem root_of_computation'):].replace('theorem root_of_computation (h : ck [skip17] hard ≠ 0)', 'theorem recombine (h : RefutedP Q C hard)').replace('refP h ⟨out0,trivial⟩','h')
last=last.replace('solution_of_checked (h : FeCand.ck [FeCand.skip17] FeCand.hard ≠ 0)','from_replay (h : FeSplit.RefutedP FeCand.Q FeCand.C FeCand.hard)').replace('FeCand.root_of_computation','FeCand.recombine')
Path('Glue.lean').write_text('import FullBridge\nnamespace FeCand\nopen FeCert FeSplit\n'+glue+last)

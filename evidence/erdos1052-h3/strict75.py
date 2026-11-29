from pathlib import Path
f=Path('FullBridge.lean').read_text()
g=Path('Glue.lean').read_text()
def between(s,a,b):return s[s.index(a):s.index(b,s.index(a))]
c=between(f,'theorem core_of_not_gap','theorem H2_of_refuted')
c=c.replace('core_of_not_gap','strictCore').replace('(hB : B < 2^128) ','').replace('2^128*(243','B*(243').replace('≤ (2^128+1)','< (B+1)').replace('Nat.cast_le','Nat.cast_lt')
c=c.replace(between(c,"  have hB'","  have htarget"),'')
s=between(f,'theorem gap_of_refutedP','end FeSplit')
s=s.replace('gap_of_refutedP {Q : Finset ℕ → Prop}','gap75_of_hard').replace('RefutedP Q (FeCert.oddCfg 7 5 75) FeCheck.rootState','RefutedP FeCand.Q FeCand.C FeCand.hard').replace('(hQ : Q P)','(h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h17 : 17 ∉ P)').replace('2^128','2^75')
pref=g.split('  refine ⟨?_, trivial⟩')[1].rstrip()
s=s.replace('  obtain ⟨hP', '  have hQ : FeCand.Q P := by\n    refine ⟨?_, trivial⟩\n'+'\n'.join('  '+l for l in pref.splitlines() if l)+'\n  obtain ⟨hP')
s=s.replace(between(s,'  have c :=','  have d :='),'''  have ne : 2^75 * (243 * ∏ p ∈ P,p) ≠ (2^75+1)*(128 * ∏ p ∈ P,(p+1)) := by
    intro eq
    have pp : Nat.Prime 251 := by norm_num
    have hd : 251 ∣ 2^75*(243*∏ p ∈ P,p) := by
      rw [eq]
      exact dvd_mul_of_dvd_left (by decide : 251 ∣ 2^75+1) _
    rw [← Nat.mul_assoc] at hd
    have dv := (pp.dvd_mul.mp hd).resolve_left (by decide : ¬251 ∣ 2^75*243)
    obtain ⟨q,hq,dq⟩ := (_root_.Prime.dvd_finsetProd_iff pp.prime (fun q => q)).mp dv
    have e := ((hP q hq).1.eq_one_or_self_of_dvd 251 dq).resolve_left pp.ne_one
    have h251 : 251 ∈ P := e ▸ hq
    have clash := (Gap50168.labels hr (by decide : Nat.Prime 7) (by decide)).2 13 h13 251 h251 (by decide) (by decide)
    exact (by decide : (13 : ℕ) ≠ 251) clash
  have c := Gap50168.strictCore hP h3 hr hlt (lt_of_le_of_ne hge ne)
''').replace('exact hroot P','exact FeCand.recombine hroot P')
Path('Strict75.lean').write_text('import Glue\n/-! Strict 75-bit product gap. -/\nnamespace Gap50168\nopen OddIndexData (weight spent)\n'+c+'end Gap50168\nnamespace FeSplit\nset_option maxHeartbeats 1500000 in\n'+s+'end FeSplit\n#print axioms FeSplit.gap75_of_hard\n')

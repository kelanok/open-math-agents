import FullBridge
namespace FeCand
open FeCert FeSplit
theorem recombine (h : RefutedP Q C hard) : RefutedP Q (oddCfg 7 5 75) FeCheck.rootState := by
  unfold FeCert.oddCfg
  rw [FeTab.tab_7_5_75_ok]
  exact refP nearRoot ⟨h,out1,out2,out3,out4,trivial⟩
end FeCand
theorem OMA.from_replay (h : FeSplit.RefutedP FeCand.Q FeCand.C FeCand.hard) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2.H3
  intro P hA h23 h137 h547 h5 h7 h11 h13 h17
  dsimp only
  intro hlt
  refine FeSplit.gap_of_refutedP (FeCand.recombine h) P hA h23 h137 h547 ?_ hlt
  refine ⟨?_, trivial⟩
  ext q
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hle⟩
    obtain ⟨hp,hgt⟩ := hA.1 q hq
    have cases17 : ∀ u : Fin 18, u.val.Prime → 3 < u.val →
        u.val = 5 ∨ u.val = 7 ∨ u.val = 11 ∨ u.val = 13 ∨ u.val = 17 := by decide
    rcases cases17 ⟨q, by omega⟩ hp hgt with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact False.elim (h17 (h ▸ hq))
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by assumption, by decide⟩

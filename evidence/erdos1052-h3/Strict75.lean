import Glue
/-! Strict 75-bit product gap. -/
namespace Gap50168
open OddIndexData (weight spent)
theorem strictCore {B : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3<p)
    (h3 : (∑ p ∈ P,(p+1).factorization 3) ≤ 4)
    (hr : ∀ r, 3<r → (∑ p ∈ P,(p+1).factorization r) ≤ if r ∈ P then 1 else 0)
    (hlt : 128*∏ p ∈ P,(p+1) < 243*∏ p ∈ P,p)
    (hge : B*(243*∏ p ∈ P,p) < (B+1)*(128*∏ p ∈ P,(p+1))) :
    Odd23Bridge.Core 7 5 B P := by
  have large {t : ℕ} (ht : t.Prime) (h2 : t ≠ 2) (h3 : t ≠ 3) : 3 < t := by
    have := ht.two_le; omega
  refine ⟨hP, fun p hp t ht h2 h3 hd => (labels hr ht (large ht h2 h3)).1 p hp hd,
    fun t htP p hp q hq hdp hdq => (labels hr (hP t htP).1 (hP t htP).2).2 p hp q hq hdp hdq,
    by unfold spent; omega, ?_⟩

  have hlt' := (Nat.cast_lt (α := ℚ)).mpr hlt
  have hge' := (Nat.cast_lt (α := ℚ)).mpr hge
  push_cast at hlt' hge'
  set D : ℚ := ∏ p ∈ P, (p:ℚ) with hDdef
  set N : ℚ := ∏ p ∈ P, ((p:ℚ)+1) with hNdef
  have hD : 0 < D := Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hw : weight P * D = N := by
    rw [weight, hDdef, hNdef, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
    field_simp
  have htarget : OddIndexStructure.target 7 5 = 243/128 := by
    norm_num [OddIndexStructure.target]
  rw [htarget]
  constructor
  · apply lt_of_mul_lt_mul_right _ hD.le
    rw [mul_assoc ((B:ℚ)+1), hw]
    nlinarith
  · apply lt_of_mul_lt_mul_right _ hD.le
    rw [hw]
    linarith

end Gap50168
namespace FeSplit
set_option maxHeartbeats 1500000 in
theorem gap75_of_hard
    (hroot : RefutedP FeCand.Q FeCand.C FeCand.hard) (P : Finset ℕ)
    (hA : (∀ p ∈ P, p.Prime ∧ 3 < p) ∧ (∑ p ∈ P, (p+1).factorization 3) ≤ 4 ∧
      ∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0)
    (h23 : 23 ∉ P) (h137 : 137 ∉ P) (h547 : 547 ∉ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h17 : 17 ∉ P)
    (hlt : 128 * ∏ p ∈ P, (p+1) < 243 * ∏ p ∈ P, p) :
    (2^75+1) * (128 * ∏ p ∈ P, (p+1)) < 2^75 * (243 * ∏ p ∈ P, p) := by
  have hQ : FeCand.Q P := by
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
  obtain ⟨hP, h3, hr⟩ := hA
  by_contra hge
  push Not at hge
  have ne : 2^75 * (243 * ∏ p ∈ P,p) ≠ (2^75+1)*(128 * ∏ p ∈ P,(p+1)) := by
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
  have d := FeCert.Data.of_core c fun r hr =>
    ⟨fun h => h23 (h ▸ hr), fun h => h137 (h ▸ hr), fun h => h547 (h ▸ hr)⟩
  exact FeCand.recombine hroot P hQ d (FeCert.odd_cuts d (by norm_num)) (FeCert.root_inv d)

end FeSplit
#print axioms FeSplit.gap75_of_hard

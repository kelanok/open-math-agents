import OMAReductions.R_Erdos661_erdos_661_R2

/-!
Reduce the dyadic distance problem to finite searches on rational meshes.
At fixed size, separation and precision, point coordinates and palette entries
range over explicitly bounded finite types. The witnesses can change with the
precision. Uniform separation prevents points from merging in the limit.
-/

namespace OMA.R_Erdos661_erdos_661_R2_H2_R1

open Filter EuclideanGeometry

/-- Compactness turns separately chosen approximate configurations into an exact
one. The labels of the approximate squared distances can change at every scale. -/
def H1 : Prop :=
  ∀ n m : ℕ,
    (∃ σ : ℝ, 0 < σ ∧ ∀ j : ℕ,
      ∃ (p : Fin n ⊕ Fin n → ℝ²) (s : Fin m → ℝ),
        (∀ i, ‖p i‖ ≤ 2) ∧ (∀ i v, i ≠ v → σ ≤ dist (p i) (p v)) ∧
        (∀ l, 0 ≤ s l ∧ s l ≤ 16) ∧
        ∀ i v : Fin n, ∃ l : Fin m,
          |dist (p (.inl i)) (p (.inr v)) ^ 2 - s l| ≤ 1 / ((j : ℝ) + 1)) →
    ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ m

/-- Construct approximate configurations using only finite point and palette
arrays at each precision. All geometric tests are rational inequalities. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    let n := 2 ^ k
    ∃ m L : ℕ, (m : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ)) ∧
      ∀ j : ℕ,
        let q := 16 * (j+1) * (L+1)
        ∃ (z : Fin n ⊕ Fin n → Fin 2 → Fin (q+1)) (s : Fin m → Fin (2*q^2+1)),
          let coord (i : Fin n ⊕ Fin n) (c : Fin 2) := ((z i c).val : ℚ) / q
          let sq (i v : Fin n ⊕ Fin n) :=
            (coord i 0 - coord v 0)^2 + (coord i 1 - coord v 1)^2
          (∀ i v, i ≠ v → (1 / ((L : ℚ)+1))^2 ≤ sq i v) ∧
          ∀ i v : Fin n, ∃ l : Fin m,
            |sq (.inl i) (.inr v) - ((s l).val : ℚ) / (q : ℚ)^2| ≤ 1 / ((j : ℚ)+1)

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R2.H2 := by
  intro compact grids ε hε
  filter_upwards [grids ε hε] with k hk
  obtain ⟨m,L,hm,grid⟩ := hk
  let n := 2^k
  have exactConfig := compact n m
  suffices happrox : ∃ σ : ℝ, 0 < σ ∧ ∀ j : ℕ,
      ∃ (p : Fin n ⊕ Fin n → ℝ²) (s : Fin m → ℝ),
        (∀ i, ‖p i‖ ≤ 2) ∧ (∀ i v, i ≠ v → σ ≤ dist (p i) (p v)) ∧
        (∀ l, 0 ≤ s l ∧ s l ≤ 16) ∧ ∀ i v : Fin n, ∃ l : Fin m,
          |dist (p (.inl i)) (p (.inr v)) ^ 2 - s l| ≤ 1 / ((j : ℝ) + 1) by
    obtain ⟨A,B,hA,hB,hAB,hD⟩ := exactConfig happrox
    exact ⟨A,B,hA,hB,hAB,(by exact_mod_cast hD : ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ m).trans hm⟩
  refine ⟨1/((L : ℝ)+1), by positivity, ?_⟩
  intro j
  let q := 16 * (j+1) * (L+1)
  obtain ⟨z,s,hsep,hclose⟩ := grid j
  let coord (i : Fin n ⊕ Fin n) (c : Fin 2) := ((z i c).val : ℚ) / q
  let p (i : Fin n ⊕ Fin n) : ℝ² := !₂[(coord i 0 : ℝ), (coord i 1 : ℝ)]
  let label (l : Fin m) : ℚ := ((s l).val : ℚ) / (q : ℚ)^2
  have hq : (0 : ℚ) < q := by dsimp [q]; positivity
  have coordinate_bounds (i : Fin n ⊕ Fin n) (c : Fin 2) : 0 ≤ coord i c ∧ coord i c ≤ 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hq.le, (div_le_one hq).mpr ?_⟩
    exact_mod_cast (Nat.le_of_lt_succ (z i c).isLt)
  let sq (i v : Fin n ⊕ Fin n) : ℚ := (coord i 0 - coord v 0)^2 + (coord i 1 - coord v 1)^2
  have distance (i v : Fin n ⊕ Fin n) : dist (p i) (p v)^2 =
      (sq i v : ℝ) := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [p, sq, Real.dist_eq, sq_abs]
  refine ⟨p, fun l => (label l : ℝ), ?_, ?_, ?_, ?_⟩
  · intro i
    have hx : (0 : ℝ) ≤ coord i 0 ∧ (coord i 0 : ℝ) ≤ 1 := by exact_mod_cast coordinate_bounds i 0
    have hy : (0 : ℝ) ≤ coord i 1 ∧ (coord i 1 : ℝ) ≤ 1 := by exact_mod_cast coordinate_bounds i 1
    have hn := EuclideanSpace.real_norm_sq_eq (p i)
    simp [p, Fin.sum_univ_two] at hn
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2), mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  · intro i v hiv
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    rw [distance]
    have h := hsep i v hiv
    change (1 / ((L : ℚ)+1))^2 ≤ sq i v at h
    have hcast := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hcast
    exact hcast
  · intro l
    have hle : (s l).val ≤ 2*q^2 := Nat.le_of_lt_succ (s l).isLt
    have hlabel : 0 ≤ label l ∧ label l ≤ 16 := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg _), (div_le_iff₀ (by positivity)).mpr ?_⟩
      have hb : ((s l).val : ℚ) ≤ 2*(q:ℚ)^2 := by exact_mod_cast hle
      nlinarith [sq_nonneg (q : ℚ)]
    change (0 : ℝ) ≤ (label l : ℝ) ∧ (label l : ℝ) ≤ 16
    exact_mod_cast hlabel
  · intro i v
    obtain ⟨l,hl⟩ := hclose i v
    refine ⟨l, ?_⟩
    rw [distance]
    change |(sq (.inl i) (.inr v) : ℝ) - (label l : ℝ)| ≤ 1 / ((j : ℝ) + 1)
    change |sq (.inl i) (.inr v) - label l| ≤ 1 / ((j : ℚ) + 1) at hl
    have hcast := (Rat.cast_le (K := ℝ)).mpr hl
    push_cast at hcast
    exact hcast

end OMA.R_Erdos661_erdos_661_R2_H2_R1

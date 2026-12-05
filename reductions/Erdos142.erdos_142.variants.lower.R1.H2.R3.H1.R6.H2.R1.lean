import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6

/-! Count progressions by their initial term and positive common difference.
The base estimate counts triples. The extension estimate compares counts at
successive lengths. Its input exponent can be chosen anew at each length. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1

open Finset Real

/-- Three-term supersaturation on dyadic intervals. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ m ≥ M, ∀ S : Finset ℕ, S ⊆ Icc 1 (2 ^ m) →
      (2 : ℝ) ^ m * exp (-(m : ℝ) ^ δ) ≤ S.card →
      (2 : ℝ) ^ (2 * m) * exp (-(m : ℝ) ^ η) ≤
        (((S ×ˢ Icc 1 (2 ^ m)).filter fun p =>
          p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S).card : ℝ)

/-- If many positive-step progressions of length j occur, many of their
start-step pairs also supply the next term. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ,
    ∀ m ≥ M, ∀ S : Finset ℕ, S ⊆ Icc 1 (2 ^ m) →
      let pairs := S ×ˢ Icc 1 (2 ^ m)
      let starts := pairs.filter fun p => ∀ i ∈ range j, p.1 + i * p.2 ∈ S
      (2 : ℝ) ^ (2 * m) * exp (-(m : ℝ) ^ β) ≤ starts.card →
      (2 : ℝ) ^ (2 * m) * exp (-(m : ℝ) ^ η) ≤
        ((starts.filter fun p => p.1 + j * p.2 ∈ S).card : ℝ)

lemma supersaturation (triples : H1) (extend : H2) (k : ℕ) (hk : 3 ≤ k) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
      ∀ m ≥ M, ∀ S : Finset ℕ, S ⊆ Icc 1 (2 ^ m) →
        (2 : ℝ) ^ m * exp (-(m : ℝ) ^ δ) ≤ S.card →
        (2 : ℝ) ^ (2 * m) * exp (-(m : ℝ) ^ η) ≤
          (((S ×ˢ Icc 1 (2 ^ m)).filter fun p =>
            ∀ i ∈ range k, p.1 + i * p.2 ∈ S).card : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro η hη
    obtain ⟨δ, hδ, M, hM⟩ := triples η hη
    refine ⟨δ, hδ, M, fun m hm S hS hd => (hM m hm S hS hd).trans ?_⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp, h₁, h₂⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp, ?_⟩
    intro i hi
    have hi' := mem_range.mp hi
    interval_cases i
    · simpa using (mem_product.mp hp).1
    · simpa using h₁
    · exact h₂
  | succ j hj ih =>
    intro η hη
    obtain ⟨β, hβ, L, hL⟩ := extend j hj η hη
    obtain ⟨δ, hδ, M, hM⟩ := ih β hβ
    refine ⟨δ, hδ, max M L, ?_⟩
    intro m hm S hS hd
    obtain ⟨hmM, hmL⟩ := max_le_iff.mp hm
    have hnext := hL m hmL S hS (hM m hmM S hS hd)
    apply hnext.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp, hlast⟩ := mem_filter.mp hp
    obtain ⟨hp, hprev⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hi) with hlt | rfl
    · exact hprev i (mem_range.mpr hlt)
    · exact hlast

lemma count_eq_zero {k m : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ((S ×ˢ Icc 1 (2 ^ m)).filter fun p =>
      ∀ i ∈ range k, p.1 + i * p.2 ∈ S).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨a, d⟩ hp
  obtain ⟨hp, hterms⟩ := mem_filter.mp hp
  have hd : 0 < d := (mem_Icc.mp (mem_product.mp hp).2).1
  let P := (range k).image fun i => a + i * d
  have inj : Function.Injective (fun i : ℕ => a + i * d) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hcard : P.card = k := by simp [P, card_image_of_injective _ inj]
  have hsub : (P : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hterms i hi
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [P]
  exact hk.not_ge (by exact_mod_cast hfree _ hsub hap)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6.H2 := by
  intro triples extend k hk
  obtain ⟨δ, hδ, M, hM⟩ := supersaturation triples extend k (by omega) 1 one_pos
  refine ⟨exp ((M : ℝ) ^ δ), 1, δ, exp_pos _, one_pos, hδ, ?_⟩
  intro m S _ hS hfree _ _ _ _
  have hfactor : 1 ≤ exp ((M : ℝ) ^ δ) :=
    Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg M) δ)
  simp only [neg_one_mul]
  by_cases hm : M ≤ m
  · have hs : (S.card : ℝ) ≤ (2 : ℝ) ^ m * exp (-(m : ℝ) ^ δ) := by
      by_contra! hd
      have hcount := hM m hm S hS hd.le
      rw [count_eq_zero (by omega) hfree, Nat.cast_zero] at hcount
      exact (not_le_of_gt (by positivity)) hcount
    calc
      (S.card : ℝ) ≤ _ := hs
      _ ≤ exp ((M : ℝ) ^ δ) * ((2 : ℝ) ^ m * exp (-(m : ℝ) ^ δ)) :=
        le_mul_of_one_le_left (by positivity) hfactor
      _ = _ := by ring
  · have hsize : (S.card : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (show S.card ≤ 2 ^ m by simpa using card_le_card hS)
    have hp : (m : ℝ) ^ δ ≤ (M : ℝ) ^ δ :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast le_of_not_ge hm) hδ.le
    have he : 1 ≤ exp ((M : ℝ) ^ δ) * exp (-(m : ℝ) ^ δ) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc
      (S.card : ℝ) ≤ (2 : ℝ) ^ m := hsize
      _ ≤ (2 : ℝ) ^ m * (exp ((M : ℝ) ^ δ) * exp (-(m : ℝ) ^ δ)) :=
        le_mul_of_one_le_right (by positivity) he
      _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1

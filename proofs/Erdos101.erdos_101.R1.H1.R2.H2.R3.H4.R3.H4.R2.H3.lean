import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R2
-- Credit: @Oceanswave

/-!
Splitting the incidence sum `∑ p ∈ S, d(p) = 4 |A|` into heavy vertices `H` (`d(p) ≥ 2 δ n`)
and light vertices (`d(p) < 2 δ n`) bounds the light contribution by `2 δ n²`, forcing
`∑ p ∈ H, d(p) ≥ 2 δ n²` and hence `|H| ≥ 2 δ n` since each vertex has degree at most `n`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R2.H3 := by
  classical
  intro δ hδ n S A hSn hsum hdeg hA
  dsimp only
  let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => ((A.filter (fun L => p ∈ L)).card : ℝ)
  let P : EuclideanSpace ℝ (Fin 2) → Prop := fun p => 2 * δ * (n : ℝ) ≤ d p
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hSnR : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
  have hsumR : ∑ p ∈ S, d p = 4 * (A.card : ℝ) := by
    calc ∑ p ∈ S, d p
        = ((∑ p ∈ S, (A.filter (fun L => p ∈ L)).card : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      _ = ((4 * A.card : ℕ) : ℝ) := congrArg Nat.cast hsum
      _ = 4 * (A.card : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  have hsplit :
      (∑ p ∈ S.filter P, d p) + (∑ p ∈ S.filter (fun p => ¬P p), d p) = ∑ p ∈ S, d p :=
    Finset.sum_filter_add_sum_filter_not S P d
  have hlight :
      ∑ p ∈ S.filter (fun p => ¬P p), d p ≤
        (S.filter (fun p => ¬P p)).card • (2 * δ * (n : ℝ)) :=
    Finset.sum_le_card_nsmul _ _ _ fun p hp => le_of_not_ge (Finset.mem_filter.mp hp).2
  have hlight_card : ((S.filter (fun p => ¬P p)).card : ℝ) ≤ (n : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_filter_le S (fun p => ¬P p)) hSnR
  have hlight_le : ∑ p ∈ S.filter (fun p => ¬P p), d p ≤ 2 * δ * (n : ℝ) ^ 2 := by
    rw [nsmul_eq_mul] at hlight
    have hmul : ((S.filter (fun p => ¬P p)).card : ℝ) * (2 * δ * (n : ℝ)) ≤
        (n : ℝ) * (2 * δ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hlight_card (by positivity)
    linarith
  have hheavy_sum : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ S.filter P, d p := by linarith
  have hheavy_ub : ∑ p ∈ S.filter P, d p ≤ (S.filter P).card • (n : ℝ) :=
    Finset.sum_le_card_nsmul _ _ _ fun p hp => by
      have hd : d p ≤ (S.card : ℝ) := by
        dsimp only [d]
        exact_mod_cast hdeg p (Finset.mem_filter.mp hp).1
      exact le_trans hd hSnR
  rw [nsmul_eq_mul] at hheavy_ub
  refine ⟨?_, hheavy_sum⟩
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp only [Nat.cast_zero, mul_zero]
    positivity
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith

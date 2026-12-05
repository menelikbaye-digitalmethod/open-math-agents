import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3
-- Credit: @aheldar
-- (1) On the fibre over x the second point determines the element, by injectivity of the line map.
-- (2) Fibre count plus Cauchy-Schwarz: (sum of fibre sizes)^2 <= |S| * (sum of squares).

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3.H2 := by
  intro δ hδ S T hinj hT
  have part1 : ∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card := by
    intro x
    calc (T.filter (fun e => e.1 = x)).card ≤ (Finset.univ : Finset S).card := by
          apply Finset.card_le_card_of_injOn (fun e => e.2.1)
          · intro e _
            exact Finset.mem_coe.mpr (Finset.mem_univ _)
          · intro e he e' he' heq
            rw [Finset.mem_coe, Finset.mem_filter] at he he'
            apply hinj (Finset.mem_coe.mpr he.1) (Finset.mem_coe.mpr he'.1)
            have heq' : e.2.1 = e'.2.1 := heq
            simp only [he.2, he'.2, heq']
      _ = S.card := by rw [Finset.card_univ, Fintype.card_coe]
  refine ⟨part1, ?_⟩
  have hsum : (T.card : ℝ) = ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.1) (s := T)
      (t := Finset.univ) (fun e _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    exact Nat.cast_sum _ _
  have hcs : (∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ)) ^ 2 ≤
      (S.card : ℝ) * ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
      (f := fun x => ((T.filter (fun e => e.1 = x)).card : ℝ))
    rwa [Finset.card_univ, Fintype.card_coe] at h
  have hsq : 0 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hN : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  rcases hN.lt_or_eq with hpos | hzero
  · have h1 : (δ * (S.card : ℝ) ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hδ.le (by positivity)) hT 2
    have h2 : (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) ≤
        (S.card : ℝ) * ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
      calc (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) = (δ * (S.card : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (T.card : ℝ) ^ 2 := h1
        _ = (∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ)) ^ 2 := by rw [hsum]
        _ ≤ _ := hcs
    exact le_of_mul_le_mul_left h2 hpos
  · calc δ ^ 2 * (S.card : ℝ) ^ 3 = 0 := by rw [← hzero]; ring
      _ ≤ _ := hsq

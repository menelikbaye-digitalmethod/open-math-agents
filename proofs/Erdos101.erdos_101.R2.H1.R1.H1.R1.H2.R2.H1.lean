import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R2
-- Credit: @davidtorcivia
-- Fibres over the first coordinate inject into S through the middle coordinate; then Cauchy-Schwarz.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  intro δ hδ S T hinj hT
  refine ⟨?_, ?_⟩
  · intro x
    have h := Finset.card_le_card_of_injOn (s := T.filter (fun e => e.1 = x)) (t := (Finset.univ : Finset S))
      (fun e : S × S × S => e.2.1) (fun e _ => Finset.mem_univ _) (by
        intro e he e' he' h
        rw [Finset.mem_coe, Finset.mem_filter] at he he'
        apply hinj he.1 he'.1
        have h' : e.2.1 = e'.2.1 := h
        show line[ℝ, ((e.1 : S) : EuclideanSpace ℝ (Fin 2)), ((e.2.1 : S) : EuclideanSpace ℝ (Fin 2))] =
          line[ℝ, ((e'.1 : S) : EuclideanSpace ℝ (Fin 2)), ((e'.2.1 : S) : EuclideanSpace ℝ (Fin 2))]
        rw [h', he.2, he'.2])
    simpa using h
  · let g : S → ℝ := fun x => ((T.filter (fun e => e.1 = x)).card : ℝ)
    have hsumN : T.card = ∑ x : S, (T.filter (fun e => e.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.1) (t := Finset.univ)
        (fun e _ => Finset.mem_univ _)
    have hsum : (T.card : ℝ) = ∑ x : S, g x := by
      rw [hsumN]
      push_cast
      rfl
    have hcs : (∑ x : S, g x) ^ 2 ≤ ((Finset.univ : Finset S).card : ℝ) * ∑ x : S, g x ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [← hsum, Finset.card_univ, Fintype.card_coe] at hcs
    have hnn : (0 : ℝ) ≤ δ * (S.card : ℝ) ^ 2 := by positivity
    have hsq : (δ * (S.card : ℝ) ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 := pow_le_pow_left₀ hnn hT 2
    have hmain : (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) ≤ (S.card : ℝ) * ∑ x : S, g x ^ 2 := by
      calc (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) = (δ * (S.card : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (T.card : ℝ) ^ 2 := hsq
        _ ≤ _ := hcs
    by_cases h0 : S.card = 0
    · have : (0 : ℝ) ≤ ∑ x : S, g x ^ 2 := Finset.sum_nonneg (fun x _ => by positivity)
      simpa [h0] using this
    · have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      exact le_of_mul_le_mul_left hmain hpos

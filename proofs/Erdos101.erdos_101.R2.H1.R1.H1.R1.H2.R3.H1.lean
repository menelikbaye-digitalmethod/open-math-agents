import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R3
-- Credit: @dogaozden
-- uses note #255317 (fiber injection + Cauchy-Schwarz, by @mattalldianhr)

open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3.H1 := by
  intro δ hδ S T hinj hd
  have hfiber (y : S) : (T.filter (fun e => e.2.1 = y)).card ≤ S.card := by
    have h := Finset.card_le_card_of_injOn (s := T.filter (fun e => e.2.1 = y))
      (t := (Finset.univ : Finset S)) (fun e => e.1) (by simp) (by
        intro e he f hf hef
        obtain ⟨heT, hey⟩ := mem_filter.mp he
        obtain ⟨hfT, hfy⟩ := mem_filter.mp hf
        apply hinj heT hfT
        change e.1 = f.1 at hef
        dsimp only
        rw [hef, hey, hfy])
    simpa using h
  refine ⟨hfiber, ?_⟩
  let f : S → ℝ := fun y => (T.filter (fun e => e.2.1 = y)).card
  have hsum : ∑ y : S, f y = T.card := by
    have h : T.card = ∑ y : S, (T.filter (fun e => e.2.1 = y)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ e.2.1)
    dsimp only [f]
    exact_mod_cast h.symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset S)) f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe] at hcs
  rw [hsum] at hcs
  change δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, f y ^ 2
  by_cases hS : S.card = 0
  · simp only [hS, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  · have hpos : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hS
    have hnonneg : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
    have hdelta : 0 ≤ δ * (S.card : ℝ) ^ 2 := by positivity
    have hsquare : (δ * (S.card : ℝ) ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 := sq_le_sq₀ hdelta hnonneg |>.mpr hd
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      δ ^ 2 * (S.card : ℝ) ^ 3 * S.card = (δ * (S.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (T.card : ℝ) ^ 2 := hsquare
      _ ≤ (∑ y : S, f y ^ 2) * S.card := hcs

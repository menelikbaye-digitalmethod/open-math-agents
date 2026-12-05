import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro E S T i j G δ hScard hsum
  have hne : (S ×ˢ S).Nonempty :=
    Finset.Nonempty.product (Finset.card_pos.mp hScard) (Finset.card_pos.mp hScard)
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun a =>
    ((T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
      G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)).card : ℝ)
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image (S ×ˢ S) f hne
  have hle : δ * (S.card : ℝ) ^ 4 ≤ (S.card : ℝ) ^ 2 * f a₀ := by
    calc δ * (S.card : ℝ) ^ 4
        ≤ ∑ a ∈ S ×ˢ S, f a := hsum
      _ ≤ ∑ _a ∈ S ×ˢ S, f a₀ := Finset.sum_le_sum fun a ha => hmax a ha
      _ = ((S ×ˢ S).card : ℝ) * f a₀ := by simp
      _ = (S.card : ℝ) ^ 2 * f a₀ := by
          rw [Finset.card_product, Nat.cast_mul, sq]
  have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < S.card := Nat.cast_pos.mpr hScard
    positivity
  have hfa₀ : δ * (S.card : ℝ) ^ 2 ≤ f a₀ := by
    nlinarith
  let U := T.filter fun e => G a₀.1 a₀.2 ≠ 0 ∧ G (i e) a₀.2 ≠ 0 ∧ G a₀.1 (j e) ≠ 0 ∧
    G (i e) (j e) * G a₀.1 a₀.2 = G (i e) a₀.2 * G a₀.1 (j e)
  refine ⟨U, Finset.filter_subset _ _, hfa₀, ?_⟩
  let A : EuclideanSpace ℝ (Fin 2) → ℝˣ := fun x =>
    if hx : G x a₀.2 ≠ 0 then Units.mk0 (G x a₀.2) hx else 1
  let C : EuclideanSpace ℝ (Fin 2) → ℝˣ := fun y =>
    if hy : G a₀.1 a₀.2 ≠ 0 ∧ G a₀.1 y ≠ 0 then
      Units.mk0 (G a₀.1 a₀.2) hy.1 * (Units.mk0 (G a₀.1 y) hy.2)⁻¹
    else 1
  refine ⟨A, C, fun e he => ?_⟩
  obtain ⟨_, h00, hi0, h0j, heq⟩ := Finset.mem_filter.mp he
  have hA : (A (i e) : ℝ) = G (i e) a₀.2 := by
    simp [A, hi0]
  have hC : (C (j e) : ℝ) = G a₀.1 a₀.2 * (G a₀.1 (j e))⁻¹ := by
    simp [C, h00, h0j]
  rw [hA, hC, ← mul_assoc, heq, mul_assoc, mul_inv_cancel₀ h0j, mul_one]

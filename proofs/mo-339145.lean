import OMAStatements.S_mo_339145
import Mathlib

namespace OMA

open S_mo_339145

private def quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (x i * x j)

private lemma quadratic_transpose {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, A j i * (x i * x j)) = quadratic A x := by
  unfold quadratic
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private lemma quadratic_symmetricPart {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadratic (symmetricPart A) x = quadratic A x := by
  unfold quadratic symmetricPart
  have h :
      (∑ i, ∑ j, A j i * (x i * x j)) =
      (∑ i, ∑ j, A i j * (x i * x j)) :=
    quadratic_transpose A x
  calc
    (∑ i, ∑ j, (A i j + A j i) / 2 * (x i * x j)) =
      ∑ i, ∑ j, (A i j * (x i * x j) + A j i * (x i * x j)) / 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
    _ = ((∑ i, ∑ j, A i j * (x i * x j)) +
      (∑ i, ∑ j, A j i * (x i * x j))) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ∑ i, ∑ j, A i j * (x i * x j) := by
        rw [h]
        ring

private lemma rankOneCost_expand {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    rankOneCost A x =
      (∑ i, ∑ j, (A i j) ^ 2) - 2 * quadratic A x +
      (∑ i, ∑ j, (x i * x j) ^ 2) := by
  unfold rankOneCost
  calc
    (∑ i, ∑ j, (A i j - x i * x j) ^ 2) =
      ∑ i, ∑ j, ((A i j) ^ 2 - 2 * (A i j * (x i * x j)) +
        (x i * x j) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = (∑ i, ∑ j, (A i j) ^ 2) - 2 * quadratic A x +
        (∑ i, ∑ j, (x i * x j) ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          unfold quadratic
          ring

private lemma cost_diff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    rankOneCost A x - rankOneCost A y =
      rankOneCost (symmetricPart A) x -
      rankOneCost (symmetricPart A) y := by
  rw [rankOneCost_expand A x, rankOneCost_expand A y,
    rankOneCost_expand (symmetricPart A) x,
    rankOneCost_expand (symmetricPart A) y,
    quadratic_symmetricPart A x, quadratic_symmetricPart A y]
  ring

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_339145.main := by
  intro n A x
  constructor
  · intro h y
    have hc := cost_diff A x y
    have hxy := h y
    linarith
  · intro h y
    have hc := cost_diff A x y
    have hxy := h y
    linarith


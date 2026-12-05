import OMAStatements.S_oeis_a108863
import Mathlib

namespace OMA.A108863proof

open OMA.S_oeis_a108863 PowerSeries

lemma short_succ (n : ℕ) :
    short (n + 1) = short n + ∑ i : Fin n, short i.val * short (n - 1 - i.val) := by
  rw [short]

lemma forest_succ (n : ℕ) :
    forest (n + 1) = ∑ i : Fin (n + 1), short i.val * forest (n - i.val) := by
  rw [forest]

lemma a_succ (n : ℕ) : a (n + 1) = forest (n + 1) - short (n + 1) + a n +
    2 * ∑ i : Fin n, short i.val * a (n - 1 - i.val) := by
  rw [a]

lemma coeff_mul_mk (f g : ℕ → ℤ) (n : ℕ) :
    coeff n (mk f * mk g) = ∑ i : Fin (n + 1), f i.val * g (n - i.val) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range
    (fun k => coeff (k, n - k).1 (mk f) * coeff (k, n - k).2 (mk g))]
  simp only [coeff_mk]

lemma hM : M = 1 + X * M + X ^ 2 * M ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [M, short]
  · rw [show X ^ 2 * M ^ 2 = X * (X * (M * M)) by ring, map_add, map_add]
    rcases n with _ | n
    · simp [M, short_succ, coeff_zero_X_mul]
    · simp only [coeff_succ_X_mul]
      rw [M, coeff_mul_mk, coeff_mk, coeff_mk, short_succ]
      simp

lemma hF : mk forest * (1 - X * M) = 1 := by
  have h : mk forest = 1 + X * (M * mk forest) := by
    ext n
    rcases n with _ | n
    · simp [forest]
    · rw [map_add, coeff_succ_X_mul, M, coeff_mul_mk, coeff_mk, forest_succ]; simp
  linear_combination h

lemma hA : A * (1 - X - 2 * X ^ 2 * M) = mk forest - M := by
  have h : A = (mk forest - M) + X * A + 2 * (X * (X * (M * A))) := by
    ext n
    rcases n with _ | n
    · simp [A, M, forest, short, a]
    · rw [map_add, map_add, map_sub, show (2 : PowerSeries ℤ) = C 2 by simp, coeff_C_mul]
      rcases n with _ | n
      · simp [A, M, a_succ, forest_succ, short_succ, a, coeff_zero_X_mul]
      · simp only [coeff_succ_X_mul]
        rw [A, M, coeff_mul_mk, coeff_mk, coeff_mk, coeff_mk, coeff_mk, a_succ]
        simp
  linear_combination h

theorem a108863 : type_of% @OMA.S_oeis_a108863.main := by
  unfold t
  linear_combination (1 - M * X) * M * hA + M * hF +
    (1 - A * (1 - M * X) - (1 - M * X) * (M + 1 + M * X + (M * X) ^ 2)) * hM

end OMA.A108863proof

theorem OMA.solution : type_of% @OMA.S_oeis_a108863.main := OMA.A108863proof.a108863

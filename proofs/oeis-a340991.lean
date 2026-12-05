import OMAStatements.S_oeis_a340991
import Mathlib

namespace OMA.S_oeis_a340991

open Finset Polynomial

lemma cz {S : Type} [CommSemiring S] (w : ℕ → S) : ∀ k, ∀ n ∈ range k, convolution w k n = 0
  | k + 1, n, h => sum_eq_zero fun i hi => by rw [cz w k i (by simp at h hi ⊢; omega), zero_mul]

lemma rf {S : Type} [CommSemiring S] (w : ℕ → S) (m : ℕ) : ∀ p, recursion w m p = ∑ k ∈ range (m + 1),
      C (∑ i ∈ range (m + 1), convolution w k i * w (m + p + 1 - i)) * X ^ k := by
  induction m with
  | zero => intro p; simp [recursion, convolution]
  | succ m ih =>
    intro p
    rw [recursion, ih (p + 1), ih 0]
    have hA : ∀ k, ∑ i ∈ range (m + 1 + 1), convolution w k i * w (m + 1 + p + 1 - i) =
        (∑ i ∈ range (m + 1), convolution w k i * w (m + (p + 1) + 1 - i)) + convolution w k (m + 1) * w (p + 1) := by
      intro k
      rw [sum_range_succ]
      congr 1
      · exact sum_congr rfl fun i _ => by congr 2; omega
      · congr 2; omega
    have hB : ∀ k, ∑ i ∈ range (m + 1), convolution w k i * w (m + 0 + 1 - i) = convolution w (k + 1) (m + 1) := fun k => rfl
    simp only [hA, hB, map_add, add_mul, sum_add_distrib]
    congr 1
    · simp +contextual [sum_range_succ _ (m + 1), cz]
    · rw [sum_range_succ' _ (m + 1)]
      simp [convolution, mul_sum, pow_succ', mul_comm, mul_left_comm, mul_assoc]

end OMA.S_oeis_a340991

open OMA.S_oeis_a340991 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a340991.main := by
  have h : ∀ {S : Type} [CommSemiring S] (w : ℕ → S) m, rowPolynomial w (m + 1) = X * recursion w m 0 := fun w m => by
    rw [rowPolynomial, rf, Finset.sum_range_succ' _ (m + 1)]
    simp [convolution, Finset.mul_sum, pow_succ', mul_comm, mul_assoc]
  exact ⟨h _, fun _ _ => h⟩

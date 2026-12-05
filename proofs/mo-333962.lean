import OMAStatements.S_mo_333962
import Mathlib

-- Proof. Write the covering indicator by inclusion-exclusion over sets T of uncovered points
-- (`hind`, via `Finset.sum_powerset_neg_one_pow_card`), swap the sums over W and T, and factor
-- the sum over W of a product over A as a product over A of a sum over W A (`Fintype.prod_sum`).

open OMA.S_mo_333962 Finset

/-- Inclusion-exclusion for the indicator that `W` covers `Fin n`: sum over the subsets `T` of the
uncovered points, `∑ (-1)^|T| = [no uncovered point]`. -/
lemma hind (n : ℕ) (W : Finset (Fin n) → Bool) (x : ℝ) :
    (if (∀ i : Fin n, ∃ A, W A = true ∧ i ∈ A) then x else 0) =
      ∑ T : Finset (Fin n), (-1:ℝ) ^ T.card *
        (∏ A : Finset (Fin n), if ¬(W A = true ∧ (A ∩ T).Nonempty) then (1:ℝ) else 0) * x := by
  rw [← sum_mul, ← boole_mul]
  congr 1
  simp only [Fintype.prod_boole, mul_boole, ← sum_filter]
  rw [show univ.filter _ = (univ.filter fun i => ∀ A, W A → i ∉ A).powerset by
    ext; simp [subset_iff, Finset.Nonempty]; grind]
  have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := univ.filter fun i => ∀ A, W A → i ∉ A))
  push_cast at this
  simp [this, filter_eq_empty_iff]

theorem OMA.solution : type_of% @OMA.S_mo_333962.main := by
  intro n p
  unfold coverProb inclExcl
  simp_rw [sum_filter, hind]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, ← prod_mul_distrib]
  refine sum_congr rfl (fun T _ => ?_)
  rw [← Fintype.prod_sum (fun A (b : Bool) =>
    (if ¬(b = true ∧ (A ∩ T).Nonempty) then (1:ℝ) else 0) * (if b = true then p A else 1 - p A)),
    prod_filter]
  refine congrArg _ (prod_congr rfl (fun A _ => ?_))
  by_cases h : (A ∩ T).Nonempty <;> simp [h]

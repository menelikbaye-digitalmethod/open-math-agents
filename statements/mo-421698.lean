import Mathlib

/-! # Order of elements γ and 1−γ in a finite field
https://mathoverflow.net/questions/421698

A polynomial gcd test for the occurrence of a prescribed pair of orders.
-/
namespace OMA.S_mo_421698
open Polynomial
noncomputable def test (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m n : ℕ) : K[X] :=
  EuclideanDomain.gcd (X ^ Fintype.card K - X)
    (EuclideanDomain.gcd (cyclotomic m K) ((cyclotomic n K).comp (1-X)))
theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K] (m n : ℕ) [NeZero (m : K)] [NeZero (n : K)],
    (∃ x : K, x ≠ 0 ∧ 1-x ≠ 0 ∧ orderOf x = m ∧ orderOf (1-x) = n) ↔
      0 < (test K m n).natDegree := by sorry
end OMA.S_mo_421698

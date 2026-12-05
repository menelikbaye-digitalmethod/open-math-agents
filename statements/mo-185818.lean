import Mathlib

/-!
# Subsets of {1, ..., n} with no nonempty subset sum divisible by n
The question asks for the maximum size of a set A contained in {1, ..., n} such that
the sum of the elements of every nonempty subset of A is not a multiple of n.

This file formalizes only the finite computation of this maximum for 2 <= n <= 9:
the values are 1, 1, 2, 2, 3, 3, 3, 4 respectively. The general asymptotic
question is not formalized.

Source: https://mathoverflow.net/questions/185818

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_185818

/-- `A` has the property that every nonempty subset sum is not divisible by `n`. -/
def Good (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ∈ A.powerset, S.Nonempty → ¬ n ∣ ∑ x ∈ S, x

instance (n : ℕ) (A : Finset ℕ) : Decidable (Good n A) := by
  unfold Good; infer_instance

/-- The maximum size of a good subset of `{1, ..., n}`. -/
def maxSize (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (Good n)).sup Finset.card

theorem main : ∀ p ∈ ([(2, 1), (3, 1), (4, 2), (5, 2), (6, 3), (7, 3), (8, 3), (9, 4)] : List (ℕ × ℕ)), maxSize p.1 = p.2 := by sorry

end OMA.S_mo_185818

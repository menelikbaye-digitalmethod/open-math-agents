import Mathlib

/-!
# Powers are values of a non-commutator word

Source: https://arxiv.org/abs/2009.10121, Lemma 2.4 (João Azevedo and Pavel Shumyatsky,
"On finiteness of verbal subgroups")

A group word w = w(x_1, ..., x_k) is called non-commutator when the sum of the exponents of
some variable occurring in it is non-zero. Lemma 2.4: for such a word there is n ≥ 1 such
that in every group G all n-th powers are values of w.

Modelling notes. A word in k variables is an element of the free group on `Fin k`, and its
value at a tuple f : Fin k → G is `FreeGroup.lift f w`. The exponent sum of the variable x_i
is the image of w under the homomorphism to the integers sending x_i to 1 and every other
variable to 0. This is the paper's auxiliary lemma on non-commutator words; the conciseness
questions discussed in the paper are not what is stated here.
-/

namespace OMA.S_arxiv_2009_10121

/-- The sum of the exponents of the variable `x_i` in the word `w`. -/
def exponentSum {k : ℕ} (i : Fin k) (w : FreeGroup (Fin k)) : ℤ :=
  Multiplicative.toAdd
    (FreeGroup.lift (fun j : Fin k => if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) w)

/-- A word is non-commutator if some variable has non-zero exponent sum in it. -/
def IsNonCommutator {k : ℕ} (w : FreeGroup (Fin k)) : Prop :=
  ∃ i : Fin k, exponentSum i w ≠ 0

universe u

theorem main : ∀ (k : ℕ) (w : FreeGroup (Fin k)), IsNonCommutator w →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (G : Type u) [Group G] (g : G),
      ∃ f : Fin k → G, FreeGroup.lift f w = g ^ n := by
  sorry

end OMA.S_arxiv_2009_10121

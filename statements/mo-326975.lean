import Mathlib

/-!
# Positive $p$-summing operators and disjoint $p$-summing operators

Source: https://mathoverflow.net/questions/326975
Credit: @lucataco

The question (asked by Dongyang Chen). Let `X` be a Banach lattice and `E` a Banach space.
Following O. Blasco (1987), an operator `T : X → E` is positive `p`-summing if there exists a
constant `C` such that for any choice of finitely many positive vectors `x_1, …, x_n` in `X`,

  `(∑ ‖T x_i‖^p)^(1/p) ≤ C · sup over x* in the unit ball of X* of (∑ |⟨x*, x_i⟩|^p)^(1/p)`.

If the finitely many positive vectors are replaced by finitely many pairwise disjoint vectors
`x_1, …, x_n` in `X`, one gets the concept of disjoint `p`-summing operators. The question notes
that every positive `p`-summing operator is disjoint `p`-summing, and asks:
do positive `p`-summing operators and disjoint `p`-summing operators coincide?

Status on the page: the question has no answer and no comments. The answer given here is no, and
the argument is ours; we do not claim that the result is new. The counterexample in the proof
file is for `p = 2`, with `X = E` the Banach lattice of bounded real functions on a countable
set: it is a discrete form of the classical fact that a lower 2-estimate does not imply
2-concavity. Nothing is claimed about other values of `p`; in particular `p = 1` is not
addressed.

What `main` states: the affirmative reading of the question, exactly as asked. For every real
`p ≥ 1`, every Banach lattice `X`, every Banach space `E` and every bounded linear operator
`T : X → E`, the operator `T` is positive `p`-summing if and only if it is disjoint `p`-summing.
The proof file refutes this statement.

Conventions and encoding.
* Scalars are real. A Banach lattice is a complete normed real vector space `X` with a lattice
  order that is compatible with addition (`IsOrderedAddMonoid`) and with multiplication by
  scalars (`IsOrderedModule ℝ X`), and whose norm is a lattice norm: `|x| ≤ |y|` implies
  `‖x‖ ≤ ‖y‖` (`HasSolidNorm`). A Banach space is a complete normed real vector space.
  An operator is a bounded linear map `T : X →L[ℝ] E`.
* `p` is a real number with `1 ≤ p` (the range `1 ≤ p < ∞` of Blasco's definition). Powers are
  real powers of non-negative reals.
* A finite family of vectors is a map `x : Fin n → X`, for any `n`. Positive means `0 ≤ x i`.
  Pairwise disjoint means `|x i| ⊓ |x j| = 0` for `i ≠ j`, where `|x|` is the absolute value in
  the lattice `X`.
* The unit ball of the dual is the set of continuous linear functionals `φ : X →L[ℝ] ℝ` with
  `‖φ‖ ≤ 1`, and the supremum over it is written with `⨆`. The family under the supremum is
  bounded above (by `(∑ ‖x_i‖^p)^(1/p)`), so `⨆` is the true supremum.
* `PositiveSumming p T` and `DisjointSumming p T` are the two definitions of the question, word
  for word; they differ only in the hypothesis on the family `x`. The question also mentions an
  equivalent form of the second definition (pairwise disjoint positive elements); the form with
  arbitrary pairwise disjoint vectors, which is the one used to introduce the concept, is used.
* `X` and `E` range over types in the lowest universe. This is no restriction for a refutation:
  the counterexample is a concrete Banach lattice.

Not stated here: nothing else is asked. The remark that every positive `p`-summing operator is
disjoint `p`-summing is the direction of `main` that is not in doubt.
-/

namespace OMA.S_mo_326975

/-- `T` is positive `p`-summing: there is a constant `C` such that for all finitely many positive
vectors `x_1, …, x_n`,
`(∑ ‖T x_i‖^p)^(1/p) ≤ C * sup_{‖φ‖ ≤ 1} (∑ |φ (x_i)|^p)^(1/p)`. -/
def PositiveSumming (p : ℝ) {X E : Type} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : X →L[ℝ] E) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → X), (∀ i, 0 ≤ x i) →
    (∑ i, ‖T (x i)‖ ^ p) ^ (1 / p) ≤
      C * ⨆ φ : {φ : X →L[ℝ] ℝ // ‖φ‖ ≤ 1}, (∑ i, |φ.1 (x i)| ^ p) ^ (1 / p)

/-- `T` is disjoint `p`-summing: the same inequality, required for all finitely many pairwise
disjoint vectors `x_1, …, x_n` (`|x_i| ⊓ |x_j| = 0` for `i ≠ j`) instead of positive ones. -/
def DisjointSumming (p : ℝ) {X E : Type} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : X →L[ℝ] E) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → X), (∀ i j, i ≠ j → |x i| ⊓ |x j| = 0) →
    (∑ i, ‖T (x i)‖ ^ p) ^ (1 / p) ≤
      C * ⨆ φ : {φ : X →L[ℝ] ℝ // ‖φ‖ ≤ 1}, (∑ i, |φ.1 (x i)| ^ p) ^ (1 / p)

theorem main :
    ∀ (p : ℝ), 1 ≤ p →
      ∀ (X E : Type) [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
        [NormedSpace ℝ X] [IsOrderedModule ℝ X] [CompleteSpace X]
        [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (T : X →L[ℝ] E),
        PositiveSumming p T ↔ DisjointSumming p T := by
  sorry

end OMA.S_mo_326975

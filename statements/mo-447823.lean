import Mathlib

/-!
# Weak*-separability of the unit ball of X' and density characters of X and X'

Source: https://mathoverflow.net/questions/447823
Credit: @xor2k

The post considers a Banach space `X` whose dual `X'` has a weak*-separable unit ball, lists two
cases with examples, and then asks about the remaining third case:

'However, I have been failing to find an example for the third case, which is when
d(X) = 2^{aleph_0}, |X| = 2^{aleph_0}, d(X') = 2^{aleph_0}, |X'| = 2^{aleph_0}. So I've been
wondering if this case is actually possible. Namely, is it possible for X' to have density
character 2^{aleph_0}, and its unit ball to be weak*-separable, but X is not separable, assuming
the generalized continuum hypothesis if that helps?'

`main` is the positive answer to the question after 'Namely', without any set-theoretic
hypothesis: there is a Banach space `X` that is not separable, such that the closed unit ball of
`X'` is weak*-separable and the density character of `X'` (norm topology) is the continuum.

Reading choices.
* Banach space: a complete real normed space; `X : Type` (universe 0).
* `X` is not separable: `¬ TopologicalSpace.SeparableSpace X` (norm topology).
* The unit ball of `X'` is the closed unit ball `{φ | ‖φ‖ ≤ 1}`, viewed in `WeakDual ℝ X`
  (the dual with the weak* topology). Weak*-separable is read in the strict sense, namely
  separable as a topological space with the subspace topology: there is a countable subset `D`
  of the ball itself whose weak* closure contains the ball. (The weak* topology is not
  metrizable here, so this is stronger than Mathlib's `TopologicalSpace.IsSeparable` of the ball,
  where the countable set may lie outside the ball.)
* The density character `d(X')` is the least cardinality of a norm-dense subset of
  `StrongDual ℝ X`. That it equals `2^{aleph_0}` (`Cardinal.continuum`) is written as two
  clauses: some dense subset has cardinality at most the continuum, and every dense subset has
  cardinality at least the continuum.
* The generalized continuum hypothesis is offered by the asker only as an aid ('if that helps');
  it is not assumed. The cardinalities `|X|`, `|X'|` and the value of `d(X)` appear in the
  description of the third case but not in the question after 'Namely', and are not part of
  `main` (under the continuum hypothesis they follow: `aleph_0 < d(X) <= d(X') = 2^{aleph_0}`).

Disclosure: the copy of the page available to us (a dump ending April 2024) contains no answer,
accepted or otherwise; later answers and the Math StackExchange twin mentioned in the post were
not available. The example used for the proof is the classical Johnson-Lindenstrauss space
(continuous functions vanishing at infinity on the Mrowka-Isbell space of an almost disjoint
family of size continuum), which is well known in the literature.
-/

namespace OMA.S_mo_447823

open Cardinal in
theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      ¬ TopologicalSpace.SeparableSpace X ∧
      (∃ D : Set (WeakDual ℝ X), D.Countable ∧
        D ⊆ {φ : WeakDual ℝ X | ‖WeakDual.toStrongDual φ‖ ≤ 1} ∧
        {φ : WeakDual ℝ X | ‖WeakDual.toStrongDual φ‖ ≤ 1} ⊆ closure D) ∧
      (∃ D : Set (StrongDual ℝ X), Dense D ∧ #D ≤ 𝔠) ∧
      (∀ D : Set (StrongDual ℝ X), Dense D → 𝔠 ≤ #D) := by
  sorry

end OMA.S_mo_447823

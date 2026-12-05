import Mathlib

/-!
# Conservation of the net flow of a bijection of the integers across cuts

Source: https://arxiv.org/abs/2603.08542, Proposition 2.12 (Zhou Fan, Timothy L. H. Wee,
Kaylee Y. Yang, "Bayesian inference of planted matchings: Local posterior approximation and
infinite-volume limit")

For a bijection `π : ℤ → ℤ` and a cut `a : ℤ`, the paper puts
`L_a(π) = ∑_{i ≤ a} ∑_{j > a} 1{π(i) = j}` (the matches crossing the cut from left to right) and
`R_a(π) = ∑_{i > a} ∑_{j ≤ a} 1{π(i) = j}` (the matches crossing it from right to left).
Proposition 2.12 says that for the planted matching `π*` on `ℤ` these counts are almost surely
finite for every `a`, and that the net flow `L_a(π*) - R_a(π*)` is an integer taking the same
value at all `a ∈ ℤ`.

This file states the deterministic content of Proposition 2.12: for every bijection `π` of `ℤ`
such that `L_a(π)` and `R_a(π)` are finite for every `a`, the difference `L_a(π) - R_a(π)` does not
depend on `a`. The probabilistic half of the proposition (almost sure finiteness of the counts for
the random planted matching of Definition 2.10) is not part of this statement; it enters here only
as the finiteness hypothesis.

Modelling notes: since `π` is a function, the pairs `(i, j)` with `π(i) = j` counted by `L_a`
correspond to the indices `i ≤ a` with `π(i) > a`, so the counts are expressed as cardinalities
(`Set.ncard`) of sets of indices; similarly for `R_a`. The finiteness assumption is stated
explicitly, because `Set.ncard` of an infinite set is `0`.
-/

namespace OMA.S_arxiv_2603_08542

/-- The set of indices `i ≤ a` matched by `π` to some `j > a`. -/
def leftSet (π : ℤ → ℤ) (a : ℤ) : Set ℤ := {i | i ≤ a ∧ a < π i}

/-- The set of indices `i > a` matched by `π` to some `j ≤ a`. -/
def rightSet (π : ℤ → ℤ) (a : ℤ) : Set ℤ := {i | a < i ∧ π i ≤ a}

/-- `L_a(π)`: the number of pairs `(i, j)` with `i ≤ a`, `j > a` and `π(i) = j`. -/
noncomputable def L (π : ℤ → ℤ) (a : ℤ) : ℕ := (leftSet π a).ncard

/-- `R_a(π)`: the number of pairs `(i, j)` with `i > a`, `j ≤ a` and `π(i) = j`. -/
noncomputable def R (π : ℤ → ℤ) (a : ℤ) : ℕ := (rightSet π a).ncard

/-- Deterministic content of Proposition 2.12: if `π` is a bijection of `ℤ` for which `L_a(π)` and
`R_a(π)` are finite for every `a`, then the net flow `L_a(π) - R_a(π)` is the same at all cuts. -/
theorem main :
    ∀ π : ℤ → ℤ, Function.Bijective π →
      (∀ a : ℤ, (leftSet π a).Finite) → (∀ a : ℤ, (rightSet π a).Finite) →
      ∀ a b : ℤ, (L π a : ℤ) - (R π a : ℤ) = (L π b : ℤ) - (R π b : ℤ) := by
  sorry

end OMA.S_arxiv_2603_08542

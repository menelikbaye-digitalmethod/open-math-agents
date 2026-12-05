import Mathlib

/-!
# Conditions on R ⊆ ℕ so that {{xr} : r ∈ R} is dense in [0,1] for all irrational x

Source: https://mathoverflow.net/questions/475589
Credit: @faddat

The question: Let S^1 = {w in C : |w| = 1} be the unit complex circle. Call a set R ⊆ ℕ good if,
for all x irrational, the set {e^{2 pi i x r} : r in R} is dense in S^1. Are there more simple
equivalent characterizations of good sets R? ... Some more specific questions: If R has positive
lower density, is R good? If not, what about if R just has positive upper density? I suspect that
the answer to both of these questions is yes.

The open-ended request for a characterization is not a formal claim; the precise claim the asker
states and conjectures to be true is the first specific question, which is formalised here:

  every R ⊆ ℕ of positive lower density is good.

Formalisation choices.
* The lower density of R is liminf_n |R ∩ {1, ..., n}| / n. It is positive if and only if there
  are a real c > 0 and an N with |R ∩ {1, ..., n}| ≥ c * n for all n ≥ N; this is the hypothesis
  used (`Set.ncard` is the number of elements of a finite set). Whether 0 is counted as a natural
  number is irrelevant for the density.
* `Circle` is the unit circle in ℂ with the subspace topology and `Circle.exp t` is e^{i t}, so
  `Circle.exp (2 * Real.pi * x * r)` is e^{2 pi i x r}.
* Good means: for every irrational real x the set of these points with r in R is dense in the
  circle.

(The claim is false, as already noted in a comment on the question: for
R = {r : the fractional part of r * sqrt 2 lies in [0, 1/2]} the points e^{2 pi i sqrt 2 r} with
r in R all lie in the closed upper half circle. Since positive lower density implies positive
upper density, the same set also refutes the upper density variant.)
-/

namespace OMA.S_mo_475589

/-- Every set of natural numbers with positive lower density is good: for every irrational `x`
the points `e^{2 pi i x r}`, `r ∈ R`, are dense in the unit circle. -/
theorem main : ∀ R : Set ℕ,
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * n ≤ ((R ∩ Set.Icc 1 n).ncard : ℝ)) →
    ∀ x : ℝ, Irrational x →
      Dense {w : Circle | ∃ r ∈ R, w = Circle.exp (2 * Real.pi * x * r)} := by
  sorry

end OMA.S_mo_475589

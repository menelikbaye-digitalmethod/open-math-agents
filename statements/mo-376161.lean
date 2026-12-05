import Mathlib

/-!
# Can a path-connected domain be completely surrounded by 4 translates?

Source: https://mathoverflow.net/questions/376161
Credit: @MBMMurad

The question: "Does there exist a compact path-connected set A ⊆ ℂ such that:
A ∩ (A+1) = A ∩ (A+i) = ∅, A ∩ (A+1+i) ≠ ∅, and A ∩ (A+1-i) ≠ ∅?" No answer has been posted;
the comments sketch a possible Euler-characteristic argument on the torus `ℂ/ℤ[i]` and point out
a gap in it, without settling the question.

Formalization notes:
* `translateSet A w` is the translate `A + w = {a + w | a ∈ A}`.
* `main` is the existence statement exactly as asked.
-/

namespace OMA.S_mo_376161

/-- The translate `A + w`. -/
def translateSet (A : Set ℂ) (w : ℂ) : Set ℂ := (· + w) '' A

/-- Some compact path-connected `A ⊆ ℂ` misses `A + 1` and `A + i` but meets `A + 1 + i` and
`A + 1 - i`. -/
theorem main : ∃ A : Set ℂ, IsCompact A ∧ IsPathConnected A ∧
    A ∩ translateSet A 1 = ∅ ∧ A ∩ translateSet A Complex.I = ∅ ∧
    (A ∩ translateSet A (1 + Complex.I)).Nonempty ∧ (A ∩ translateSet A (1 - Complex.I)).Nonempty := by
  sorry

end OMA.S_mo_376161

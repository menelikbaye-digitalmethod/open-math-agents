import Mathlib

/-!
# Non meager union of lines

Source: https://mathoverflow.net/questions/225412 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: suppose every subset of the real line of size `aleph_1` is meager. Can we conclude
that any union of `aleph_1` lines in the plane is also meager? (The asker notes that with meager
replaced by null this was answered negatively by Shelah and Steprans, and does not know whether
the category analogue has been studied. The question has no answer on the source page.)

`main` states the affirmative answer, as an implication; a disproof would show that the
implication is refutable, which in particular would settle the hypothesis.

Formalization notes.
* Meager is Mathlib's `IsMeagre`, in `ℝ` and in the plane `ℝ × ℝ` respectively.
* A line in the plane is a set `{p + t • v : t ∈ ℝ}` with `v ≠ 0`.
* A union of `aleph_1` lines is the union of a family of lines of cardinality `aleph_1`.
* The statement is an implication between two assertions about the real numbers; whether it is
  provable may depend on the set-theoretic background, as is usual for such questions.
-/

namespace OMA.S_mo_225412

open Cardinal

/-- If every set of reals of size `ℵ₁` is meagre, then every union of `ℵ₁` lines in the plane is
meagre. -/
theorem main : (∀ S : Set ℝ, #S = ℵ₁ → IsMeagre S) →
    ∀ L : Set (Set (ℝ × ℝ)), #L = ℵ₁ →
      (∀ l ∈ L, ∃ p v : ℝ × ℝ, v ≠ 0 ∧ l = {x | ∃ t : ℝ, x = p + t • v}) →
      IsMeagre (⋃₀ L) := by
  sorry

end OMA.S_mo_225412

import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index

/-!
# Is translation by the free group (in two generators) on a certain completion of the group an amenable action?

Source: https://mathoverflow.net/questions/168559 (asked in May 2014).
Credit: @yhay81

Let `𝔽₂ = ⟨a, b⟩` and let `α` be the endomorphism of `𝔽₂` with `α(a) = a²`, `α(b) = b²`. The
question notes: "the index `[𝔽₂ : α(𝔽₂)]` is infinite as the family `((ab)^k)_{k ≥ 1}` yields
mutually distinct left-cosets in `𝔽₂ / α(𝔽₂)`."

Stated here: that remark. With `a = of 0`, `b = of 1` in `FreeGroup (Fin 2)`, the elements
`(ab)^j` and `(ab)^k` lie in different left cosets of `α(𝔽₂)` for `j ≠ k`, and the index of
`α(𝔽₂)` is infinite (`Subgroup.index` is `0` for infinite index).

Not stated here: the `C*`-algebra `D`, the translation action of `𝔽₂` on it, and the question
whether that action is amenable.
-/

namespace OMA.S_mo_168559

/-- The endomorphism `a ↦ a²`, `b ↦ b²` of the free group on `a = of 0`, `b = of 1`. -/
def α : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun i => FreeGroup.of i ^ 2

/-- `ab` in `𝔽₂`. -/
def ab : FreeGroup (Fin 2) := FreeGroup.of 0 * FreeGroup.of 1

/-- The powers of `ab` lie in distinct left cosets of `α(𝔽₂)`, so its index is infinite. -/
theorem main :
    (∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range) ∧ α.range.index = 0 := by
  sorry

end OMA.S_mo_168559

import Mathlib

/-!
# Linear independence of shifted functions

Source: Artem Semidetnov, MathOverflow question 506174, CC BY-SA 4.0.
https://mathoverflow.net/questions/506174/linear-independence-of-shifted-functions

The question proposes the domain of smooth functions with compact support, and
the author reiterates this version in a comment after an unrestricted example
is given. The statement below asks the question on that domain for real and
complex functions. A common positive constant for the two scalar fields is
equivalent to separate positive constants by taking their minimum.
-/

open scoped ContDiff

namespace OMA.S_mo_506174

/-- The bound over the scalar field 𝕂 for a fixed shift, dilation and constant. -/
def expansionBound (𝕂 : Type) [RCLike 𝕂] (a b k : ℝ) : Prop :=
  ∀ (n : ℕ) (F : Fin n → ℝ → 𝕂),
    (∀ i, ContDiff ℝ ∞ (F i) ∧ HasCompactSupport (F i)) →
    let V := Submodule.span 𝕂 (Set.range F)
    let VA := Submodule.span 𝕂 (Set.range fun i x => F i (x - a))
    let VB := Submodule.span 𝕂 (Set.range fun i x => F i (b * x))
    let X : Submodule 𝕂 (ℝ → 𝕂) := V ⊔ VA ⊔ VB
    (1 + k) * (Module.finrank 𝕂 V : ℝ) ≤ (Module.finrank 𝕂 X : ℝ)

/-- For each shift and dilation, does a uniform positive expansion constant exist? -/
theorem main :
    ∀ a b : ℝ, a ≠ 0 → 0 < b → b < 1 →
      ∃ k : ℝ, 0 < k ∧ expansionBound ℝ a b k ∧ expansionBound ℂ a b k := by
  sorry

end OMA.S_mo_506174

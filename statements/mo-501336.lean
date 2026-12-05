import Mathlib

/-!
# Composition of two functions is holomorphic and second is holomorphic then first is holomorphic

Source: https://mathoverflow.net/questions/501336 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `f, g : C^n -> C^n`, where `g` is surjective, `f ∘ g` is holomorphic and `g` is
holomorphic. Is `f` holomorphic? The asker notes that this is true in the 1-dimensional case and
asks about dimension `n`. The question has no answer on the source page.

`main` states the affirmative answer, for every dimension `n`; a disproof would answer no.

Formalization notes.
* `C^n` is `Fin n → ℂ`. A map between finite-dimensional complex vector spaces is holomorphic
  exactly when it is complex differentiable at every point (`Differentiable ℂ`).
* No regularity of `f` is assumed beyond what the question's first sentence states. A later edit of
  the question mentions the asker's special case (`f` a continuous bijection and `g` a quasi-finite
  polynomial map); that special case is not what is stated here.
-/

namespace OMA.S_mo_501336

/-- If `g` is a surjective holomorphic self-map of `ℂⁿ` and `f ∘ g` is holomorphic, then `f` is
holomorphic. -/
theorem main : ∀ (n : ℕ) (f g : (Fin n → ℂ) → (Fin n → ℂ)),
    Differentiable ℂ g → Function.Surjective g → Differentiable ℂ (f ∘ g) → Differentiable ℂ f := by
  sorry

end OMA.S_mo_501336

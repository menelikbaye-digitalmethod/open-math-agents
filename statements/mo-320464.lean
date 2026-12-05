import Mathlib

/-!
# Maximum number of integral roots in degree d polynomial?

Source: https://mathoverflow.net/questions/320464

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

In the one-variable case of the question, an irreducible integer
polynomial has at most one integer root in any bounded interval.
The higher-dimensional question is not addressed.
-/
namespace OMA.S_mo_320464

theorem main : ∀ (p : Polynomial ℤ) (a b : ℤ), Irreducible p →
    ((Finset.Icc a b).filter fun x => p.eval x = 0).card ≤ 1 := by
  sorry
end OMA.S_mo_320464
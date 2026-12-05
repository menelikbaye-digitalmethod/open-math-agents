import Mathlib

/-!
# Solving the positive-part term pointwise

Source: https://mathoverflow.net/questions/301754

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Writing w=-Δu and a=φ(u)≥0, the displayed PDE becomes the pointwise
scalar equation w+a max(0,g+w)=f. For every a≥0 this equation has the
unique explicit solution below. This is an algebraic reduction only; it
does not prove existence or regularity for the resulting elliptic PDE.
-/
namespace OMA.S_mo_301754

theorem main : ∀ (a g f w : ℝ), 0 ≤ a →
    (w + a * max 0 (g+w) = f ↔
      w = if 0 ≤ f+g then (f-a*g)/(1+a) else f) := by
  sorry
end OMA.S_mo_301754
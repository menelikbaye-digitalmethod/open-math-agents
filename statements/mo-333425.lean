import Mathlib

/-!
# A periodic base flow with no periodic lifted orbit

Source: https://mathoverflow.net/questions/333425
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This gives the product-torus example behind the observation about
lifting closed orbits. The base circle has period one. On the
invariant product torus, the two angular velocities are one and
sqrt(2), so no point returns at any positive time.
-/

namespace OMA.S_mo_333425

abbrev AngleCircle := AddCircle (1 : ℝ)

noncomputable def flow (t : ℝ) (p : AngleCircle × AngleCircle) : AngleCircle × AngleCircle :=
  (p.1+(t:AngleCircle), p.2+((Real.sqrt 2*t:ℝ):AngleCircle))

theorem main :
    (∀ p : AngleCircle × AngleCircle, (flow 1 p).1 = p.1) ∧
    (∀ (p : AngleCircle × AngleCircle) (t : ℝ), 0 < t → flow t p ≠ p) := by
  sorry

end OMA.S_mo_333425
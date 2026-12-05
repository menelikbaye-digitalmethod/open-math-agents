import Mathlib
/-! # Choosing the derivative of a flow
Source: https://mathoverflow.net/questions/423357

Counterexample on the circle R/Z, written in lifted coordinates. The reference
flow is (t,x) ↦ x+t; its time-one map fixes 0 mod Z and has multiplier 1.
Circle flows are represented by their real lifts F, equivariant under integer
translations. The allowed return time is arbitrary, not necessarily one.
We rule out even the weaker closeness requirement that the generator at 0
be within 1/2 of the reference generator 1. Thus in particular C¹-small
perturbations cannot realize the indicated arbitrarily small multiplier change.
-/
namespace OMA.S_mo_423357
 theorem main :
  ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, L ≠ 0 ∧ |L - 1| < δ ∧
    ∀ (F : Flow ℝ ℝ),
      (∀ (s x : ℝ) (n : ℤ), F s (x + n) = F s x + n) →
      ∀ v : ℝ, HasDerivAt (fun s => F s 0) v 0 → |v - 1| < 1 / 2 →
      ¬ ∃ (t : ℝ) (n : ℤ), 0 < t ∧ F t 0 = (n : ℝ) ∧
        HasDerivAt (fun x => F t x) L 0 := by sorry
end OMA.S_mo_423357

import Mathlib

/-! # Non-transverse intersection of submanifolds
Source: https://mathoverflow.net/questions/379751

Test for a perturbation-independent local unsigned multiplicity. Even for the
horizontal axis and a smooth graph y = f(x), such a multiplicity would have
to count the intersections after all sufficiently small transverse vertical
translations. The graph parametrization x ↦ (x,f(x)) is always regular;
transversality at level t is precisely nonvanishing of the slope at each root.
-/
namespace OMA.S_mo_379751

def hits (f : ℝ → ℝ) (r t : ℝ) : Set ℝ := {x | |x| < r ∧ f x = t}

theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → f 0 = 0 → deriv f 0 = 0 →
    (∃ s : ℝ, 0 < s ∧ hits f s 0 = {0}) →
    ∃ (m : ℕ) (r δ : ℝ), 0 < r ∧ 0 < δ ∧ hits f r 0 = {0} ∧
      ∀ t : ℝ, |t| < δ → (hits f r t).Finite →
        (∀ x ∈ hits f r t, deriv f x ≠ 0) → (hits f r t).ncard = m := by
  sorry

end OMA.S_mo_379751

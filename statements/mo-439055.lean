import Mathlib

/-!
# Equivalence of two solutions of the Sonin integral equation

Source: https://mathoverflow.net/questions/439055

For a smooth function `f : ℝ → ℝ` and a real parameter `s ∈ (-1, 1)`, define `s₊ = (s + 1) / 2`
and `s₋ = (s - 1) / 2`, and consider the two integral transforms on `(0, 1)`:
`A_{f,s}(x) = x^{s₋} d/dx ∫_x^1 ((t - x)^{s₊} / t^s) (d/dt ∫_0^t y^{s₊} (t - y)^{s₋} f(y) dy) dt`,
`B_{f,s}(x) = -x^{s₊} d/dx ∫_x^1 ((t - x)^{s₋} / t^s) (d/dt ∫_0^t y^{s₋} (t - y)^{s₊} f(y) dy) dt`.
Then `A_{f,s}` and `B_{f,s}` differ on `(0, 1)` by an `x`-independent constant multiple of
`Z_s(x) = x^{s₋} (1 - x)^{s₋}`.
-/

namespace OMA.S_mo_439055

open scoped ContDiff

noncomputable def sPlus (s : ℝ) : ℝ := (s + 1) / 2

noncomputable def sMinus (s : ℝ) : ℝ := (s - 1) / 2

noncomputable def innerA (f : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..t, y ^ (sPlus s) * (t - y) ^ (sMinus s) * f y

noncomputable def innerB (f : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..t, y ^ (sMinus s) * (t - y) ^ (sPlus s) * f y

noncomputable def transformA (f : ℝ → ℝ) (s x : ℝ) : ℝ :=
  x ^ (sMinus s) *
    deriv (fun u => ∫ t in u..(1 : ℝ), ((t - u) ^ (sPlus s) / t ^ s) * deriv (innerA f s) t) x

noncomputable def transformB (f : ℝ → ℝ) (s x : ℝ) : ℝ :=
  -x ^ (sPlus s) *
    deriv (fun u => ∫ t in u..(1 : ℝ), ((t - u) ^ (sMinus s) / t ^ s) * deriv (innerB f s) t) x

noncomputable def homogZ (s x : ℝ) : ℝ :=
  x ^ (sMinus s) * (1 - x) ^ (sMinus s)

theorem main :
    ∀ (f : ℝ → ℝ) (s : ℝ), ContDiff ℝ ∞ f → -1 < s → s < 1 →
      ∃ C : ℝ, ∀ x : ℝ, 0 < x → x < 1 →
        transformA f s x - transformB f s x = C * homogZ s x := by
  sorry

end OMA.S_mo_439055

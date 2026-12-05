import Mathlib

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_347042

/-- The Cauchy–Riemann operator `∂/∂z̄ = (∂/∂x + i ∂/∂y) / 2` applied to `φ : ℂ → ℂ` at `z`. -/
noncomputable def dbar (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I) / 2

/-- `φ` is a test function on `X`: it is `C^∞` (smooth, not merely analytic), has compact
support, and its support lies in `X`. -/
def IsTestFunction (X : Set ℂ) (φ : ℂ → ℂ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ X

/-- `u ∈ L^p_loc(X)`: `u` is `p`-integrable on every compact subset of `X`. -/
def LocLp (p : ℝ) (X : Set ℂ) (u : ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ X → MemLp u (ENNReal.ofReal p) (volume.restrict K)

/-- `∂̄u = f` on `X` in the sense of distributions:
`∫ u · ∂̄φ = - ∫ f · φ` for every test function `φ` on `X`. -/
def WeakDbarEq (X : Set ℂ) (u f : ℂ → ℂ) : Prop :=
  ∀ φ : ℂ → ℂ, IsTestFunction X φ → ∫ z, u z * dbar φ z = -∫ z, f z * φ z

/-- The weighted integral `∫_X |g(z)|^p (1 + |z|^2)^s dλ(z)` (as an extended real, so it may
be `∞`). -/
noncomputable def wInt (p s : ℝ) (X : Set ℂ) (g : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in X, ENNReal.ofReal (‖g z‖ ^ p * (1 + ‖z‖ ^ 2) ^ s)

/-- The `L^p` analogue of Hörmander's theorem on `ℂ` with weight parameter `a`, right-hand
weight exponent `b` (Hörmander's case is `p = 2`, `b = 2 - a`; the natural `L^p` analogue is
`b = p - a`) and constant `C`: for every connected open `X ⊆ ℂ` and every
`f ∈ L^p_loc(X)` with `∫_X |f|^p (1+|z|^2)^b < ∞`, the equation `∂̄u = f` has a solution
`u ∈ L^p_loc(X)` with `∫_X |u|^p (1+|z|^2)^(-a) ≤ C ∫_X |f|^p (1+|z|^2)^b`. -/
def HormanderLpEstimate (p a b : ℝ) (C : ℝ≥0) : Prop :=
  ∀ X : Set ℂ, IsOpen X → IsConnected X →
    ∀ f : ℂ → ℂ, LocLp p X f → wInt p b X f < ⊤ →
      ∃ u : ℂ → ℂ, LocLp p X u ∧ WeakDbarEq X u f ∧ wInt p (-a) X u ≤ C * wInt p b X f

/-- Answer to MO 347042: **no**, the same estimates do not hold for all `1 < p < ∞`.
For every `1 < p < 2` and every weight parameter `0 < a ≤ 1 - p/2` (a nonempty range of
Hörmander's admissible `a > 0`), the `L^p` version of Hörmander's estimate fails on `ℂ`
for every right-hand weight exponent `b` (in particular `b = p - a` and `b = 2 - a`) and every
constant `C`. -/
theorem main :
    ∀ p : ℝ, 1 < p → p < 2 → ∀ a : ℝ, 0 < a → a ≤ 1 - p / 2 →
      ∀ b : ℝ, ∀ C : ℝ≥0, ¬ HormanderLpEstimate p a b C := by
  sorry

end OMA.S_mo_347042

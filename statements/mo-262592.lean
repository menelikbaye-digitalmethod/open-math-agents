import Mathlib

/-!
# On finding simpler symmetries to differential equations
Source: https://mathoverflow.net/questions/262592

The source asks for a simpler representation and symmetry for a celestial
mechanics ODE and its orbital decay time integral. We exhibit the orbital
solution family and its symmetry and uniqueness on positive eccentricities,
and characterize the decay time integral by the unique regular solution to the
normalized local Heun equation on `[0, 1)`.
-/

namespace OMA.S_mo_262592

noncomputable def k : ℝ := 121 / 304
noncomputable def a : ℝ := 24 / 19
noncomputable def q : ℝ := 1181 / 2299

noncomputable def slope (x y : ℝ) : ℝ :=
  (12 / 19 : ℝ) * y * (1 + 73 / 24 * x^2 + 37 / 26 * x^4) /
    (x * (1 + k * x^2))

noncomputable def orbit (x : ℝ) : ℝ :=
  |x| ^ (12 / 19 : ℝ) * (1 + k * x^2) ^ (-2673170 / 3616327 : ℝ) *
    Real.exp (1776 / 1573 * x^2)

noncomputable def decay (e : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) * (1 + k * u^2) ^ q /
    (1 - u^2) ^ (3 / 2 : ℝ)

def regularHeun (w : ℝ → ℝ) : Prop :=
  w 0 = 1 ∧ ContinuousWithinAt w (Set.Ici 0) 0 ∧
  ∀ z ∈ Set.Ioo (0 : ℝ) 1,
    DifferentiableAt ℝ w z ∧ DifferentiableAt ℝ (deriv w) z ∧
    deriv (deriv w) z +
      ((1 + a) / z + (3 / 2 : ℝ) / (z - 1) - q / (z + 1 / k)) * deriv w z +
      (a * (3 / 2 - q) * z + a * (3 / (2 * k) + q)) /
        (z * (z - 1) * (z + 1 / k)) * w z = 0

theorem main :
    (∀ x c : ℝ, x ≠ 0 →
      HasDerivAt (fun t => c * orbit t) (slope x (c * orbit x)) x) ∧
    (∀ x y c : ℝ, slope (-x) (c * y) = -(c * slope x y)) ∧
    (∀ y : ℝ → ℝ, (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt y (slope x (y x)) x) →
      ∃ c : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ), y x = c * orbit x) ∧
    (∃ w : ℝ → ℝ, regularHeun w ∧
      (∀ e ∈ Set.Ico (0 : ℝ) 1, decay e = (e^2) ^ a / (2 * a) * w (e^2)) ∧
      ∀ v : ℝ → ℝ, regularHeun v → Set.EqOn v w (Set.Ico 0 1)) := by
  sorry

end OMA.S_mo_262592

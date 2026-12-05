import Mathlib

/-! # Pressure / Gauss Curvature relation in Plate theory
https://mathoverflow.net/questions/447965 -/

namespace OMA.S_mo_447965

noncomputable def dx (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => w s y) x

noncomputable def dy (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => w x s) y

noncomputable def biharmonic (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  dx (dx (dx (dx w))) x y + 2 * dx (dx (dy (dy w))) x y + dy (dy (dy (dy w))) x y

noncomputable def gauss (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (dx (dx w) x y * dy (dy w) x y - (dx (dy w) x y)^2) /
    (1 + (dx w x y)^2 + (dy w x y)^2)^2

/-- Even an arbitrary real-valued pointwise multiplier of the exact graph Gaussian
curvature cannot make the proposed identity hold for all smooth loaded plates. -/
theorem main :
    ¬ ∃ C : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ,
      ∀ (w : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ) (D t : ℝ),
        ContDiff ℝ ⊤ (fun z : ℝ × ℝ => w z.1 z.2) → 0 < D → 0 < t →
        (∀ x y, biharmonic w x y = p x y / D) →
        ∀ x y, C w D t x y * gauss w x y / t = p x y / D := by sorry

end OMA.S_mo_447965

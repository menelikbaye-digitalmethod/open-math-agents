import Mathlib

/-!
# Recovery of an autonomous angular speed from a density on the circle

Source: https://mathoverflow.net/questions/228975 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

Use the clockwise angular coordinate, measured in turns, so the circle is ℝ/ℤ.
The observation consists of the density at every forward time. A speed transports
it if the continuity equation holds against every continuously differentiable
test function on each coordinate interval, including both endpoint fluxes.
The source leaves the reconstruction criterion open. We ask when the compatible
positive autonomous speed is unique, allowing a continuous density to vanish.
-/

namespace OMA.S_mo_228975

open Set Function MeasureTheory
open scoped ContDiff

def Density (p : ℝ → ℝ → ℝ) : Prop := ∀ t ≥ 0, Continuous (p t) ∧ Periodic (p t) 1 ∧
  (∀ x, 0≤p t x) ∧ ∫ x in (0:ℝ)..1, p t x = 1

def Transports (p : ℝ → ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 w ∧ Periodic w 1 ∧ (∀ x, 0<w x) ∧
  ∀ t ≥ 0, ∀ a b : ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
    HasDerivWithinAt (fun s => ∫ x in a..b, φ x*p s x)
      (φ a*w a*p t a-φ b*w b*p t b + ∫ x in a..b, deriv φ x*w x*p t x) (Ici 0) t

def Stationary (p : ℝ → ℝ → ℝ) := ∀ t ≥ 0, p t=p 0

theorem main : ∀ (p : ℝ → ℝ → ℝ) (w : ℝ → ℝ), Density p → Transports p w →
    ((∀ v, Transports p v → v=w) ↔ ¬ Stationary p) := by
  sorry

end OMA.S_mo_228975

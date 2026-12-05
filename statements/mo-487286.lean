import Mathlib

/-! # Finding particular solution of linear differential equation of third order
Source: https://mathoverflow.net/questions/487286 -/

open Asymptotics
open scoped Topology

namespace OMA.S_mo_487286

noncomputable def dx (P : ℝ → ℝ → ℝ) (h x : ℝ) : ℝ := deriv (P h) x
noncomputable def dh (P : ℝ → ℝ → ℝ) (h x : ℝ) : ℝ := deriv (fun t => P t x) h

noncomputable def smallH (h x : ℝ) : ℝ :=
  -(h/2)^2*x/(1-x) - (h/2)^4*x/(1-x)^4 -
  2*(h/2)^6*(1+x)*x/(1-x)^7 -
  (h/2)^8*x*(5+14*x+5*x^2)/(1-x)^10

noncomputable def smallX (h x : ℝ) : ℝ :=
  -(1 + Real.sqrt (1-h^2))/2*x + h^2*x^2/(4*(1-h^2))

/-- Local classical solvability with both prescribed expansions. For the
small-x expansion, retain the terms whose coefficients are fully displayed. -/
theorem main : ∃ (P : ℝ → ℝ → ℝ) (r : ℝ), 0 < r ∧ r < 1 ∧
    (∀ h x : ℝ, |h| < r → |x| < r →
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ => P p.1 p.2) (h,x) ∧
      let A := x * dx (dx (dx P)) h x
      let B := h * dh (dh (dh P)) h x
      let C := x^3 * dx (dx (dx P)) h x + 3*x^2*h * dx (dx (dh P)) h x +
        3*x*h^2 * dx (dh (dh P)) h x + h^3 * dh (dh (dh P)) h x
      A = C ∧ A = B ∧ B = C) ∧
    (∀ x : ℝ, |x| < r → (fun h => P h x - smallH h x) =O[𝓝[≠] (0 : ℝ)] (fun h => h^10)) ∧
    (∀ h : ℝ, |h| < r → (fun x => P h x - smallX h x) =O[𝓝[≠] (0 : ℝ)] (fun x => x^3)) := by sorry

end OMA.S_mo_487286

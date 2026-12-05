import Mathlib

/-!
# Conservation laws for the modified Degasperis–Procesi equation

Source: https://mathoverflow.net/questions/242796
Credit: @harryxo

Darós asks whether the modified Degasperis–Procesi equation
$u_t-u_{xxt}=u u_{xxx}+3u_xu_{xx}-4u^2u_x$ has conservation laws,
in the context of integrals conserved by smooth spatially periodic flows.

Formalization notes
* The arguments of `u` are space and time, in that order. The time derivative of
  `u - uₓₓ` is the left side of the equation.
* A conserved integral has a smooth density depending on a finite list of spatial
  derivatives, starting with the function value. Its integral over any positive period
  agrees at any two times between which the equation holds. Smooth profiles and periodicity
  are expressed on the whole plane, and the equation is only required during the time interval.
* Nontriviality means that, for each positive period, the integral distinguishes two
  solutions. A disproof would rule out a density with these properties.
-/

namespace OMA.S_mo_242796

open scoped ContDiff

/-- Differentiate a profile in the spatial variable. -/
noncomputable def dx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y => u y t) x

/-- The modified equation, written with the time derivative of the momentum. -/
def Equation (u : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x : ℝ, deriv (fun s => u x s - dx (dx u) x s) t =
    u x t * dx (dx (dx u)) x t + 3 * dx u x t * dx (dx u) x t -
      4 * u x t ^ 2 * dx u x t

/-- The integral of a local density over one spatial period. -/
noncomputable def conservedIntegral {n : ℕ} (density : (Fin (n + 1) → ℝ) → ℝ)
    (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, density (fun k => iteratedDeriv k.val (fun y => u y t) x)

theorem main : ∃ (n : ℕ) (density : (Fin (n + 1) → ℝ) → ℝ),
    ContDiff ℝ ∞ density ∧ ∀ L : ℝ, 0 < L →
      (∀ (u : ℝ → ℝ → ℝ) (a b : ℝ),
        ContDiff ℝ ∞ (Function.uncurry u) →
        (∀ t, Function.Periodic (fun x => u x t) L) →
        (∀ t ∈ Set.uIcc a b, Equation u t) →
        conservedIntegral density L u a = conservedIntegral density L u b) ∧
      (∃ u v : ℝ → ℝ → ℝ,
        ContDiff ℝ ∞ (Function.uncurry u) ∧ ContDiff ℝ ∞ (Function.uncurry v) ∧
        (∀ t, Function.Periodic (fun x => u x t) L ∧
          Function.Periodic (fun x => v x t) L ∧ Equation u t ∧ Equation v t) ∧
        conservedIntegral density L u 0 ≠ conservedIntegral density L v 0) := by
  sorry

end OMA.S_mo_242796

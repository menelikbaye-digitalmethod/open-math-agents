import Mathlib

/-!
# Riccati / Josephson junction equation: density of case (b) among parameters with a 2π-periodic solution

Source: https://mathoverflow.net/questions/286464
-- Credit: @max-otc

Claim (asked by Julian Newman): for the ODE on the circle
`θ' = -a sin θ + k + A cos t  (mod 2π)`,
for every `(a,k,A) ∈ ℝ³` for which there is at least one 2π-periodic solution, there are
parameters `(ã,k̃,Ã)` arbitrarily close to `(a,k,A)` for which case (b) holds, i.e. there are
exactly two periodic solutions (one stable, one unstable).

Conventions:
* A solution is a function `θ : ℝ → ℝ` with `θ' (t) = -a sin (θ t) + k + A cos t` for all `t`
  (a lift of a solution on the circle `ℝ/2πℤ`).
* A solution is 2π-periodic on the circle if `θ (t + 2π) ≡ θ t (mod 2π)` for all `t`.
* Case (b) is the time-2π map (a Möbius map of the circle) having exactly two fixed points on
  the circle. For a Möbius map this is the hyperbolic case, with one stable and one unstable
  fixed point. The fixed points are counted via initial values `x ∈ [0, 2π)` whose solution
  `θ` with `θ 0 = x` satisfies `θ (2π) ≡ x (mod 2π)`.
-/

namespace OMA.S_mo_286464

/-- `θ` is a (lifted) solution of `θ' = -a sin θ + k + A cos t`. -/
def IsSol (a k A : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt θ (-a * Real.sin (θ t) + k + A * Real.cos t) t

/-- There is a `2π`-periodic solution on the circle `ℝ/2πℤ`. -/
def HasPeriodicSol (a k A : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, IsSol a k A θ ∧ ∀ t : ℝ, ∃ n : ℤ, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi * n

/-- Initial values in `[0, 2π)` of `2π`-periodic solutions, i.e. the fixed points of the
time-`2π` map on the circle. -/
def fixedPts (a k A : ℝ) : Set ℝ :=
  {x : ℝ | x ∈ Set.Ico 0 (2 * Real.pi) ∧
    ∃ θ : ℝ → ℝ, IsSol a k A θ ∧ θ 0 = x ∧ ∃ n : ℤ, θ (2 * Real.pi) = x + 2 * Real.pi * n}

/-- Case (b): exactly two periodic solutions (one stable, one unstable). -/
def CaseB (a k A : ℝ) : Prop := (fixedPts a k A).encard = 2

theorem main :
    ∀ a k A : ℝ, HasPeriodicSol a k A →
      ∀ ε : ℝ, 0 < ε →
        ∃ a' k' A' : ℝ, |a' - a| < ε ∧ |k' - k| < ε ∧ |A' - A| < ε ∧ CaseB a' k' A' := by
  sorry

end OMA.S_mo_286464

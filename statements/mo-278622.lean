import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Fast large-time probabilities for a logistic-binomial growth process

Source: https://mathoverflow.net/questions/278622
Formalization: @davidNbreslauer. The question's author described a dynamic
program. The acceleration here uses Cayley–Hamilton and binary powering of
a scalar polynomial modulo the characteristic polynomial (Fiduccia, 1985).
-/

namespace OMA.S_mo_278622
open Polynomial
open scoped BigOperators
noncomputable section

def success (b₀ b₁ : ℝ) (u : ℕ) : ℝ :=
  1 / (1 + Real.exp (-(b₀+b₁*u)))

/-- Transition from total u to v. Increments conditional on u are binomial
with M-u remaining trials and the state-dependent logistic probability. -/
def transition (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) : ℝ :=
  if u ≤ v ∧ v ≤ M then
    ((M-u).choose (v-u) : ℝ) * success b₀ b₁ u ^ (v-u) *
      (1-success b₀ b₁ u) ^ (M-v)
  else 0

/-- The marginal mass from initial total zero, by the law of total probability. -/
def mass (M : ℕ) (b₀ b₁ : ℝ) : ℕ → ℕ → ℝ
  | 0, v => if v=0 then 1 else 0
  | t+1, v => ∑ u ∈ Finset.range (v+1), mass M b₀ b₁ t u * transition M b₀ b₁ u v

def characteristic (M m : ℕ) (b₀ b₁ : ℝ) : ℝ[X] :=
  ∏ u : Fin (m+1), (X-C ((1-success b₀ b₁ u)^(M-u.val)))

/-- Modular exponentiation by squaring, reusing the one half-exponent
subproblem. Each nonzero binary digit needs at most one extra multiplication. -/
def binaryRun (P : ℝ[X]) : ℕ → ℝ[X] × ℕ
  | 0 => (1,0)
  | t+1 =>
    let H := binaryRun P ((t+1)/2)
    ((H.1^2 * X^((t+1)%2)) %ₘ P, H.2+1)
termination_by t => t
decreasing_by omega

def binaryPower (P : ℝ[X]) (t : ℕ) : ℝ[X] := (binaryRun P t).1

theorem main : ∀ (M m : ℕ), m≤M → ∀ (b₀ b₁ : ℝ) (t : ℕ),
    (∀ v, 0 ≤ mass M b₀ b₁ t v) ∧
    (∑ v ∈ Finset.range (M+1), mass M b₀ b₁ t v = 1) ∧
    let P := characteristic M m b₀ b₁
    let R := binaryPower P t
    R.natDegree ≤ m ∧
    mass M b₀ b₁ t m = (∑ j ∈ Finset.range (m+1), R.coeff j * mass M b₀ b₁ j m) ∧
    (binaryRun P t).2 = (if t=0 then 0 else t.log2+1) := by
  sorry

end
end OMA.S_mo_278622

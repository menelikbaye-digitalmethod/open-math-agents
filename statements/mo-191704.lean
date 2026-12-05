import Mathlib

/-!
# Derivative of Wronskian

Source: https://mathoverflow.net/questions/191704 (Withoutsugar, 29 December 2014; CC BY-SA 3.0)
Credit: @dzako

The question (MathOverflow 191704) reads:
  In the proof of Theorem 2 in this paper [...] it is claimed that if the Wronskian of two
  solutions `y₁, y₂` to the differential equation
    `-y''_i(x) + q(x) y_i(x) = λ_i y_i(x)`
  is zero at some position `x₀` (so `W(y₁, y₂)(x₀) = 0`) then we also have that
  `W'(y₁, y₂)(x₀) = 0`. I first thought that this is a trivial consequence of Abel's identity,
  but then I noticed that the two `y_i`'s satisfy different ODE's, in the sense that `λ₁ ≠ λ₂`.
  Thus, Abel's identity no longer holds and I could not see why this is then the case. Does
  anybody here have an idea, where this comes from?
In a comment the asker stresses that `q` is a general function of `x` (not a constant).

What is stated: the claim quoted in the question, for solutions on an arbitrary open interval:
if `λ₁ ≠ λ₂`, `y₁` and `y₂` solve the two equations on the interval, and their Wronskian
`W = y₁ y₂' - y₁' y₂` vanishes at a point `x₀` of the interval, then `W'(x₀) = 0`.
The question asks why this holds; the statement is the claim itself, to be proved or refuted.

Conventions.
* The eigenvalue parameters `λ₁`, `λ₂` are written `l₁`, `l₂` (`λ` is reserved in Lean).
* The potential `q` is continuous on the interval (so solutions are `C²` there).
* A solution of `-y'' + q y = l y` on the open interval `(a, b)` is a function `y` that is
  differentiable at every point of `(a, b)`, whose derivative `deriv y` is again differentiable
  there with `(deriv y)' = q y - l y`.
* The Wronskian is `W(y₁, y₂)(x) = y₁(x) y₂'(x) - y₁'(x) y₂(x)` and `W'(x₀)` is its derivative at
  `x₀` (it exists, as `W` is differentiable on the interval).
-/

namespace OMA.S_mo_191704

open Set

/-- The Wronskian `W(y₁, y₂) = y₁ y₂' - y₁' y₂`. -/
noncomputable def wronskian (y₁ y₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  y₁ x * deriv y₂ x - deriv y₁ x * y₂ x

/-- `y` solves `-y'' + q y = l y` on the open interval `(a, b)`. -/
def IsSolution (a b : ℝ) (q : ℝ → ℝ) (l : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo a b, HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (q x * y x - l * y x) x

/-- **MathOverflow 191704.** The claim in question: for solutions of `-y'' + q y = l₁ y` and
`-y'' + q y = l₂ y` with `l₁ ≠ l₂`, a zero of the Wronskian is a zero of its derivative. -/
theorem main :
    ∀ (a b : ℝ) (q : ℝ → ℝ) (l₁ l₂ : ℝ) (y₁ y₂ : ℝ → ℝ) (x₀ : ℝ),
      ContinuousOn q (Ioo a b) → l₁ ≠ l₂ →
      IsSolution a b q l₁ y₁ → IsSolution a b q l₂ y₂ →
      x₀ ∈ Ioo a b → wronskian y₁ y₂ x₀ = 0 →
      deriv (wronskian y₁ y₂) x₀ = 0 := by
  sorry

end OMA.S_mo_191704

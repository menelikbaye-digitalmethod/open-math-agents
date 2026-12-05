import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic

/-!
# No bound on the number of components of zero sets via a fixed algebraic ODE

Source: https://mathoverflow.net/questions/428780

The question asks whether, for a real-analytic `f` on `[0,1]^n` of finite differential
transcendence degree, the number of connected components of its zero set can be bounded in terms
of `n`, the differential transcendence degree of `f`, the degrees of the polynomials in a
characteristic set for `f`, and the sizes of their coefficients. The asker's example is
`f(x) = cos(αx)`, which satisfies `f'' = -α² f`.

The answer is no. Differentiating once more eliminates `α`: every `f(x) = cos(αx)` satisfies
`f''' f - f'' f' = 0`, an algebraic differential equation with integer coefficients that does not
depend on `α`. As `α` grows, the number of zeros of `cos(αx)` in `[0,1]` grows without bound.

The statement below, in dimension `n = 1`: no number `B` bounds the number of connected
components of the zero set in `[0,1]` for all nonzero real-analytic `f` on `[0,1]` that satisfy
this one fixed equation. All the quantities in the question are then fixed, so no bound in terms
of them can exist. The number of components is counted with `Set.encard`, so infinitely many
components do not count as a small number.
-/

namespace OMA.S_mo_428780

/-- The zero set of `f` in `[0,1]`. -/
def zeroSet (f : ℝ → ℝ) : Set ℝ := {y | y ∈ Set.Icc (0 : ℝ) 1 ∧ f y = 0}

/-- The connected components of the zero set of `f` in `[0,1]`. -/
def zeroComponents (f : ℝ → ℝ) : Set (Set ℝ) :=
  {C | ∃ x ∈ zeroSet f, C = connectedComponentIn (zeroSet f) x}

theorem main :
    ¬ ∃ B : ℕ, ∀ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Set.Icc 0 1) →
      (∃ x ∈ Set.Icc (0 : ℝ) 1, f x ≠ 0) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        iteratedDeriv 3 f x * f x - iteratedDeriv 2 f x * deriv f x = 0) →
      (zeroComponents f).encard ≤ B := by
  sorry

end OMA.S_mo_428780

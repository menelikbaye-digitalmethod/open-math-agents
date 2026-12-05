import Mathlib

/-!
# Hoeffding-type bound for the l1 deviation of the empirical mean of bounded random vectors

Source: https://mathoverflow.net/questions/306789
Credit: @thomasfredrickson

The question: for n i.i.d. samples x_1, ..., x_n of a bounded real random variable X in [a, b],
Hoeffding gives  P(|(1/n) sum x_i - E X| >= eps) <= 2 exp(-2 n eps^2 / (b - a)^2).  For n i.i.d.
samples of a bounded random vector X, do we have a similar bound for
P(||(1/n) sum x_i - E X||_1 >= eps) ?
A comment by Mark Meckes (https://mathoverflow.net/questions/306789#comment763172_306789) points
to Theorem 2.1 of the paper at doi 10.1016/0047-259X(76)90001-4, which yields a bound.

Formalization notes:
* Vectors live in `Fin d → ℝ`; `l1norm v = ∑ j, |v j|` is the l1 norm. A bounded random vector
  is one whose coordinates lie almost surely in an interval `[a, b]` (every bounded set lies in
  such a box).
* The samples are `x : Fin n → Ω → (Fin d → ℝ)`, mutually independent (`iIndepFun`) and each with
  the law of `X` (`IdentDistrib`); `E X` is the vector of coordinate means `∫ ω, X ω j ∂P`.
* A similar bound means a bound of the same shape as Hoeffding's,  C * exp(-c * n * eps^2)  with
  `c > 0`, where the constants `C` and `c` may depend only on the dimension `d` and on `a`, `b`
  (as Hoeffding's constant depends on `b - a`), and not on `n`, `eps` or the distribution.
  `main` asserts that such a bound exists, for all `n ≥ 1` and `eps > 0`.
-/

namespace OMA.S_mo_306789

open MeasureTheory ProbabilityTheory

/-- The l1 norm of a vector in `ℝ^d`. -/
def l1norm {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ j, |v j|

theorem main :
    ∀ (d : ℕ) (a b : ℝ), ∃ C c : ℝ, 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → (Fin d → ℝ)), (∀ᵐ ω ∂P, ∀ j, X ω j ∈ Set.Icc a b) →
        ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → Ω → (Fin d → ℝ)),
          iIndepFun x P → (∀ i, IdentDistrib (x i) X P P) →
          ∀ ε : ℝ, 0 < ε →
            P.real {ω | ε ≤ l1norm (fun j => (1 / (n : ℝ)) * ∑ i, x i ω j - ∫ ω', X ω' j ∂P)}
              ≤ C * Real.exp (-(c * n * ε ^ 2)) := by
  sorry

end OMA.S_mo_306789

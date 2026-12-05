import Mathlib

/-!
# Does L^2((0, 1]) contain (L^infty((0, 1]))^2 as L^infty((0, 1])-modules?

Source: https://mathoverflow.net/questions/253341
Credit: @xor2k

The question (MathOverflow 253341) reads, in full:
  Does L^2((0, 1]) contain (L^infty((0, 1]))^2 as L^infty((0, 1])-modules?
  Here L^infty((0, 1]) is just treated as a ring.

Reading choices:
* Functions are complex valued and (0, 1] carries Lebesgue measure: the measure `μ` below is the
  Lebesgue measure on the real line restricted to `Set.Ioc 0 1`, and `L^p((0, 1])` is the Mathlib
  space `Lp ℂ p μ` of a.e. classes. (With real valued functions the answer is the same and the
  argument is identical.)
* L^infty acts on itself and on L^2 by pointwise multiplication; this is the Mathlib scalar
  multiplication of `Lp` functions by `Lp` functions for exponents with 1/p + 1/q = 1/r
  (here infty, infty, infty and infty, 2, 2). Mathlib has no ring instance on `Lp ℂ ∞ μ`, so the
  module structure is used only through this pointwise action.
* M contains N as R-modules means: there is an injective R-module homomorphism from N to M. An
  L^infty-module homomorphism from (L^infty)^2 to L^2 is an additive map `φ` with
  `φ (a • x, a • y) = a • φ (x, y)` for all `a`, `x`, `y` in L^infty.

`main` states the answer yes, so a proof of its negation answers the question with no.
-/

namespace OMA.S_mo_253341

open MeasureTheory

/-- Lebesgue measure on the interval (0, 1]. -/
noncomputable abbrev μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- There is an injective L^infty((0, 1])-module homomorphism from (L^infty((0, 1]))^2 to
L^2((0, 1]). -/
theorem main :
    ∃ φ : (Lp ℂ ⊤ μ × Lp ℂ ⊤ μ) →+ Lp ℂ 2 μ,
      (∀ (a : Lp ℂ ⊤ μ) (x : Lp ℂ ⊤ μ × Lp ℂ ⊤ μ),
        φ ((a • x.1 : Lp ℂ ⊤ μ), (a • x.2 : Lp ℂ ⊤ μ)) = (a • φ x : Lp ℂ 2 μ)) ∧
      Function.Injective φ := by
  sorry

end OMA.S_mo_253341

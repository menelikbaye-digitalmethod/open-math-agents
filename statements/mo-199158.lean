import Mathlib

/-!
# Global existence for infinite dimensional ODE

Source: https://mathoverflow.net/questions/199158
Credit: @xor2k

The question (quoted from the post, formulas as in the source):

  Let us consider the ODE x' = F(t,x) in an infinite-dimensional Banach space E, where the
  flux F is defined and continous from the whole R x E into E.
  (1) Question 1. Assuming ||F(t,x)|| <= alpha(t) ||x||, with alpha in L^1_loc(R), (*)
  is probably not sufficient for global existence: it should be a variation on
  J. Dieudonne's counterexamples for infinite dimensional ODEs.
  (2) Question 2. However I do believe that solutions of linear equations (i.e.
  F(t,x)=A(t) x, A(t) bounded endomorphism of E, depending continuously on t)
  do exist globally. Why? Note that it is of course obvious for a constant A, since we have
  in this case the explicit solution e^{tA}x(0).

What is stated. The post poses two labelled questions, and both are stated, as one
conjunction, in the form the poser expects:

* `Q1`: condition (*) is not sufficient for global existence. That is, there are a real
  Banach space `E`, a jointly continuous `F : R x E -> E` and a locally integrable
  `alpha : R -> R` with `||F(t,x)|| <= alpha(t) ||x||` for all `t, x`, and a starting point
  `x0` such that no differentiable `x : R -> E` with `x 0 = x0` solves `x' = F(t,x)` on all
  of `R`. (Such an `E` is necessarily infinite-dimensional: in finite dimension Peano plus the
  linear bound gives global solutions, so the existential form is faithful to the post.)
* `Q2`: for every real Banach space `E`, every continuous `A : R -> (E ->L[R] E)` and every
  `x0`, there is `x : R -> E`, differentiable at every `t`, with `x 0 = x0` and
  `x'(t) = A(t) (x t)` for all real `t` (a global solution).

Reading choices.
* Banach space: real normed space, complete (`CompleteSpace`); scalars `R`.
* Global existence means a solution defined and differentiable on all of `R` (both time
  directions), with the initial condition at time `0` (any other initial time is the same
  up to a time shift).
* Q1: `F` continuous on `R x E` jointly (`Continuous (Function.uncurry F)`), `alpha` locally
  integrable for Lebesgue measure. `alpha` may be taken to have any sign; the bound forces it
  to be nonnegative wherever `x` can be nonzero.
* Q2: 'depending continuously on t' is read in the operator norm topology of `E ->L[R] E`.
* The Banach spaces are taken in `Type` (universe 0).

Disclosure: the only answer on the page (answer 289645, score 2, not accepted) settles
Question 2 (Neumann series for the resolvent). No answer addresses Question 1. The
question has no accepted answer as of the dump (April 2024); later answers were not
available.
-/

namespace OMA.S_mo_199158

open MeasureTheory

/-- Question 1: the bound (*) does not imply global existence. -/
def Q1 : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (F : ℝ → E → E) (α : ℝ → ℝ),
    Continuous (Function.uncurry F) ∧ LocallyIntegrable α volume ∧
    (∀ t x, ‖F t x‖ ≤ α t * ‖x‖) ∧
    ∃ x₀ : E, ¬ ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (F t (x t)) t

/-- Question 2: linear equations with continuous bounded coefficients have global
solutions. -/
def Q2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → E →L[ℝ] E), Continuous A →
    ∀ x₀ : E, ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (A t (x t)) t

theorem main : Q1 ∧ Q2 := by
  sorry

end OMA.S_mo_199158

import Mathlib

/-!
# A boundary recurrence whose right limit need not exist

Source: guigux, MathOverflow question 338328 (2019-08-14),
https://mathoverflow.net/questions/338328 (CC BY-SA 4.0).
The question asks how to evaluate the limit at zero of a solution from given
boundary data. No regularity of these data or extension to zero is required.
The formulation below answers the question negatively in this generality:
there are admissible data and a solution for which there is no limit to compute.
This does not assert anything about smooth boundary data. Functions are written
on the reals, but their values outside the indicated source intervals are unused.
-/
namespace OMA.S_mo_338328
open Filter Set
open scoped Topology

def Solves (a : ℝ) (g f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (1/2 : ℝ) a, f x = g x) ∧
    ∀ x ∈ Ioo (0 : ℝ) (1/2), f x =
      (1/2) * f (a*x) + (1/4)*(1-x)*f (a*x/(1-x)) + (1/4)*(1+x)*f (a*x/(1+x))

/-- The recurrence and its prescribed boundary values do not guarantee a right limit. -/
theorem main : ∃ (a : ℝ) (g f : ℝ → ℝ), 1 < a ∧ a < 3/2 ∧ Solves a g f ∧
    ¬ ∃ L : ℝ, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  sorry

end OMA.S_mo_338328

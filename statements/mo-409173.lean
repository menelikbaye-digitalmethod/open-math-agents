import Mathlib

/-!
# Almost isometric complemented copies of L₁ in duals versus isometric ones

Source: https://mathoverflow.net/questions/409173
Credit: Sudharsan Rajendiran

Question (MathOverflow 409173): suppose X is a Banach space such that for every ε > 0 the dual
X* contains a subspace (1+ε)-isomorphic to L₁[0,1] which is (1+ε)-complemented in X*. Must X*
contain a subspace isometric to L₁[0,1] which is 1-complemented in X*?
The asker writes that they think the answer is probably negative. We state that negative
direction: there is a Banach space X with the almost isometric property whose dual has no
isometric, 1-complemented copy of L₁[0,1].

Formalization conventions:
* Scalars are real; L₁[0,1] is `Lp ℝ 1` for Lebesgue measure restricted to `Set.Icc 0 1`.
* A subspace of E that is (1+ε)-isomorphic to L₁[0,1] is the range of a bounded linear map
  T with ‖f‖ ≤ ‖T f‖ ≤ (1+ε)‖f‖ (Banach-Mazur distance at most 1+ε, after rescaling).
* A subspace is c-complemented if it is the range of an idempotent bounded operator P on E
  with ‖P‖ ≤ c.
* X* is the space `X →L[ℝ] ℝ` of bounded linear functionals with the operator norm.
-/

namespace OMA.S_mo_409173

open MeasureTheory

/-- The real Banach space L₁[0,1]. -/
abbrev L1unit : Type := Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- `E` contains a subspace `(1+ε)`-isomorphic to L₁[0,1] which is `(1+ε)`-complemented. -/
def AlmostComplCopy (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) : Prop :=
  ∃ (T : L1unit →L[ℝ] E) (P : E →L[ℝ] E),
    (∀ f : L1unit, ‖f‖ ≤ ‖T f‖ ∧ ‖T f‖ ≤ (1 + ε) * ‖f‖) ∧
    (∀ x : E, P (P x) = P x) ∧ Set.range P = Set.range T ∧ ‖P‖ ≤ 1 + ε

/-- `E` contains a subspace isometric to L₁[0,1] which is 1-complemented. -/
def IsomComplCopy (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (T : L1unit →ₗᵢ[ℝ] E) (P : E →L[ℝ] E),
    (∀ x : E, P (P x) = P x) ∧ Set.range P = Set.range T ∧ ‖P‖ ≤ 1

theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      (∀ ε : ℝ, 0 < ε → AlmostComplCopy (X →L[ℝ] ℝ) ε) ∧
        ¬ IsomComplCopy (X →L[ℝ] ℝ) := by
  sorry

end OMA.S_mo_409173

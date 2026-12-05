import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card

/-!
# VC dimension of axis-parallel boxes on the torus

Source: https://mathoverflow.net/questions/260431
Credit: @yhay81

A family `H` of sets shatters a point set `P` if every subset of `P` is `h ∩ P` for some
`h ∈ H`; the VC dimension of `H` is the largest size of a shattered set. The source asks for
the VC dimension of axis-parallel boxes on the `d`-dimensional torus, that is, of products of
elements of the family `D` of all subintervals of `[0, 1]` and all complements of subintervals.
Its answer notes that the one-dimensional family (the case `d = 1`) "has VC-dimension `3`".
That case is stated here, with a subinterval of `[0, 1]` read as an order-connected subset of
`[0, 1]` (an interval of any kind, possibly empty or a single point) and its complement taken
in `[0, 1]`: some 3-point subset of `[0, 1]` is shattered by `D`, and no subset of `[0, 1]`
with at least 4 points is.

Not stated here: the question for `d ≥ 2`, and the bounds of order `d log d` quoted in the
answer.
-/

namespace OMA.S_mo_260431

/-- The subintervals of `[0, 1]` and their complements in `[0, 1]`. -/
def D : Set (Set ℝ) :=
  {s | s ⊆ Set.Icc 0 1 ∧ (s.OrdConnected ∨ (Set.Icc 0 1 \ s).OrdConnected)}

/-- `H` shatters `P`: every subset of `P` is cut out by a member of `H`. -/
def Shatters (H : Set (Set ℝ)) (P : Set ℝ) : Prop :=
  ∀ Q ⊆ P, ∃ s ∈ H, s ∩ P = Q

/-- The family `D` has VC dimension `3`. -/
theorem main :
    (∃ P : Finset ℝ, P.card = 3 ∧ (P : Set ℝ) ⊆ Set.Icc 0 1 ∧ Shatters D P) ∧
    (∀ P : Finset ℝ, 4 ≤ P.card → (P : Set ℝ) ⊆ Set.Icc 0 1 → ¬ Shatters D P) := by
  sorry

end OMA.S_mo_260431

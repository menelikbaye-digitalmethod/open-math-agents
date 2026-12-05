import Mathlib

/-!
# Natural neighbor interpolation
Source: https://mathoverflow.net/questions/221599
Credit: @Aryan-Poonacha
my question is whether there exists a constant $C$ such that $$\sup_{X,Y}\left\{\dfrac{|P^*(X)-P^*(Y)|}{\|X-Y\|}\right\}\leq CL$$
holds, which means that the Lipschitz constant of the whole domain is bounded by that of the interpolation points?
No universal constant works. I read the question, the displayed comments,
and the unaccepted answer on 2026-11-29 UTC. User35593 supplied the thin
triangle counterexample on 2015-10-25. Alex supplied a different construction
on 2020-04-21. Only the Lean formalization is this submission's own. The
comments about constants depending on the sites are outside the original ask.

Use Euclidean area wherever the inserted cell has positive finite area, and the prescribed values at sites.
The constant is uniform over finite planar data sets. Distinct query pairs express the supremum bound.
-/

namespace OMA.S_mo_221599

open MeasureTheory
open scoped BigOperators

abbrev Plane := ℝ × ℝ

def sqDist (a b : Plane) : ℝ := (a.1 - b.1)^2 + (a.2 - b.2)^2

noncomputable def euclidDist (a b : Plane) : ℝ := Real.sqrt (sqDist a b)

def cell (s : Finset Plane) (x : Plane) : Set Plane :=
  {y | ∀ z ∈ s, sqDist y x ≤ sqDist y z}

def inDomain (s : Finset Plane) (x : Plane) : Prop :=
  x ∈ s ∨ (0 < volume (cell s x) ∧ volume (cell s x) < ⊤)

noncomputable def interpolant (s : Finset Plane) (p : Plane → ℝ) (x : Plane) : ℝ := by
  classical
  exact if x ∈ s then p x else
    ∑ a ∈ s, ((volume (cell s x ∩ cell s a)).toReal / (volume (cell s x)).toReal) * p a

noncomputable def dataLip (s : Finset Plane) (p : Plane → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ a ∈ s, ∃ b ∈ s, r = |p a - p b| / euclidDist a b}

theorem main :
    ¬ ∃ C : ℝ, ∀ (s : Finset Plane), s.Nonempty →
      ∀ (p : Plane → ℝ) (x y : Plane), inDomain s x → inDomain s y → x ≠ y →
        |interpolant s p x - interpolant s p y| / euclidDist x y ≤ C * dataLip s p := by
  sorry

end OMA.S_mo_221599

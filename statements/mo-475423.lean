import Mathlib

/-!
# Spectra of Coxeter diagrams and representations of Coxeter groups

Source: https://mathoverflow.net/questions/475423
Credit: @Aryan-Poonacha

‘Does this action commute with taking A_S?’ The answer is no, already in type A₂.
On complex vertex functions I use the dual geometric representation. A simple
reflection negates the value at its vertex and adds twice the cosine of π/m
times that value at an adjacent vertex with edge label m. The adjacency matrix
is unweighted. Commuting with the action is equivalent to commuting with all
simple reflections. The conditional eigenspace question and the open-ended
Laplacian question are left out. There was no posted answer. The comments were
read on 2026-11-29. No comment gives the answer or the argument. The answer and
proof are this submission's own.
-/

namespace OMA.S_mo_475423

def adjacency {V : Type*} (S : CoxeterMatrix V) : Matrix V V ℂ :=
  fun i j => if 3 ≤ S.M i j then 1 else 0

noncomputable def reflect {V : Type*} [DecidableEq V] (S : CoxeterMatrix V)
    (s : V) (f : V → ℂ) (j : V) : ℂ :=
  if j = s then -f s else if 3 ≤ S.M s j then
    f j + 2 * (Real.cos (Real.pi / (S.M s j : ℝ)) : ℂ) * f s else f j

theorem main : ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (S : CoxeterMatrix V),
    (∀ i j, 0 < S.M i j) → ∀ (s : V) (f : V → ℂ),
      (adjacency S).mulVec (reflect S s f) = reflect S s ((adjacency S).mulVec f) := by
  sorry

end OMA.S_mo_475423

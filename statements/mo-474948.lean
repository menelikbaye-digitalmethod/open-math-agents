import Mathlib

/-!
# The topological entropy of potential space filling curves on the unit interval

Source: https://mathoverflow.net/questions/474948
Credit: @Aryan-Poonacha

The question asks: Are there both examples of vanishing and non vanishing
of such potential filling curve? Vanishing refers to the topological
entropy of the interval self-map f. The preliminary remark on typicality
does not specify a measure or a topology on the space of curves.
The question had no accepted answer on 2026-11-29. The answer and proof
here are this submission’s own. The source comments were read.
-/

namespace OMA.S_mo_474948

def Potential (f : unitInterval → unitInterval) : Prop :=
  Continuous f ∧ ∃ g : unitInterval → unitInterval × unitInterval,
    Continuous g ∧ Function.Surjective g ∧ f = Prod.fst ∘ g

theorem main :
    (∃ f : unitInterval → unitInterval, Potential f ∧ Dynamics.coverEntropy f Set.univ = 0) ∧
    (∃ f : unitInterval → unitInterval, Potential f ∧ Dynamics.coverEntropy f Set.univ ≠ 0) := by
  sorry

end OMA.S_mo_474948

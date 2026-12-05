import Mathlib

/-! # Dirac operators and the geodesics
https://mathoverflow.net/questions/182053

Obstruction to the proposed derivation in ordinary Connes geometry: the spectral distance (supremum of observable differences with commutator norm at most one) cannot even give the proper lengths of all future timelike straight segments. The predicate of admissible real observables is left arbitrary, hence in particular may be the Lipschitz ball selected by a Dirac operator. -/
namespace OMA.S_mo_182053
abbrev Event := Fin 4 → ℝ
def interval (p q : Event) : ℝ := (q 0-p 0)^2 - (q 1-p 1)^2 - (q 2-p 2)^2 - (q 3-p 3)^2

theorem main : ¬ ∃ A : Set (Event → ℝ), ∀ p q : Event, p 0 < q 0 → 0 < interval p q → IsLUB ((fun f : Event → ℝ => |f q - f p|) '' A) (Real.sqrt (interval p q)) := by sorry
end OMA.S_mo_182053

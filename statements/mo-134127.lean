import Mathlib

/-!
# A unique common eigenline need not be the only proper invariant subspace

Source: https://mathoverflow.net/questions/134127
Credit: @strickvl

Taken literally, uniqueness of the common eigenline already gives uniqueness
among one-dimensional common invariant spaces. The substantive question is
whether the scalar joint commutant with the adjoints rules out higher
dimensional proper invariant subspaces. A single three-dimensional complex
Jordan block is a counterexample.
-/

namespace OMA.S_mo_134127

abbrev V := Fin 3 → ℂ
abbrev M := Matrix (Fin 3) (Fin 3) ℂ

noncomputable def J : M := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

def axis : Set V := {x | x 1 = 0 ∧ x 2 = 0}

theorem main :
    (∀ x : V, (∃ c : ℂ, J.mulVec x = c • x) ↔ x ∈ axis) ∧
    (∀ T : M, T * J = J * T → T * J.conjTranspose = J.conjTranspose * T →
      ∃ c : ℂ, T = c • (1 : M)) ∧
    ∃ W : Submodule ℂ V, axis ⊂ (W : Set V) ∧ (W : Set V) ⊂ Set.univ ∧
      ∀ x ∈ W, J.mulVec x ∈ W := by
  sorry

end OMA.S_mo_134127

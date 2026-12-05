import Mathlib
/-! # What is the idempotent completion of the (2,1)-category of spans of finite sets?
https://mathoverflow.net/questions/308567

We use the homotopy-category criterion for idempotent completeness. Isomorphism
classes of spans are matrices of fiber cardinalities; pullback composition is
matrix multiplication. Thus splitting all idempotents in this presentation of
the homotopy category suffices (even without assuming coherence).
-/
namespace OMA.S_mo_308567
theorem main : ∀ (I : Type) [Fintype I] (E : Matrix I I ℕ), E * E = E → ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (A : Matrix I J ℕ) (B : Matrix J I ℕ), A * B = E ∧ B * A = 1 := by sorry
end OMA.S_mo_308567

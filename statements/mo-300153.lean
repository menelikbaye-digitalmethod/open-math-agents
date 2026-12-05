import Mathlib

/-! # Endomorphism of involution invariant vector bundles
https://mathoverflow.net/questions/300153

Generic-point obstruction to the proposed sheaf on C. Take K to be the function
field, s the action on functions, V the generic fiber of End(E) ⊗ K_C,
and T the induced action (pullback followed by the identifications from the
linearisations). Commutation in the diagram is the condition T v = v.
A necessary condition for the asserted O_C-submodule with that description
is that these rational solutions form a K-submodule: rational sections and
equalities between them are defined after shrinking to an invariant dense open.
We show this is impossible, independently of stability and rank.
-/
namespace OMA.S_mo_300153

theorem main : ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (s : K ≃+* K) (hs : ∃ a, s a ≠ a) (T : V ≃+ V)
    (hT : Function.Involutive T) (hsemi : ∀ (a : K) (v : V), T (a • v) = s a • T v),
    ¬ ∃ P : Submodule K V, ∀ v, v ∈ P ↔ T v = v := by sorry
end OMA.S_mo_300153

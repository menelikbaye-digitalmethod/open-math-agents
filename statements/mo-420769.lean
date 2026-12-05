import Mathlib

/-! # The Jacquet module of the Steinberg representation
https://mathoverflow.net/questions/420769

The final exact-sequence argument, with the torus action encoded by modules over its complex group algebra. The first and second copies of the trivial module are identified by using the same module `U`. -/
namespace OMA.S_mo_420769

abbrev R (T : Type) [CommGroup T] := MonoidAlgebra ℂ T

theorem main : ∀ (T : Type) [CommGroup T] (U D M S : Type)
    [AddCommGroup U] [AddCommGroup D] [AddCommGroup M] [AddCommGroup S]
    [Module (R T) U] [Module (R T) D] [Module (R T) M] [Module (R T) S]
    [IsSimpleModule (R T) U] [IsSimpleModule (R T) D] [Nontrivial U] [Nontrivial D]
    (hUD : ¬ Nonempty (U ≃ₗ[R T] D))
    (i : U →ₗ[R T] M) (p : M →ₗ[R T] S) (j : D →ₗ[R T] M) (q : M →ₗ[R T] U),
    Function.Injective i → i.range = p.ker → Function.Surjective p →
    Function.Injective j → j.range = q.ker → Function.Surjective q →
    Nonempty (S ≃ₗ[R T] D) := by sorry
end OMA.S_mo_420769

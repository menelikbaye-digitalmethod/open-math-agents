import Mathlib

/-!
# Lifting flat modules over ring quotients

Fred.Fred, MathOverflow question 289825 (CC BY-SA 3.0).
https://mathoverflow.net/questions/289825
Lean statement by @Abomination81.

The question asks whether every flat module over the quotient lifts, beyond the
countably presented case discussed in the source. We put the quotient ring on
the left in the tensor product to use its canonical action by scalars.
-/

namespace OMA.S_mo_289825

open TensorProduct

universe u v

/-- Extension of scalars from some flat module over the original ring gives the
prescribed module, up to linear isomorphism over the quotient ring. -/
def HasFlatLift (R : Type u) [CommRing R] (I : Ideal R)
    (N : Type v) [AddCommGroup N] [Module (R ⧸ I) N] : Prop :=
  ∃ (F : Type (max u v)) (_ : AddCommGroup F) (_ : Module R F),
    Module.Flat R F ∧ Nonempty (((R ⧸ I) ⊗[R] F) ≃ₗ[R ⧸ I] N)

theorem main :
    ∀ (R : Type u) [CommRing R] (I : Ideal R)
      (N : Type v) [AddCommGroup N] [Module (R ⧸ I) N],
      Module.Flat (R ⧸ I) N → HasFlatLift R I N := by
  sorry

end OMA.S_mo_289825

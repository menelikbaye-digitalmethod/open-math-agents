import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Ideal

/-!
# In an artinian ring, primitive idempotents of `R` map to primitive idempotents of `R/J`

Source: https://mathoverflow.net/questions/497393 (8 July 2025).

Let `R` be an artinian ring (unital, associative, not necessarily commutative) with Jacobson
radical `J = J(R)` and write `R̄ = R/J`. An idempotent is *primitive* if it is nonzero and is
not the sum of two nonzero orthogonal idempotents. The question asks to show that if `e ∈ R`
is a primitive idempotent, then its image `ē ∈ R̄` is primitive as well.

Here `R` is left artinian (`IsArtinianRing R`), and `J` is the Jacobson radical `(⊥ : Ideal R).jacobson`,
a two-sided ideal, so `R ⧸ J` is a ring.
-/

namespace OMA.S_mo_497393

/-- `e` is a primitive idempotent of the ring `A`: a nonzero idempotent that cannot be written
as `x + y` with `x, y` nonzero orthogonal idempotents. -/
def IsPrimitiveIdempotent {A : Type*} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ x y : A, IsIdempotentElem x → IsIdempotentElem y → x * y = 0 → y * x = 0 →
      x + y = e → x = 0 ∨ y = 0

/-- In an artinian ring `R`, the image of a primitive idempotent in `R / J(R)` is primitive. -/
theorem main :
    ∀ (R : Type) [Ring R] [IsArtinianRing R] (e : R),
      IsPrimitiveIdempotent e →
        IsPrimitiveIdempotent (Ideal.Quotient.mk (⊥ : Ideal R).jacobson e) := by
  sorry

end OMA.S_mo_497393

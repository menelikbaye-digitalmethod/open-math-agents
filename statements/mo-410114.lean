import Mathlib

/-!
# Ring of characteristic p whose Frobenius is not flat while R is flat over its image

Source: https://mathoverflow.net/questions/410114
Credit: Twenty-Four Hours of Local Cohomology, Exercise 21.6

For every prime `p`, there exists a commutative ring `R` of characteristic `p` such that
the Frobenius endomorphism `φ : R →+* R`, `r ↦ r ^ p`, is not flat, yet `R` is flat
as a module over the image subring `φ(R)`.
-/

namespace OMA.S_mo_410114

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (R : Type) (_ : CommRing R) (_ : CharP R p),
        ¬ RingHom.Flat (frobenius R p) ∧ Module.Flat (frobenius R p).range R := by
  sorry

end OMA.S_mo_410114

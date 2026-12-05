import Mathlib

/-!
# Is ℤ_p ⊗_ℤ ℤ_p coherent?

Source: https://mathoverflow.net/questions/364939 (Drew Heard, CC BY-SA 4.0).
Credit: @jeremyfo

The source: is the ring `ℤ_p ⊗_ℤ ℤ_p` coherent?

`main` states the positive answer, for every prime `p`. A proof that the ring is not coherent
for some prime `p` is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `ℤ_p` is the ring of `p`-adic integers, for a prime number `p`. The source does not fix `p`;
  `main` quantifies over all primes.
* A commutative ring is coherent when every finitely generated ideal is finitely presented as
  a module over the ring.
-/

namespace OMA.S_mo_364939

open scoped TensorProduct

universe u

/-- A commutative ring is coherent: every finitely generated ideal is a finitely presented
module. -/
def IsCoherentRing (R : Type u) [CommRing R] : Prop :=
  ∀ I : Ideal R, I.FG → Module.FinitePresentation R I

theorem main : ∀ (p : ℕ) [Fact p.Prime], IsCoherentRing (ℤ_[p] ⊗[ℤ] ℤ_[p]) := by
  sorry

end OMA.S_mo_364939

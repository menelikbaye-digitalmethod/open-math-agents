import Mathlib

/-!
# An equational characterization of flat Frobenius

Source: https://mathoverflow.net/questions/370196
Credit: @marcusbuffett

For an arbitrary commutative ring of prime characteristic, the Frobenius
is flat exactly when every finite relation among the pth powers of a tuple
is a linear combination of pth powers of relations among the tuple
itself. In particular, this criterion uses only ring operations and
requires no Noetherian hypothesis.
-/

namespace OMA.S_mo_370196

open scoped BigOperators

theorem main :
    ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
      (frobenius R p).Flat ↔
      ∀ (n : ℕ) (a x : Fin n → R), (∑ i, a i ^ p * x i) = 0 →
        ∃ (k : ℕ) (b : Fin n → Fin k → R) (y : Fin k → R),
          (∀ i, x i = ∑ j, b i j ^ p * y j) ∧
          (∀ j, (∑ i, a i * b i j) = 0) := by
  sorry

end OMA.S_mo_370196

import Mathlib

namespace OMA.S_mo_504672

/-- For a prime `p`, the cardinality of a finite `P`-set is congruent modulo `p`
to the number of points fixed by every element of the `p`-group `P`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (P : Type*) [Group P] (X : Type*) [Finite X]
      [MulAction P X], IsPGroup p P →
        Nat.card X ≡ Nat.card (MulAction.fixedPoints P X) [MOD p] := by
  sorry

end OMA.S_mo_504672

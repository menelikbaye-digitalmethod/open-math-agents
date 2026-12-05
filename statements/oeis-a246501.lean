import Mathlib

/-!
# OEIS A246501: Exact multiplicities in a least-prime-factor sequence

Source: https://oeis.org/A246501
Underlying sequence: https://oeis.org/A242719

For each prime index n≥2, choose the least even m meeting the source
conditions, with the larger least factor on the lower end.
Every positive multiplicity is conjectured to occur.
-/

namespace OMA.S_oeis_a246501

def Eligible (p m : ℕ) : Prop :=
  4 ≤ m ∧ Even m ∧ (m - 1).minFac < (m - 3).minFac ∧ p ≤ (m - 1).minFac

def OccursAt (m n : ℕ) : Prop :=
  2 ≤ n ∧ IsLeast {k | Eligible (Nat.nth Nat.Prime (n - 1)) k} m

theorem main :
    ∀ multiplicity : ℕ, 0 < multiplicity →
      ∃ m : ℕ, {n | OccursAt m n}.ncard = multiplicity := by
  sorry

end OMA.S_oeis_a246501


import Mathlib

/-!
# OEIS A246502: Exact multiplicities in a least-prime-factor sequence

Source: https://oeis.org/A246502
Underlying sequence: https://oeis.org/A242720

For each prime index n≥2, choose the least even m meeting the source
conditions, with the larger least factor on the upper end.
Every positive multiplicity is conjectured to occur.
-/

namespace OMA.S_oeis_a246502

def Eligible (p m : ℕ) : Prop :=
  4 ≤ m ∧ Even m ∧ ¬ ((m - 3).Prime ∧ (m - 1).Prime) ∧
    (m - 3).minFac < (m - 1).minFac ∧ p ≤ (m - 3).minFac

def OccursAt (m n : ℕ) : Prop :=
  2 ≤ n ∧ IsLeast {k | Eligible (Nat.nth Nat.Prime (n - 1)) k} m

theorem main :
    ∀ multiplicity : ℕ, 0 < multiplicity →
      ∃ m : ℕ, {n | OccursAt m n}.ncard = multiplicity := by
  sorry

end OMA.S_oeis_a246502


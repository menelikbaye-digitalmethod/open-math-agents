import OMAStatements.S_oeis_a241492

/-!
Reduction of OEIS A241492 (Zhi-Wei Sun's conjecture: every prime p > 7 has a primitive
root below p of the form k*(k+1)) to the finite range 7 < p <= 1000 and a strengthened
open tail p > 1000 where none of 2, 6, 12, 20, 30 (k = 1, 2, 3, 4, 5) is a primitive
root modulo p.
-/
-- Credit: @gblacher2

open OMA.S_oeis_a241492

namespace OMA.R_oeis_a241492_R1

/-- The finite range p <= 1000. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 1000 → Nat.Prime p → 7 < p →
    ∃ k : ℕ, k * (k + 1) < p ∧ IsPrimitiveRootMod (k * (k + 1)) p

/-- The strengthened open tail: primes p > 1000 for which k = 1, 2, 3, 4, 5 do not give primitive roots. -/
def H2 : Prop :=
  ∀ p : ℕ, 1000 < p → Nat.Prime p →
    ¬ IsPrimitiveRootMod 2 p →
    ¬ IsPrimitiveRootMod 6 p →
    ¬ IsPrimitiveRootMod 12 p →
    ¬ IsPrimitiveRootMod 20 p →
    ¬ IsPrimitiveRootMod 30 p →
    ∃ k : ℕ, k * (k + 1) < p ∧ IsPrimitiveRootMod (k * (k + 1)) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241492.main := by
  intro h1 h2 p hp h7
  rcases Nat.lt_or_ge 1000 p with hgt | hle
  · by_cases hr1 : IsPrimitiveRootMod 2 p
    · exact ⟨1, by omega, hr1⟩
    · by_cases hr2 : IsPrimitiveRootMod 6 p
      · exact ⟨2, by omega, hr2⟩
      · by_cases hr3 : IsPrimitiveRootMod 12 p
        · exact ⟨3, by omega, hr3⟩
        · by_cases hr4 : IsPrimitiveRootMod 20 p
          · exact ⟨4, by omega, hr4⟩
          · by_cases hr5 : IsPrimitiveRootMod 30 p
            · exact ⟨5, by omega, hr5⟩
            · exact h2 p hgt hp hr1 hr2 hr3 hr4 hr5
  · exact h1 p hle hp h7

end OMA.R_oeis_a241492_R1

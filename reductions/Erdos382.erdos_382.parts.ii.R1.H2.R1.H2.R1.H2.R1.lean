import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1

/-!
# Erdős Problem 382 (ii), gaps at least 16: split off the gaps up to 17

H2 of `Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1` asks for pairs with `LargestPrimeRepeated u v` and every gap `k ≥ 16`.
A pair with gap `g` witnesses every `k ≤ g`. A search over the windows around squares `p^2` of
primes (every other integer of the window must have all its prime factors below `p`) finds the
pair `[12339873448110272, 12339873448110289]` of gap 17: it contains `111084983^2 = 12339873448110289`, and every other integer of the
interval has all its prime factors below `111084983`. So H1, the gaps `16 ≤ k ≤ 17`, is settled by
this explicit pair, while H2, `k ≥ 18`, is the open remainder.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1

open Erdos382

/-- Gaps `16 ≤ k ≤ 17` are realised (by the pair `(12339873448110272, 12339873448110289)`). -/
def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k → k ≤ 17 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

/-- Every gap `k ≥ 18` is realised. -/
def H2 : Prop :=
  ∀ k : ℕ, 18 ≤ k → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 18 with hk' | hk'
  · exact h1 k hk (by omega)
  · exact h2 k hk'

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1

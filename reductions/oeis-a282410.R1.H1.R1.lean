import OMAReductions.R_oeis_a282410_R1

/-!
# Reduction oeis-a282410.R1.H1.R1: p = 2, 3 vs primes 5 ≤ p ≤ 1000

The parent is McIntosh's congruence `C(2p-1, p-1) ≢ 1 (mod p^5)` for every
prime `p ≤ 1000`. That finite family splits into the pre-Wolstenholme primes
`p = 2` and `p = 3` (H1) and the Wolstenholme range `5 ≤ p ≤ 1000` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a282410_R1_H1_R1

/-- The primes `p = 2` and `p = 3`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p = 2 ∨ p = 3 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

/-- Primes in the Wolstenholme range `5 ≤ p ≤ 1000`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 1000 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a282410_R1.H1 := by
  intro h23 hrest p hp hle
  have hp2 : 2 ≤ p := hp.two_le
  rcases eq_or_lt_of_le hp2 with rfl | h2
  · exact h23 2 hp (Or.inl rfl)
  · have hp3 : 3 ≤ p := Nat.succ_le_of_lt h2
    rcases eq_or_lt_of_le hp3 with rfl | h3
    · exact h23 3 hp (Or.inr rfl)
    · have hp4 : 4 ≤ p := Nat.succ_le_of_lt h3
      rcases eq_or_lt_of_le hp4 with rfl | h4
      · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
      · exact hrest p hp (Nat.succ_le_of_lt h4) hle

end OMA.R_oeis_a282410_R1_H1_R1

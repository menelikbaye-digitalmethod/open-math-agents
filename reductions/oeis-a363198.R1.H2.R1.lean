import OMAReductions.R_oeis_a363198_R1

/-!
# Reduction oeis-a363198.R1.H2.R1: p = 3 vs odd primes p ≥ 5

The parent asks that every odd prime divides infinitely many of the
three-term sums of an A363198 sequence. That family splits into the
seed prime `p = 3` (H1) and the remaining odd primes `p ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a363198_R1_H2_R1

open OMA.S_oeis_a363198

/-- The prime `3` divides infinitely many of the three-term sums. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsA363198 f → ∀ N : ℕ,
    ∃ n, N ≤ n ∧ 3 ∣ f (n - 1) + f (n - 2) + f (n - 3)

/-- Every odd prime `p ≥ 5` divides infinitely many of the three-term sums. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsA363198 f → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ N : ℕ,
    ∃ n, N ≤ n ∧ p ∣ f (n - 1) + f (n - 2) + f (n - 3)

theorem main : H1 → H2 → OMA.R_oeis_a363198_R1.H2 := by
  intro h3 hrest f hf p hp hp2 N
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le hp2.symm)
  rcases eq_or_lt_of_le hp3 with rfl | hlt
  · exact h3 f hf N
  · have hp4 : 4 ≤ p := Nat.succ_le_of_lt hlt
    rcases eq_or_lt_of_le hp4 with rfl | h5
    · exact (False.elim ((by decide : ¬ Nat.Prime 4) hp))
    · exact hrest f hf p hp (Nat.succ_le_of_lt h5) N

end OMA.R_oeis_a363198_R1_H2_R1

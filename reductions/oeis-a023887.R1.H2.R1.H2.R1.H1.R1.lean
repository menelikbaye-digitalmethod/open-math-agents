import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1

/-!
# Reduction oeis-a023887.R1.H2.R1.H2.R1.H1.R1: prime split in the class `q ≡ 1 (mod 4)`

The parent excludes primality of `σ(q^(q-1))(q^(q-1))` for every prime
`q ≡ 1 (mod 4)`. That class splits into the special prime `q = 5` (H1) and the
primes `q ≥ 13` in the same residue class (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

/-- The special prime `q = 5`. -/
def H1 : Prop :=
  ¬ (sigma ((5 : ℕ) ^ (5 - 1)) ((5 : ℕ) ^ (5 - 1))).Prime

/-- Primes `q ≥ 13` with `q ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 13 ≤ q → q % 4 = 1 →
    ¬ (sigma (q ^ (q - 1)) (q ^ (q - 1))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a023887_R1_H2_R1_H2_R1.H1 := by
  intro h5 hge q hq hq1
  have hge5 : 5 ≤ q := by
    have := hq.two_le
    have : q ≠ 2 := by
      intro h
      subst h
      cases hq1
    have : q ≠ 3 := by
      intro h
      subst h
      cases hq1
    omega
  rcases eq_or_lt_of_le hge5 with rfl | hlt
  · exact h5
  · have hq9 : q ≠ 9 := by
      intro h
      subst h
      exact (by decide : ¬ Nat.Prime 9) hq
    have hge13 : 13 ≤ q := by omega
    exact hge q hq hge13 hq1

end OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1

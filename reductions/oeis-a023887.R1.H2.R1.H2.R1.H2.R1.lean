import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1

/-!
# Reduction oeis-a023887.R1.H2.R1.H2.R1.H2.R1: prime split in the class `q ≡ 3 (mod 4)`

The parent excludes primality of the corresponding geometric sum for every prime
`q ≡ 3 (mod 4)`. That class splits into the special prime `q = 3` (H1) and the
primes `q ≥ 7` in the same residue class (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1

/-- The special prime `q = 3`. -/
def H1 : Prop :=
  ¬ (∑ j ∈ Finset.range 3, (3 : ℕ) ^ (j * 3 ^ (3 - 1))).Prime

/-- Primes `q ≥ 7` with `q ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 7 ≤ q → q % 4 = 3 →
    ¬ (∑ j ∈ Finset.range q, q ^ (j * q ^ (q - 1))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a023887_R1_H2_R1_H2_R1.H2 := by
  intro h3 hge q hq hq3
  have hge3 : 3 ≤ q := by
    have := hq.two_le
    have : q ≠ 2 := by
      intro h
      subst h
      cases hq3
    omega
  rcases eq_or_lt_of_le hge3 with rfl | hlt
  · exact h3
  · have hq4 : q ≠ 4 := by
      intro h
      subst h
      exact (by decide : ¬ Nat.Prime 4) hq
    have hq5 : q ≠ 5 := by
      intro h
      subst h
      cases hq3
    have hge7 : 7 ≤ q := by omega
    exact hge q hq hge7 hq3

end OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1

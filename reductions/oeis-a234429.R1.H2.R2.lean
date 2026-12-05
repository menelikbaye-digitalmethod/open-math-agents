import OMAReductions.R_oeis_a234429_R1

/-!
# Decimal digit sums of prime squares in the class 4 modulo 9

The original question asks whether every admissible value occurs. An unbounded
set of values together with a descent by nine suffices. Unboundedness can be
approached by prescribing trailing decimal digits of a prime square.
-/

namespace OMA.R_oeis_a234429_R1_H2_R2

open OMA.S_oeis_a234429

/-- A realized value has a realized predecessor in the same residue class. -/
def H1 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m % 9 = 4 →
    (∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m + 9) →
    ∃ q : ℕ, q.Prime ∧ digitSum (q ^ 2) = m

/-- Digit sums of prime squares in this residue class are unbounded. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ p : ℕ, p.Prime ∧ b ≤ digitSum (p ^ 2) ∧ digitSum (p ^ 2) % 9 = 4

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1.H2 := by
  intro pred unbounded m hm hmod
  obtain ⟨p, hp, hle, hres⟩ := unbounded m
  have descend (j : ℕ) :
      (∃ q : ℕ, q.Prime ∧ digitSum (q ^ 2) = m + 9 * j) →
      ∃ q : ℕ, q.Prime ∧ digitSum (q ^ 2) = m := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro witness
      apply ih
      apply pred _ (by omega) (by omega)
      simpa [Nat.mul_succ, Nat.add_assoc] using witness
  exact descend ((digitSum (p ^ 2) - m) / 9) ⟨p, hp, by omega⟩

end OMA.R_oeis_a234429_R1_H2_R2

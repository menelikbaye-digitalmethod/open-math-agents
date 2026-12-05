import OMAReductions.R_oeis_a353408_R1

/-!
# Reduction oeis-a353408.R1.H1.R1: p = 11 vs primes p ≡ 11 (mod 12) with p ≥ 23

The parent asks that for every prime `p ≡ 11 (mod 12)` there are arbitrarily
large primes `q` with `(p+q)/2` also prime. That family splits into the
seed prime `p = 11` (H1) and the remaining primes `p ≥ 23` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a353408_R1_H1_R1

/-- Arbitrarily large primes `q` with `(11 + q) / 2` prime. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ q : ℕ, N < q ∧ q.Prime ∧ ((11 + q) / 2).Prime

/-- Arbitrarily large primes `q` with `(p + q) / 2` prime, for every prime
    `p ≡ 11 (mod 12)` with `p ≥ 23`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 11 → 23 ≤ p →
    ∀ N : ℕ, ∃ q : ℕ, N < q ∧ q.Prime ∧ ((p + q) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a353408_R1.H1 := by
  intro h11 hrest p hp hp12 N
  have hp11 : 11 ≤ p := by
    have : 2 ≤ p := hp.two_le
    omega
  rcases eq_or_lt_of_le hp11 with rfl | hlt
  · exact h11 N
  · have : 23 ≤ p := by
      have : p % 12 = 11 := hp12
      omega
    exact hrest p hp hp12 this N

end OMA.R_oeis_a353408_R1_H1_R1

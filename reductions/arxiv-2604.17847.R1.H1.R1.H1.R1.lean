import OMAReductions.R_arxiv_2604_17847_R1_H1_R1

-- Reduction arxiv-2604.17847.R1.H1.R1.H1.R1 of step arxiv-2604.17847.R1.H1.R1.H1
-- Credit: @PetrouilFan

/-!
# Fibonacci quotient formulation of the square-free multiplier step

The step asks for a multiplier whose product with the common Fibonacci factor
avoids the normalized square rank and the normalized ranks of all primes in the
progression `1 mod q`. The parent reduction has already proved two bridges:
`square_quotient_test` identifies avoidance of `q^2` in the Fibonacci quotient
with avoidance of the normalized square rank, and `witness_sieve_iff` identifies
avoidance of every progression prime in the quotient with avoidance of every
normalized rank.

`H1` is the open core in which both conclusions are stated in the Fibonacci
quotient formulation; `H2` packages the two proved bridges. The glue applies the
core and then transports each quotient conclusion across its bridge.
-/

namespace OMA.R_arxiv_2604_17847_R1_H1_R1_H1_R1

open OMA.S_arxiv_2604_17847

/-- Open core: both avoidance conditions are phrased as divisibility of the Fibonacci quotient. -/
def H1 : Prop :=
∀ q r : ℕ, q.Prime → 53 < q → r < pisano q → ¬ q ∣ (Nat.fib (pisano q)).totient →
    ¬ pisano q ∣ 96 → 48 < r → (Odd r → 4 * q < Nat.fib r) →
    (∀ m : Fin (q * rankOfApparition q), 0 < m.val → m.val ≡ r [MOD pisano q] →
      q ∣ (Nat.fib m.val / Nat.fib (r.gcd (pisano q))).totient) →
    ¬ q ∣ Nat.fib (r.gcd (pisano q)) →
    ∃ t : ℕ, 0 < t ∧ (r.gcd (pisano q)) * t ≡ r [MOD pisano q] ∧
      ¬ q ^ 2 ∣ Nat.fib ((r.gcd (pisano q)) * t) / Nat.fib (r.gcd (pisano q)) ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
        ¬ p ∣ Nat.fib ((r.gcd (pisano q)) * t) / Nat.fib (r.gcd (pisano q))

/-- Upstream-proved bridges: the square quotient test and the witness sieve. -/
def H2 : Prop :=
  (∀ {q g t : ℕ}, q.Prime → 0 < g → ¬ q ∣ Nat.fib g →
    (q ^ 2 ∣ Nat.fib (g * t) / Nat.fib g ↔
      rankOfApparition (q ^ 2) / (rankOfApparition (q ^ 2)).gcd g ∣ t)) ∧
  (∀ {q g P t : ℕ}, q.Prime → 0 < P → g ∣ P → ¬ q ∣ (Nat.fib P).totient →
    ((∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] → ¬ p ∣ Nat.fib (g * t) / Nat.fib g) ↔
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] → ¬ rankOfApparition p / (rankOfApparition p).gcd g ∣ t))

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H1_R1.H1 := by
  intro hcore hbridge
  change ∀ q r : ℕ, q.Prime → 53 < q → r < pisano q → ¬ q ∣ (Nat.fib (pisano q)).totient →
    ¬ pisano q ∣ 96 → 48 < r → (Odd r → 4 * q < Nat.fib r) →
    (∀ m : Fin (q * rankOfApparition q), 0 < m.val → m.val ≡ r [MOD pisano q] →
      q ∣ (Nat.fib m.val / Nat.fib (r.gcd (pisano q))).totient) →
    let g := r.gcd (pisano q)
    ¬ q ∣ Nat.fib g → ∃ t : ℕ, 0 < t ∧ g * t ≡ r [MOD pisano q] ∧
      ¬ rankOfApparition (q ^ 2) / (rankOfApparition (q ^ 2)).gcd g ∣ t ∧
        ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] → ¬ rankOfApparition p / (rankOfApparition p).gcd g ∣ t
  intro q r hq h53 hr hbad h96 h48 hodd hearly g hd
  have hg : 0 < g := Nat.gcd_pos_of_pos_right r (Nat.zero_lt_of_lt hr)
  have hP : 0 < pisano q := Nat.zero_lt_of_lt hr
  obtain ⟨t, ht, hc, hsq, hp⟩ := hcore q r hq h53 hr hbad h96 h48 hodd hearly hd
  refine ⟨t, ht, hc, ?_, ?_⟩
  · exact mt (hbridge.1 hq hg hd).mpr hsq
  · exact (hbridge.2 hq hP (Nat.gcd_dvd_right r (pisano q)) hbad).mp hp

end OMA.R_arxiv_2604_17847_R1_H1_R1_H1_R1

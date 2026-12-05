import OMAStatements.S_oeis_a239622

-- Reduction oeis-a239622.R1: every row is finite, from Granville and Ramaré's square prime divisors of C(2k, k).
-- Credit: @grigiq

/-!
For `k ≥ 2082`, Granville and Ramaré (Mathematika 43 (1996), 73–107, Theorem 1*) give a prime `p`
with `k ≤ 5 p²` and `p² ∣ C(2k, k)`. Such a `p` is at most `2k`, so it is at most `maxSqPrime k`,
and `k ≤ 5 (maxSqPrime k)²`. In row `n` the prime-counting value of `maxSqPrime k` is `n`, so
`maxSqPrime k` lies below the `(n+1)`-st prime `B` (0-indexed), and every `k` in the row is below
`2082 + 5 B²`.

H1 and H2 are the two ranges of Theorem 1*, stated exactly as the hypotheses H1 and H2 of
`reductions/oeis-a304916.R1.lean` (by @kumagi). H1 is proved on main in
`proofs/oeis-a304916.R1.H1.lean` (by @carterleffen, PR #54923); a proof of H2 is in PR #135728.
-/

namespace OMA.R_oeis_a239622_R1

open OMA.S_oeis_a239622

/-- Granville–Ramaré, large range: a prime above `√n` whose square divides `C(2n, n)`. -/
def H1 : Prop := ∀ n : ℕ, 2 ^ 1617 ≤ n →
  ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p ^ 2 ∣ n.centralBinom

/-- Granville–Ramaré, bounded range: a prime `p ≥ √(n/5)` whose square divides `C(2n, n)`. -/
def H2 : Prop := ∀ n : ℕ, 2082 ≤ n → n < 2 ^ 1617 →
  ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom

/-- A prime dividing `C(2k, k)` is at most `2k`. -/
theorem prime_le_of_dvd {k p : ℕ} (hp : p.Prime) (hd : p ∣ k.centralBinom) : p ≤ 2 * k := by
  by_contra h
  push Not at h
  have h0 := Nat.factorization_choose_eq_zero_of_lt (k := k) h
  have h1 := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero k)).mp hd
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  omega

/-- A prime whose square divides `C(2k, k)` is at most the largest such prime. -/
theorem le_maxSqPrime {k p : ℕ} (hp : p.Prime) (hd : p ^ 2 ∣ k.centralBinom) :
    p ≤ maxSqPrime k := by
  have hle : p ≤ 2 * k := prime_le_of_dvd hp ((dvd_pow_self p two_ne_zero).trans hd)
  unfold maxSqPrime
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hd⟩)

/-- A natural number with exactly `n` primes up to it lies below the `(n+1)`-st prime (0-indexed). -/
theorem lt_nth_of_primeCounting {m n : ℕ} (h : Nat.primeCounting m = n) :
    m + 1 < Nat.nth Nat.Prime (n + 1) := by
  by_contra hge
  push Not at hge
  have := Nat.monotone_primeCounting' hge
  rw [Nat.primeCounting'_nth_eq] at this
  change Nat.primeCounting' (m + 1) = n at h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239622.main := by
  intro hlarge hmiddle n
  have gr : ∀ k : ℕ, 2082 ≤ k → k ≤ 5 * maxSqPrime k ^ 2 := by
    intro k hk
    obtain ⟨p, hp, hle, hd⟩ : ∃ p : ℕ, p.Prime ∧ k ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ k.centralBinom := by
      by_cases hs : k < 2 ^ 1617
      · exact hmiddle k hk hs
      · obtain ⟨p, hp, hlt, hd⟩ := hlarge k (by omega)
        exact ⟨p, hp, by omega, hd⟩
    have hm := le_maxSqPrime hp hd
    calc k ≤ 5 * p ^ 2 := hle
      _ ≤ 5 * maxSqPrime k ^ 2 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hm 2)
  set B := Nat.nth Nat.Prime (n + 1)
  apply (Set.finite_lt_nat (2082 + 5 * B ^ 2)).subset
  intro k hk
  obtain ⟨_, hpc⟩ := hk
  have hmB := lt_nth_of_primeCounting hpc
  show k < 2082 + 5 * B ^ 2
  by_cases hk2 : k < 2082
  · omega
  · have h1 := gr k (by omega)
    have h2 : maxSqPrime k ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

end OMA.R_oeis_a239622_R1

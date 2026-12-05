import OMAReductions.R_Erdos396_erdos_396_R3

-- Reduction Erdos396.erdos_396.R3.H2.R4 of step Erdos396.erdos_396.R3.H2
-- Credit: @Hankyone

/-!
# Erdős 396, carry form: remove the small primes and decouple the consecutive factors

The step asks, for every `k`, for some `n > k` such that at every prime `p` the total `p`-adic
valuation of `n, n - 1, …, n - k` is at most the number of carries when `n` is added to itself in
base `p` (the number of `j ≥ 1` with `p ^ j ≤ 2 * (n % p ^ j)`).

Take `n = ((k + 1)!) ^ 2 * (t + 1) - 1`.

* `H1` (a lemma): on this progression every prime `p ≤ k + 1` is paid for, whatever `t` is.
  Indeed `n - i ≡ -(i + 1)` modulo a power of `p` exceeding `i + 1`, so the valuations add up to
  that of `(k + 1)!`, while the low base-`p` digits of `n` are all `p - 1` and each gives a carry.
* `H2` (a lemma): a prime `p > k + 1` divides at most one factor `n - i`, and writing
  `n - i = p ^ v * m` with `v` the exact exponent, every carry of `m + m` in base `p` reappears,
  `v` places higher, as a carry of `n + n`. So the carries of `n` dominate those of the cofactor.
* `H3` (the remaining core): some `t` makes each of the `k + 1` consecutive integers
  `n, n - 1, …, n - k` satisfy, at each of its primes `p > k + 1`, a condition that mentions that
  integer alone: the exponent of `p` in it is at most the number of base-`p` carries of its own
  cofactor.

The gain over the step itself: no prime `p ≤ k + 1` is left, and the surviving condition is a
property of single integers (no interaction between the `k + 1` factors, and none with `n`). The
problem becomes the existence of `k + 1` consecutive integers with that property just below a
multiple of `((k + 1)!) ^ 2`. This is a sufficient condition: for `k + 1 < p ≤ 2k` the last digit
of `n` could supply one more carry, which `H3` does not use, and a witness off the progression is
not seen.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4

open Finset

/-- On the progression `n = ((k + 1)!) ^ 2 * (t + 1) - 1` the primes `p ≤ k + 1` satisfy the carry
inequality for every `t`. -/
def H1 : Prop :=
  ∀ k t p : ℕ, p.Prime → p ≤ k + 1 →
    let n := (k + 1).factorial ^ 2 * (t + 1) - 1
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- A prime `p > k + 1` dividing `n - i` divides no other factor, and the carries of the cofactor
of `n - i` are carries of `n`. -/
def H2 : Prop :=
  ∀ k n p i : ℕ, p.Prime → k + 1 < p → i ≤ k → k < n → p ∣ n - i →
    let v := padicValNat p (n - i)
    let m := (n - i) / p ^ v
    ∑ i' ∈ range (k + 1), padicValNat p (n - i') = v ∧
    ((Ico 1 (2 * m + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- The core: `k + 1` consecutive integers below a multiple of `((k + 1)!) ^ 2`, each of which
pays for its own primes `p > k + 1` with the base-`p` carries of its own cofactor. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ t : ℕ,
    let n := (k + 1).factorial ^ 2 * (t + 1) - 1
    k < n ∧ ∀ i ≤ k, ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n - i →
      let v := padicValNat p (n - i)
      let m := (n - i) / p ^ v
      v ≤ ((Ico 1 (2 * m + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3.H2 := by
  intro h1 h2 h3 k
  obtain ⟨t, hkn, ht⟩ := h3 k
  refine ⟨(k + 1).factorial ^ 2 * (t + 1) - 1, hkn, fun p hp => ?_⟩
  rcases Nat.lt_or_ge (k + 1) p with hlt | hle
  · by_cases hex : ∃ i, i ≤ k ∧ p ∣ (k + 1).factorial ^ 2 * (t + 1) - 1 - i
    · obtain ⟨i, hi, hdvd⟩ := hex
      obtain ⟨hsum, hcar⟩ := h2 k _ p i hp hlt hi hkn hdvd
      rw [hsum]
      exact le_trans (ht i hi p hp hlt hdvd) hcar
    · have hz : ∀ i ∈ range (k + 1),
          padicValNat p ((k + 1).factorial ^ 2 * (t + 1) - 1 - i) = 0 := by
        intro i hi
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        exact hex ⟨i, by rw [mem_range] at hi; omega, hd⟩
      rw [Finset.sum_eq_zero hz]
      exact Nat.zero_le _
  · exact h1 k t p hp hle

end OMA.R_Erdos396_erdos_396_R3_H2_R4


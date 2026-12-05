import OMAStatements.S_oeis_a377320
import Mathlib

/-!
# A377320: the conditional statement

Assume every even `m ≥ 8` is a sum of two different primes. For `n ≥ 4` write `2 n = p + q` with
primes `p < q`; then `k = n - p` satisfies `0 < k < n`, `n - k = p` and `n + k = q`, so `k` is a
prime gap of `n`. A prime gap is an equal-factor gap, because a prime has exactly one prime
factor. So both sets are nonempty, the least equal-factor gap is at most the least prime gap,
and it is at least 1 because it is a member of its set.
-/

open OMA.S_oeis_a377320

theorem OMA.sub377320 (n : ℕ) : primeGaps n ⊆ equalFactorGaps n := by
  rintro k ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, ?_⟩
  rw [Nat.primeFactorsList_prime h3, Nat.primeFactorsList_prime h4]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a377320.main := by
  intro hG n hn
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := hG (2 * n) (by omega) ⟨n, by ring⟩
  have hk : n - p ∈ primeGaps n := by
    refine ⟨by omega, by have := hp.pos; omega, ?_, ?_⟩
    · rw [show n - (n - p) = p by omega]
      exact hp
    · rw [show n + (n - p) = q by omega]
      exact hq
  have hne1 : (primeGaps n).Nonempty := ⟨_, hk⟩
  have hne2 : (equalFactorGaps n).Nonempty := ⟨_, OMA.sub377320 n hk⟩
  refine ⟨hne1, hne2, ?_, ?_⟩
  · exact (Nat.sInf_mem hne2).1
  · exact Nat.sInf_le (OMA.sub377320 n (Nat.sInf_mem hne1))

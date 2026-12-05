import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R2 of Erdos396.erdos_396.R1.H2.R3.H2
-- Credit: @Salofe

/-!
# Erdős 396 for `k ≥ 5`, refined Kummer form: primes above `2k` factor by factor

The step asks that for every `k ≥ 5` some `n > k` satisfies two comparisons with the number of
carries when `n` is added to itself in base `p` (the number of `j ≥ 1` with
`p ^ j ≤ 2 * (n % p ^ j)`): at a prime `p ≤ k` the total `p`-adic valuation of
`n, n - 1, …, n - k` is at most that number, and at a prime `p > k` the valuation of each
`n - i` divisible by `p` is at most that number.

For a prime `p > 2k` the comparison can be moved from `n` to the cofactor. If `p` divides
`n - i` with `i ≤ k`, write `n - i = p ^ v * m` with `v ≥ 1` the `p`-adic valuation. Then
`n = p ^ v * m + i` with `2 i < p`: the last base-`p` digit of `n` is `i`, the next `v - 1`
digits are `0`, none of these positions carries, and the digits above are those of `m` with no
incoming carry. So `n` and `m` have the same number of carries.

* `H1` (a lemma on base-`p` digits): if `2 i < p` and `v ≥ 1`, then `p ^ v * m + i` and `m`
  have the same number of carries when doubled in base `p`.
* `H2` (the open core, an equivalent form): the step with the condition at the primes
  `p > 2k` stated on the cofactor: for every `k ≥ 5` some `n > k` satisfies the comparison at
  the primes `p ≤ k`, the comparison at the primes `k < p ≤ 2k`, and for every prime `p > 2k`
  and every `i ≤ k` with `p ∣ n - i` the `p`-adic valuation `v` of `n - i` is at most the
  number of carries of `(n - i) / p ^ v`. With `H1` it is equivalent to the step; whether it
  holds for all `k` is open (Erdős 396).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2

/-- Shifting by a power of `p` and adding a small last digit does not change the carries. -/
def H1 : Prop :=
  ∀ p i v m : ℕ, p.Prime → 2 * i < p → 0 < v →
    ((Finset.Ico 1 (2 * (p ^ v * m + i) + 1)).filter
        fun j => p ^ j ≤ 2 * ((p ^ v * m + i) % p ^ j)).card =
      ((Finset.Ico 1 (2 * m + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card

/-- The core with the condition at the primes `p > 2k` stated on the cofactor. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hs, hm, hl⟩ := h2 k hk
  refine ⟨n, hkn, hs, fun p hp hkp i hik hdvd => ?_⟩
  rcases le_or_gt p (2 * k) with hpk | hpk
  · exact hm p hp hkp hpk i hik hdvd
  · haveI := Fact.mk hp
    have hpv : p ^ padicValNat p (n - i) ∣ n - i := pow_padicValNat_dvd
    have hv : 0 < padicValNat p (n - i) :=
      one_le_padicValNat_of_dvd (by omega) hdvd
    have hmul : p ^ padicValNat p (n - i) * ((n - i) / p ^ padicValNat p (n - i)) =
        n - i := Nat.mul_div_cancel' hpv
    have hn : p ^ padicValNat p (n - i) * ((n - i) / p ^ padicValNat p (n - i)) + i =
        n := by omega
    have hc := h1 p i (padicValNat p (n - i)) ((n - i) / p ^ padicValNat p (n - i)) hp
      (by omega) hv
    rw [hn] at hc
    rw [hc]
    exact hl p hp hpk i hik hdvd

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2

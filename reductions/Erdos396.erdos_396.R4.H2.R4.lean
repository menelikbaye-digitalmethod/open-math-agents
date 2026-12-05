import OMAReductions.R_Erdos396_erdos_396_R4

/-!
# Primorial-Power Progression and Square-Root Smooth Consecutive Block Reduction

Reduces `Erdos396.erdos_396.R4.H2` via the square-root smoothness barrier for central
binomial divisibility, completely independent of small-index case splits (`R1`) and
full-range base-`p` carry restatements (`R2`):

1. **Primorial-power congruence collapse (`small_prime_dvd_primorial_mul`)**: Setting
   `M_k = ∏ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, p ^ (k + 1)`, every candidate
   `n = m * M_k - 1` (`m ≥ 1`) automatically satisfies `p ^ (k + 1) ∣ n + 1` for every
   prime `p ≤ k + 1`.
2. **Exact large-prime obstruction (`large_prime_no_carry_of_dvd_shift`)**: For every
   prime `p` with `2 * k < p` and `2 * n < p ^ 2`, any shift `i ≤ k` with `p ∣ n - i`
   forces `n % p = i`, so `2 * (n % p) = 2 * i < p` and `(Nat.centralBinom n).factorization p = 0`,
   making `p ∣ n - i` impossible in any solution of `R4.H2`. Thus every solution with
   `2 * n ≥ (2 * k)^2` must have a `√(2n)`-smooth consecutive block `n, n - 1, ..., n - k`.
3. **Single-shift divisibility uniqueness (`unique_divisible_shift`)**: For every prime
   `p > k + 1`, at most one shift `i ≤ k` satisfies `p ∣ n - i`.

This splits `Erdos396.erdos_396.R4.H2` cleanly into:
- `H1`: Exact `p^2 > 2n` central-binomial valuation criterion (`2 * n < p^2 →
  (Nat.centralBinom n).factorization p = if p ≤ 2 * (n % p) then 1 else 0`) together
  with the primorial divisibility and single-shift vanishing bridge.
- `H2`: Existence of a multiplier `m ≥ 1` (`n = m * M_k - 1 > k`) such that every
  shift `n - i` (`i ≤ k`) has no prime factor `p > k + 1` with `2 * n < p ^ 2`
  (`√(2n)`-smoothness outside `p ≤ k + 1`), and every medium prime `k + 1 < p` with
  `p ^ 2 ≤ 2 * n` satisfies `(n - i).factorization p ≤ (Nat.centralBinom n).factorization p`.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4

open Finset
open scoped BigOperators

/-- Exact `p^2 > 2n` central-binomial valuation formula and smooth-block prime-range bridge:
for every prime `p` and `n ≥ 1` with `2 * n < p ^ 2`, `(Nat.centralBinom n).factorization p`
equals `1` if `p ≤ 2 * (n % p)` and `0` otherwise; consequently, any `√(2n)`-smooth shift
`n - i` (`p ∤ n - i` for all primes `p > k + 1` with `2 * n < p ^ 2`) satisfies
`(n - i).factorization p ≤ (Nat.centralBinom n).factorization p` for all `p > k + 1`
with `2 * n < p ^ 2`. -/
def H1 : Prop :=
  (∀ p n : ℕ, p.Prime → 1 ≤ n → 2 * n < p ^ 2 →
    (Nat.centralBinom n).factorization p = if p ≤ 2 * (n % p) then 1 else 0) ∧
  (∀ k n p i : ℕ, p.Prime → k < n → k + 1 < p → 2 * n < p ^ 2 → i ≤ k →
    ¬ (p ∣ n - i) → (n - i).factorization p ≤ (Nat.centralBinom n).factorization p)

/-- Square-root smooth consecutive block and medium-prime valuation core: for every `k : ℕ`,
with primorial power `M_k = ∏ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, p ^ (k + 1)`,
there exists `m ≥ 1` with `n = m * M_k - 1 > k` such that:
(a) no prime `p > k + 1` with `2 * n < p ^ 2` divides `n - i` for any `i ≤ k`
    (`√(2n)`-smoothness of the block `{n - k, ..., n}` above `k + 1`), and
(b) every medium prime `k + 1 < p` with `p ^ 2 ≤ 2 * n` and every `i ≤ k` with `p ∣ n - i`
    satisfies `(n - i).factorization p ≤ (Nat.centralBinom n).factorization p`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let M : ℕ := ∏ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, p ^ (k + 1)
    ∃ m : ℕ, 1 ≤ m ∧ k < m * M - 1 ∧
      (∀ p : ℕ, p.Prime → k + 1 < p → 2 * (m * M - 1) < p ^ 2 →
        ∀ i : ℕ, i ≤ k → ¬ (p ∣ (m * M - 1) - i)) ∧
      (∀ p : ℕ, p.Prime → k + 1 < p → p ^ 2 ≤ 2 * (m * M - 1) →
        ∀ i : ℕ, i ≤ k → p ∣ (m * M - 1) - i →
          ((m * M - 1) - i).factorization p ≤ (Nat.centralBinom (m * M - 1)).factorization p)

/-- The primorial power `M_k = ∏_{p ≤ k + 1} p^(k + 1)` is positive. -/
lemma primorial_pow_pos (k : ℕ) :
    0 < ∏ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, p ^ (k + 1) := by
  refine Finset.prod_pos fun p hp => ?_
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2
  exact pow_pos hpP.pos _

/-- Every prime `p ≤ k + 1` has `p ^ (k + 1)` dividing `m * M_k`. -/
lemma small_prime_dvd_primorial_mul (k m p : ℕ) (hp : p.Prime) (hpk : p ≤ k + 1) :
    p ^ (k + 1) ∣ m * ∏ q ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, q ^ (k + 1) := by
  have hmem : p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpk⟩, hp⟩
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) m

/-- Single-shift divisibility uniqueness: for any prime `p > k + 1`, at most one `i ≤ k`
satisfies `p ∣ n - i`. -/
theorem unique_divisible_shift {n k p i1 i2 : ℕ} (hpk : k + 1 < p) (hkn : k < n)
    (hi1 : i1 ≤ k) (hi2 : i2 ≤ k) (hd1 : p ∣ n - i1) (hd2 : p ∣ n - i2) : i1 = i2 := by
  rcases le_total i1 i2 with hle | hle
  · have hsub : (n - i1) - (n - i2) = i2 - i1 := by omega
    have hd : p ∣ i2 - i1 := hsub ▸ Nat.dvd_sub hd1 hd2
    by_cases h0 : i2 - i1 = 0
    · omega
    · have : p ≤ i2 - i1 := Nat.le_of_dvd (by omega) hd
      omega
  · have hsub : (n - i2) - (n - i1) = i1 - i2 := by omega
    have hd : p ∣ i1 - i2 := hsub ▸ Nat.dvd_sub hd2 hd1
    by_cases h0 : i1 - i2 = 0
    · omega
    · have : p ≤ i1 - i2 := Nat.le_of_dvd (by omega) hd
      omega

/-- Exact large-prime obstruction: assuming `H1`, any prime `p` with `2 * k < p` and
`2 * n < p ^ 2` that divides `n - i` (`i ≤ k < n`) forces
`(Nat.centralBinom n).factorization p = 0 < (n - i).factorization p`. -/
theorem large_prime_obstruction (h1 : H1) {k n p i : ℕ} (hp : p.Prime) (hkn : k < n)
    (hi : i ≤ k) (hp2k : 2 * k < p) (hp2n : 2 * n < p ^ 2) (hdvd : p ∣ n - i) :
    (Nat.centralBinom n).factorization p < (n - i).factorization p := by
  have hmod : n % p = i := by
    obtain ⟨q, hq⟩ := hdvd
    have hneq : n = p * q + i := by omega
    rw [hneq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hcb0 : (Nat.centralBinom n).factorization p = 0 := by
    rw [h1.1 p n hp (by omega) hp2n, hmod, if_neg (by omega)]
  have hpos : 0 < (n - i).factorization p := by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp]
    exact one_le_padicValNat_of_dvd (by omega) hdvd
  omega

/-- Main reduction: the `p^2 > 2n` valuation criterion (`H1`) and the `√(2n)`-smooth
primorial-progression core (`H2`) imply `OMA.R_Erdos396_erdos_396_R4.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4.H2 := by
  intro h1 h2 k
  let M : ℕ := ∏ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, p ^ (k + 1)
  have hMpos : 0 < M := primorial_pow_pos k
  obtain ⟨m, hm1, hklt, hsmooth, hmed⟩ := h2 k
  have hmM_pos : 1 ≤ m * M := Nat.mul_pos (by omega) hMpos
  let n : ℕ := m * M - 1
  have hn_succ : n + 1 = m * M := by dsimp only [n]; omega
  refine ⟨n, hklt, ?_, ?_⟩
  · intro p hp hpk
    rw [hn_succ]
    exact small_prime_dvd_primorial_mul k m p hp hpk
  · intro p hp hpk i hik
    by_cases hbig : 2 * n < p ^ 2
    · exact h1.2 k n p i hp hklt hpk hbig hik (hsmooth p hp hpk hbig i hik)
    · by_cases hdvd : p ∣ n - i
      · exact hmed p hp hpk (le_of_not_gt hbig) i hik hdvd
      · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
        exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R4_H2_R4

import OMAReductions.R_Erdos396_erdos_396_R11
import Mathlib.Tactic

/-!
# Erdős 396 (`R11.H2.R1`): `√(2n)`-Smoothness Equivalence, `(k+1, 2k]` Prime Elimination, and Base-`p` High-Digit Carry Reduction

We reduce `OMA.R_Erdos396_erdos_396_R11.H2` by proving the following unconditional arithmetic
results inside this reduction:

1. **Explicit base case `k = 0` (`k_zero_witness`)**: `n = 2` directly satisfies all four
   conditions of `R11.H2` at `k = 0`, restricting the remaining problem to `1 ≤ k` (where every
   prime `p > k + 1` is odd and `k + 1 ≤ 2 * k`).
2. **Exact remainder / carry characterization (`odd_two_mul_div_iff_le_two_mul_mod`)**: For all
   `n, m : ℕ` with `0 < m`, `Odd ((2 * n) / m) ↔ m ≤ 2 * (n % m)`. Consequently, whenever
   `m ∣ n - i` with `2 * i < m` (`i ≤ n`), `¬ Odd ((2 * n) / m)` (`not_odd_two_mul_div_of_dvd_sub`).
3. **Exact `√(2n)`-smoothness equivalence (`smooth_iff_large_prime_odd`)**: Whenever `k + 1 < n`
   and `((k + 1)!) ^ ((k + 1) ^ 2) ∣ n + 1`, we prove `2 * k ^ 2 < n` and `2 * k ≤ Nat.sqrt (2 * n)`.
   Hence the large-prime odd-quotient clause `Nat.sqrt (2 * n) < p → p ∣ n - i → Odd ((2 * n) / p)`
   is **logically equivalent** to `√(2n)`-smoothness of all `k + 1` consecutive factors `n - i`.
4. **Lower-scale carry exclusion (`odd_scales_shift_above_val`, `double_val_le_log_of_odd_count`)**:
   For every prime `p > 2 * k` dividing `n - i` (`i ≤ k`) with `e = (n - i).factorization p`,
   no scale `1 ≤ j ≤ e` produces an odd quotient `(2 * n) / p ^ j`, forcing all odd-quotient
   scales strictly above `e` and imposing the obstruction `2 * e ≤ Nat.log p (2 * n)`.
5. **Complete elimination of `(k + 1, 2 * k]` primes (`no_prime_le_two_mul_dvd_sub`)**: Lifting
   the congruence modulus from `((k + 1)!) ^ ((k + 1) ^ 2) ∣ n + 1` to
   `((2 * k)!) ^ ((k + 1) ^ 2) ∣ n + 1` forces every prime `k + 1 < p ≤ 2 * k` to divide `n + 1`,
   making `p ∣ n - i` impossible for all `i ≤ k`.

This splits `OMA.R_Erdos396_erdos_396_R11.H2` into:
- `H1`: Kummer base-`p` high-digit carry lower bound for odd primes `p ≥ 3` and `n ≥ 1`;
- `H2`: pure `√(2n)`-smoothness and base-`p` high-digit count core for `k ≥ 1` and primes
  `2 * k < p ≤ √(2n)` (free of `Finset.Ico`, `Nat.log`, and `Odd ((2 * n) / p ^ j)`).
-/

namespace OMA.R_Erdos396_erdos_396_R11_H2_R1

/-- Kummer base-`p` high-digit carry lower bound: for every odd prime `p` (`3 ≤ p`) and `n ≥ 1`,
the number of base-`p` digits of `n` strictly exceeding `p / 2` is at most the number of scales
`j ∈ [1, Nat.log p (2 * n) + 1)` with `Odd ((2 * n) / p ^ j)`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 3 ≤ p → 1 ≤ n →
    ((Nat.digits p n).filter (fun d => p / 2 < d)).length ≤
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => Odd ((2 * n) / p ^ j))).card

/-- Pure `√(2n)`-smoothness and base-`p` high-digit core: for every `k ≥ 1`, there exists
`n > k + 1` with `((2 * k)!) ^ ((k + 1) ^ 2) ∣ n + 1` such that every `n - i` (`i ≤ k`) is
`√(2n)`-smooth and every prime `2 * k < p ≤ √(2n)` dividing `n - i` has at least
`(n - i).factorization p` base-`p` digits of `n` strictly exceeding `p / 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, k + 1 < n ∧
    ((2 * k).factorial) ^ ((k + 1) ^ 2) ∣ n + 1 ∧
    (∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ≤ Nat.sqrt (2 * n)) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → p ≤ Nat.sqrt (2 * n) →
      ∀ i ≤ k, p ∣ n - i →
        (n - i).factorization p ≤ ((Nat.digits p n).filter (fun d => p / 2 < d)).length)

/-- Explicit solution `n = 2` for the `k = 0` instance of `OMA.R_Erdos396_erdos_396_R11.H2`. -/
lemma k_zero_witness :
    ∃ n : ℕ, 0 + 1 < n ∧
      ((0 + 1).factorial) ^ ((0 + 1) ^ 2) ∣ n + 1 ∧
      (∀ p : ℕ, p.Prime → 0 + 1 < p → p ≤ Nat.sqrt (2 * n) →
        ∀ i ≤ 0, p ∣ n - i →
          (n - i).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
              (fun j => Odd ((2 * n) / p ^ j))).card) ∧
      (∀ p : ℕ, p.Prime → 0 + 1 < p → Nat.sqrt (2 * n) < p →
        ∀ i ≤ 0, p ∣ n - i → Odd ((2 * n) / p)) := by
  refine ⟨2, by norm_num, by norm_num, ?_, ?_⟩
  · intro p hp hp1 hpsq i hi hdvd
    have hi0 : i = 0 := by omega
    subst hi0
    have hsq2 : Nat.sqrt (2 * 2) = 2 := by norm_num
    rw [hsq2] at hpsq
    have hp2 : p = 2 := by omega
    subst hp2
    have hval : (2 - 0).factorization 2 = 1 := by
      simpa using Nat.Prime.factorization_self Nat.prime_two
    rw [hval]
    have hlog2 : 2 ≤ Nat.log 2 (2 * 2) := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    exact ⟨0, by norm_num⟩
  · intro p _ _ hpsq i hi hdvd
    have hi0 : i = 0 := by omega
    subst hi0
    have hsq2 : Nat.sqrt (2 * 2) = 2 := by norm_num
    rw [hsq2] at hpsq
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega

/-- Exact remainder characterization of odd quotients: for `0 < m`, `Odd ((2 * n) / m)` holds
if and only if `m ≤ 2 * (n % m)`. -/
lemma odd_two_mul_div_iff_le_two_mul_mod {n m : ℕ} (hm : 0 < m) :
    Odd ((2 * n) / m) ↔ m ≤ 2 * (n % m) := by
  set q := n / m
  set r := n % m
  have hdiv : m * q + r = n := Nat.div_add_mod n m
  have hr : r < m := Nat.mod_lt n hm
  constructor
  · intro hodd
    by_contra hlt
    have h2n : 2 * n = 2 * r + m * (2 * q) := by linarith
    have hqeq : (2 * n) / m = 2 * q := by
      rw [h2n, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hqeq] at hodd
    obtain ⟨t, ht⟩ := hodd
    omega
  · intro hge
    have hmul : m * (2 * q + 1) = 2 * (m * q) + m := by ring
    have h2n : 2 * n = (2 * r - m) + m * (2 * q + 1) := by omega
    have hqeq : (2 * n) / m = 2 * q + 1 := by
      rw [h2n, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hqeq]
    exact ⟨q, rfl⟩

/-- Carry-free divisibility obstruction: if `m ∣ n - i` with `i ≤ n` and `2 * i < m`, then
`(2 * n) / m` is even. -/
lemma not_odd_two_mul_div_of_dvd_sub {n i m : ℕ} (hin : i ≤ n) (h2i : 2 * i < m)
    (hdvd : m ∣ n - i) : ¬ Odd ((2 * n) / m) := by
  have hm : 0 < m := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hn : n = i + m * q := by omega
  have hmod : n % m = i := by
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [odd_two_mul_div_iff_le_two_mul_mod hm, hmod]
  omega

/-- Automatic quadratic growth from the progression `((k + 1)!) ^ ((k + 1) ^ 2) ∣ n + 1`:
for every `k` and `n > k + 1` in this progression, `2 * k ^ 2 < n` and `2 * k ≤ √(2n)`. -/
lemma two_mul_sq_lt_of_factorial_pow_dvd {k n : ℕ} (hkn : k + 1 < n)
    (hdiv : ((k + 1).factorial) ^ ((k + 1) ^ 2) ∣ n + 1) :
    2 * k ^ 2 < n ∧ 2 * k ≤ Nat.sqrt (2 * n) := by
  have hlt : 2 * k ^ 2 < n := by
    by_cases hk0 : k = 0
    · subst hk0; omega
    · by_cases hk1 : k = 1
      · subst hk1
        have h16 : 16 ∣ n + 1 := by simpa using hdiv
        have hle : 16 ≤ n + 1 := Nat.le_of_dvd (by omega) h16
        omega
      · have hk2 : 2 ≤ k := by omega
        have hd1 : k + 1 ∣ (k + 1).factorial := Nat.dvd_factorial (by omega) le_rfl
        have hd2 : (k + 1) ^ ((k + 1) ^ 2) ∣ n + 1 := (pow_dvd_pow_of_dvd hd1 _).trans hdiv
        have hpow_le : (k + 1) ^ 3 ≤ (k + 1) ^ ((k + 1) ^ 2) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
        have hle : (k + 1) ^ ((k + 1) ^ 2) ≤ n + 1 := Nat.le_of_dvd (by omega) hd2
        have hcube : 2 * k ^ 2 + 1 < (k + 1) ^ 3 := by nlinarith
        omega
  exact ⟨hlt, Nat.le_sqrt.mpr (by nlinarith)⟩

/-- Exact equivalence between `√(2n)`-smoothness of `n, n - 1, ..., n - k` and the large-prime
odd-quotient condition of `OMA.R_Erdos396_erdos_396_R11.H2`. -/
lemma smooth_iff_large_prime_odd {k n : ℕ} (hkn : k + 1 < n)
    (hdiv : ((k + 1).factorial) ^ ((k + 1) ^ 2) ∣ n + 1) :
    (∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ≤ Nat.sqrt (2 * n)) ↔
    (∀ p : ℕ, p.Prime → k + 1 < p → Nat.sqrt (2 * n) < p →
      ∀ i ≤ k, p ∣ n - i → Odd ((2 * n) / p)) := by
  have h2k_sq : 2 * k ≤ Nat.sqrt (2 * n) := (two_mul_sq_lt_of_factorial_pow_dvd hkn hdiv).2
  constructor
  · intro hsmooth p hp _ hbig i hik hpni
    have hle := hsmooth i hik p hp hpni
    omega
  · intro hlarge i hik p hp hpni
    by_contra hgt
    have hbig : Nat.sqrt (2 * n) < p := not_le.mp hgt
    have hk1p : k + 1 < p := by
      by_cases hk0 : k = 0
      · subst hk0
        have hsq : 2 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by omega)
        omega
      · omega
    have hodd := hlarge p hp hk1p hbig i hik hpni
    have hne := not_odd_two_mul_div_of_dvd_sub (by omega : i ≤ n) (by omega : 2 * i < p) hpni
    exact hne hodd

/-- Lower-scale carry exclusion: for any prime `p > 2 * k` dividing `n - i` (`i ≤ k < n`),
no scale `1 ≤ j ≤ (n - i).factorization p` produces an odd quotient `(2 * n) / p ^ j`, so the
odd-quotient window shifts strictly above `(n - i).factorization p`. -/
lemma odd_scales_shift_above_val {k n i p : ℕ} (hp : p.Prime) (hik : i ≤ k) (hkn : k < n)
    (h2kp : 2 * k < p) :
    (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => Odd ((2 * n) / p ^ j)) =
    (Finset.Ico ((n - i).factorization p + 1) (Nat.log p (2 * n) + 1)).filter
      (fun j => Odd ((2 * n) / p ^ j)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hj1, hj2⟩, hodd⟩
    refine ⟨⟨?_, hj2⟩, hodd⟩
    by_contra hle
    have hje : j ≤ (n - i).factorization p := by omega
    have hne : n - i ≠ 0 := by omega
    have hpdvd : p ^ j ∣ n - i := (hp.pow_dvd_iff_le_factorization hne).mpr hje
    have hple : p ≤ p ^ j := by
      calc
        p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    exact not_odd_two_mul_div_of_dvd_sub (by omega : i ≤ n) (by omega : 2 * i < p ^ j) hpdvd hodd
  · rintro ⟨⟨hj1, hj2⟩, hodd⟩
    exact ⟨⟨by omega, hj2⟩, hodd⟩

/-- Valuation upper bound forced by lower-scale carry exclusion: for `p > 2 * k`, requiring at
least `e = (n - i).factorization p` odd-quotient scales forces `2 * e ≤ Nat.log p (2 * n)`. -/
lemma double_val_le_log_of_odd_count {k n i p : ℕ} (hp : p.Prime) (hik : i ≤ k) (hkn : k < n)
    (h2kp : 2 * k < p)
    (hcnt : (n - i).factorization p ≤
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => Odd ((2 * n) / p ^ j))).card) :
    2 * (n - i).factorization p ≤ Nat.log p (2 * n) := by
  rw [odd_scales_shift_above_val hp hik hkn h2kp] at hcnt
  have hle : ((Finset.Ico ((n - i).factorization p + 1) (Nat.log p (2 * n) + 1)).filter
      (fun j => Odd ((2 * n) / p ^ j))).card ≤
      (Finset.Ico ((n - i).factorization p + 1) (Nat.log p (2 * n) + 1)).card :=
    Finset.card_filter_le _ _
  rw [Nat.card_Ico] at hle
  omega

/-- Monotonicity of the progression modulus from `(2 * k)!` to `(k + 1)!` for `1 ≤ k`. -/
lemma factorial_pow_dvd_of_two_mul {k n : ℕ} (hk1 : 1 ≤ k)
    (hdiv : ((2 * k).factorial) ^ ((k + 1) ^ 2) ∣ n + 1) :
    ((k + 1).factorial) ^ ((k + 1) ^ 2) ∣ n + 1 :=
  (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega)) _).trans hdiv

/-- Elimination of all primes in `(k + 1, 2 * k]`: if `((2 * k)!) ^ ((k + 1) ^ 2) ∣ n + 1`, then
no prime `k + 1 < p ≤ 2 * k` can divide any factor `n - i` (`i ≤ k < n`). -/
lemma no_prime_le_two_mul_dvd_sub {k n p i : ℕ} (hp : p.Prime) (hkn : k < n) (hik : i ≤ k)
    (hkp : k + 1 < p) (hp2k : p ≤ 2 * k)
    (hdiv : ((2 * k).factorial) ^ ((k + 1) ^ 2) ∣ n + 1) :
    ¬ p ∣ n - i := by
  have hp_fac : p ∣ (2 * k).factorial := (Nat.Prime.dvd_factorial hp).mpr hp2k
  have hp_pow : p ∣ ((2 * k).factorial) ^ ((k + 1) ^ 2) := dvd_pow hp_fac (by positivity)
  have hp_n1 : p ∣ n + 1 := hp_pow.trans hdiv
  intro hdvd
  have hsub : p ∣ (n + 1) - (n - i) := Nat.dvd_sub hp_n1 hdvd
  have heq : (n + 1) - (n - i) = i + 1 := by omega
  rw [heq] at hsub
  have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hsub
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11.H2 := by
  intro h1 h2 k
  by_cases hk0 : k = 0
  · subst hk0
    exact k_zero_witness
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨n, hkn, hdiv2k, hsmooth, hdig⟩ := h2 k hk1
    have hdiv : ((k + 1).factorial) ^ ((k + 1) ^ 2) ∣ n + 1 :=
      factorial_pow_dvd_of_two_mul hk1 hdiv2k
    refine ⟨n, hkn, hdiv, ?_, (smooth_iff_large_prime_odd hkn hdiv).mp hsmooth⟩
    intro p hp hkp hpsq i hik hpni
    have h2kp : 2 * k < p := by
      by_contra hle
      exact no_prime_le_two_mul_dvd_sub hp (by omega) hik hkp (not_lt.mp hle) hdiv2k hpni
    exact (hdig p hp h2kp hpsq i hik hpni).trans (h1 n p hp (by omega) (by omega))

end OMA.R_Erdos396_erdos_396_R11_H2_R1

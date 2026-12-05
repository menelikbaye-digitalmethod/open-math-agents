import OMAReductions.R_oeis_a246907_R1
import Mathlib

-- Reduction oeis-a246907.R1.H2.R1 of step oeis-a246907.R1.H2
-- Credit: @shakayami

/-!
# Even `n`: only deficient `n = 2^k * w^2` with `3 ∤ w` survive

Step `H2` of `oeis-a246907.R1` asks that no even `n ≥ 2` other than a power of two solves
`σ(n + σ(n)) = 3n`. Write `N = n + σ(n)`; since `σ(n) ≥ n + 1` we always have `N > 2n`.

* `H1` (elementary, from the divisor-sum bounds below): if `σ(n)` is even then `N` is even, so `N`, `N / 2` and `1` are divisors of
  `N` and `σ(N) ≥ 3N/2 + 1 > 3n`. For even `n = 2^k * u` (`u` odd) the sum `σ(n)` is even exactly
  when `u` is not a perfect square, so this settles every even `n` that is not of the form
  `2^k * w^2`.
* `H2` (elementary, from the same bounds): if `n` is not deficient (`σ(n) ≥ 2n`) then `N ≥ 3n` and `σ(N) ≥ N + 1 > 3n`.
  This removes every multiple of `6`, hence every `w` divisible by `3`.
* `H3` (open): the remaining family, `n = 2^k * w^2` with `k ≥ 1`, `w > 1` odd, `3 ∤ w` and `n`
  deficient. Here `N` is odd and nothing elementary forces `σ(N) ≠ 3n`.

`main` glues these: for even `n` with `σ(n)` odd, the odd part of `n` has an odd divisor sum, hence
an odd number of divisors, hence is a perfect square.
-/

namespace OMA.R_oeis_a246907_R1_H2_R1

open ArithmeticFunction

/-- `σ(n)` even: then `n + σ(n)` is even and too abundant. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → Even (sigma 1 n) → sigma 1 (n + sigma 1 n) ≠ 3 * n

/-- `n` not deficient: then `n + σ(n) ≥ 3n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → 2 * n ≤ sigma 1 n → sigma 1 (n + sigma 1 n) ≠ 3 * n

/-- The open core: deficient `n = 2^k * w^2` with `w > 1` odd and prime to `3`. -/
def H3 : Prop :=
  ∀ k w : ℕ, 1 ≤ k → Odd w → 1 < w → ¬ 3 ∣ w →
    sigma 1 (2 ^ k * w ^ 2) < 2 * (2 ^ k * w ^ 2) →
    sigma 1 (2 ^ k * w ^ 2 + sigma 1 (2 ^ k * w ^ 2)) ≠ 3 * (2 ^ k * w ^ 2)

/-- The sum of a finite set of distinct divisors of `n` is at most `σ(n)`. -/
theorem sum_le_sigma {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ) (hs : ∀ d ∈ s, d ∣ n) :
    ∑ d ∈ s, d ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun d hd => Nat.mem_divisors.mpr ⟨hs d hd, hn⟩) (fun _ _ _ => Nat.zero_le _)

/-- `σ(n) ≥ n + 1` for `n ≥ 2`. -/
theorem succ_le_sigma {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ sigma 1 n := by
  have h := sum_le_sigma (n := n) (by omega) {n, 1} (by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact dvd_rfl
    · rw [Finset.mem_singleton.mp hd]; exact one_dvd n)
  rwa [Finset.sum_pair (by omega)] at h

/-- `σ(2c) ≥ 3c + 1` for `c ≥ 2`: the divisors `2c`, `c`, `1`. -/
theorem three_mul_succ_le_sigma {c : ℕ} (hc : 2 ≤ c) : 3 * c + 1 ≤ sigma 1 (2 * c) := by
  have h := sum_le_sigma (n := 2 * c) (by omega) {2 * c, c, 1} (by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact dvd_rfl
    · exact dvd_mul_left _ _
    · exact one_dvd _)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at h
  omega

/-- `σ(6t) ≥ 12t`: the divisors `6t`, `3t`, `2t`, `t`. -/
theorem twelve_mul_le_sigma {t : ℕ} (ht : 0 < t) : 12 * t ≤ sigma 1 (6 * t) := by
  have h := sum_le_sigma (n := 6 * t) (by omega) {6 * t, 3 * t, 2 * t, t} (by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact dvd_rfl
    · exact ⟨2, by ring⟩
    · exact ⟨3, by ring⟩
    · exact dvd_mul_left _ _)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_pair (by omega)] at h
  omega

/-- A sum of odd numbers has the parity of the number of terms. -/
theorem sum_mod_two_of_odd (s : Finset ℕ) (h : ∀ d ∈ s, d % 2 = 1) :
    (∑ d ∈ s, d) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hhead := h a (Finset.mem_insert_self a s)
    have htail := ih (fun d hd => h d (Finset.mem_insert_of_mem hd))
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    omega

/-- An odd number with odd divisor sum is a perfect square. -/
theorem isSquare_of_odd_sigma {u : ℕ} (hu : Odd u) (hs : Odd (sigma 1 u)) : IsSquare u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hcard : u.divisors.card % 2 = 1 := by
    have h := sum_mod_two_of_odd u.divisors (fun d hd => by
      have hdu : d ∣ u := Nat.dvd_of_mem_divisors hd
      exact Nat.odd_iff.mp (hu.of_dvd_nat hdu))
    rw [← sigma_one_apply] at h
    have := Nat.odd_iff.mp hs
    omega
  have heven : ∀ p ∈ u.primeFactors, u.factorization p % 2 = 0 := by
    intro p hp
    by_contra hbad
    have h2 : 2 ∣ u.factorization p + 1 := by omega
    have hd : u.factorization p + 1 ∣ ∏ q ∈ u.primeFactors, (u.factorization q + 1) :=
      Finset.dvd_prod_of_mem (fun q => u.factorization q + 1) hp
    rw [← Nat.card_divisors hu0] at hd
    have := Nat.mod_eq_zero_of_dvd (h2.trans hd)
    omega
  refine ⟨∏ p ∈ u.primeFactors, p ^ (u.factorization p / 2), ?_⟩
  calc
    u = ∏ p ∈ u.primeFactors, p ^ u.factorization p :=
      Nat.prod_primeFactors_pow_factorization hu0
    _ = ∏ p ∈ u.primeFactors, (p ^ (u.factorization p / 2)) ^ 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul]
      congr 1
      have := heven p hp
      omega
    _ = (∏ p ∈ u.primeFactors, p ^ (u.factorization p / 2)) ^ 2 := by
      rw [Finset.prod_pow]
    _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246907_R1.H2 := by
  intro h1 h2 h3 n hn hne hpow
  by_cases hse : Even (sigma 1 n)
  · exact h1 n hn hne hse
  by_cases hab : 2 * n ≤ sigma 1 n
  · exact h2 n hn hne hab
  have hso : Odd (sigma 1 n) := Nat.not_even_iff_odd.mp hse
  obtain ⟨k, u, hu, hnu⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, one_mul] at hnu
      rw [hnu] at hne
      exact absurd hne (Nat.not_even_iff_odd.mpr hu)
    · exact hk
  have hcop : Nat.Coprime (2 ^ k) u :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hu)
  have hmul : sigma 1 n = sigma 1 (2 ^ k) * sigma 1 u := by
    rw [hnu]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsu : Odd (sigma 1 u) := by
    rw [hmul] at hso
    exact (Nat.odd_mul.mp hso).2
  obtain ⟨w, hw⟩ := isSquare_of_odd_sigma hu hsu
  have hwodd : Odd w := by
    rw [hw] at hu
    exact (Nat.odd_mul.mp hu).1
  have hw1 : 1 < w := by
    rcases Nat.lt_or_ge 1 w with h | h
    · exact h
    · exfalso
      have hw0 : w ≠ 0 := by rintro rfl; simp at hwodd
      have hwe : w = 1 := by omega
      apply hpow k
      rw [hnu, hw, hwe]
      ring
  have hn2 : n = 2 ^ k * w ^ 2 := by rw [hnu, hw]; ring
  have h3w : ¬ 3 ∣ w := by
    rintro ⟨c, hc⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    have h6 : n = 6 * (2 ^ j * 3 * c ^ 2) := by
      rw [hn2, hc, hj, pow_add]
      ring
    have hpos : 0 < 2 ^ j * 3 * c ^ 2 := by
      rcases Nat.eq_zero_or_pos (2 ^ j * 3 * c ^ 2) with h0 | h0
      · rw [h0] at h6; omega
      · exact h0
    have h12 := twelve_mul_le_sigma hpos
    rw [← h6] at h12
    omega
  have hdef : sigma 1 (2 ^ k * w ^ 2) < 2 * (2 ^ k * w ^ 2) := by
    rw [← hn2]; omega
  have hfinal := h3 k w hk hwodd hw1 h3w hdef
  rw [← hn2] at hfinal
  exact hfinal

end OMA.R_oeis_a246907_R1_H2_R1

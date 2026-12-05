import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1

-- Reduction AgrawalConjecture.agrawal_conjecture.R1.H2.R1 of step AgrawalConjecture.agrawal_conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Parity discharge, sign-branch splitting, and prime-field projection for AgrawalConjecture.R1.H2

For any composite `n > 1`, prime `p` coprime to `n`, and `k > 0` with `p ^ k ∣ n ^ 2 - 1` and
`(X ^ (p ^ (k + 1)) - 1) ^ 2 ∣ (X - 1) ^ n - (X ^ n - 1)` in `(ZMod n)[X]`:
1. **Discharge of `p = 2, k ∈ {1, 2}`:** `n.Coprime 2` forces `Odd n`, hence `8 ∣ n ^ 2 - 1`,
   immediately closing `k = 1` (`4 ∣ n ^ 2 - 1`) and `k = 2` (`8 ∣ n ^ 2 - 1`). For `p = 2` and
   `3 ≤ k`, `2 ^ k ∣ (n - 1) * (n + 1)` with `gcd(n - 1, n + 1) = 2` forces
   `2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1`.
2. **Exact sign-branch splitting for odd primes `p ≥ 3`:** since `p` is odd, `p ^ k` is coprime
   to `gcd(n - 1, n + 1) ∣ 2`, so `p ^ k ∣ n ^ 2 - 1` splits cleanly into `p ^ k ∣ n - 1` (where
   `p ^ (k + 1) ∣ n - 1` suffices) and `p ^ k ∣ n + 1` (where `p ^ (k + 1) ∣ n + 1` suffices).
3. **Prime-field projection:** via `ZMod.castHom`, the polynomial divisibility projects to
   `(X ^ (p ^ (k + 1)) - 1) ^ 2 ∣ (X - 1) ^ n - (X ^ n - 1)` in `(ZMod q)[X]` for every prime
   divisor `q ∣ n`.

This splits `AgrawalConjecture.R1.H2` into three constrained subcases:
- `H1`: `p = 2` with `3 ≤ k`, `Odd n`, and `2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1`,
- `H2`: odd prime `3 ≤ p` with `p ^ k ∣ n - 1` (target `p ^ (k + 1) ∣ n - 1`),
- `H3`: odd prime `3 ≤ p` with `p ^ k ∣ n + 1` (target `p ^ (k + 1) ∣ n + 1`).
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1

open Polynomial

private theorem sq_sub_one_eq_mul {n : ℕ} (hn : 1 ≤ n) : n ^ 2 - 1 = (n - 1) * (n + 1) := by
  have h1 : 1 ≤ n ^ 2 := by nlinarith only [hn]
  zify [hn, h1]
  ring

private theorem eight_dvd_sq_sub_one_of_odd {n : ℕ} (ho : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨m, rfl⟩ := ho
  have h1 : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have : 1 ≤ (2 * m + 1) ^ 2 :=
      le_trans (by omega : 1 ≤ 2 * m + 1) (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    zify [this]; ring
  rw [h1]
  have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
  obtain ⟨t, ht⟩ := heven
  rw [ht]
  exact ⟨t, by ring⟩

private theorem two_pow_pred_dvd_sub_or_add {n k : ℕ} (hn : 1 < n) (ho : Odd n)
    (hk : 3 ≤ k) (hdvd : 2 ^ k ∣ n ^ 2 - 1) :
    2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1 := by
  rw [sq_sub_one_eq_mul (by omega)] at hdvd
  obtain ⟨m, rfl⟩ := ho
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  have hadd : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  rw [hsub, hadd] at hdvd
  have h4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    have : k = 2 + (k - 2) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have hmul : 2 * m * (2 * (m + 1)) = 4 * (m * (m + 1)) := by ring
  rw [h4, hmul] at hdvd
  have hdvd2 : 2 ^ (k - 2) ∣ m * (m + 1) := (mul_dvd_mul_iff_left (by decide : 4 ≠ 0)).mp hdvd
  have hpow_or : 2 ^ (k - 2) ∣ m ∨ 2 ^ (k - 2) ∣ m + 1 := by
    obtain ⟨a, b, ha, hb, hab⟩ := dvd_mul.mp hdvd2
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨b, hab⟩
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨2 ^ i, hab.trans (mul_comm (2 ^ i) b)⟩
    by_cases hi : i = 0
    · right; rw [hi, pow_zero, one_mul] at hab; rwa [hab]
    · by_cases hj : j = 0
      · left; rw [hj, pow_zero, mul_one] at hab; rwa [hab]
      · exfalso
        have h2m : 2 ∣ m := dvd_trans (dvd_pow_self 2 hi) ha
        have h2m1 : 2 ∣ m + 1 := dvd_trans (dvd_pow_self 2 hj) hb
        have h21 : 2 ∣ 1 := by
          have := Nat.dvd_sub h2m1 h2m
          rwa [Nat.add_sub_cancel_left] at this
        omega
  have hexp : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, pow_succ']
  rcases hpow_or with hm | hm1
  · left; rw [hsub, hexp]; exact Nat.mul_dvd_mul_left 2 hm
  · right; rw [hadd, hexp]; exact Nat.mul_dvd_mul_left 2 hm1

private theorem odd_prime_pow_dvd_sub_or_add {n p k : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hdvd : p ^ k ∣ n ^ 2 - 1) : p ^ k ∣ n - 1 ∨ p ^ k ∣ n + 1 := by
  rw [sq_sub_one_eq_mul (by omega)] at hdvd
  obtain ⟨a, b, ha, hb, hab⟩ := dvd_mul.mp hdvd
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨b, hab⟩
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨p ^ i, hab.trans (mul_comm (p ^ i) b)⟩
  by_cases hi : i = 0
  · right; rw [hi, pow_zero, one_mul] at hab; rwa [hab]
  · by_cases hj : j = 0
    · left; rw [hj, pow_zero, mul_one] at hab; rwa [hab]
    · exfalso
      have h1 : p ∣ n - 1 := dvd_trans (dvd_pow_self p hi) ha
      have h2 : p ∣ n + 1 := dvd_trans (dvd_pow_self p hj) hb
      have hsub : p ∣ 2 := by
        have := Nat.dvd_sub h2 h1
        rwa [show n + 1 - (n - 1) = 2 by omega] at this
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hsub
      have hge := hp.two_le
      omega

private theorem proj_prime_dvd {n q r : ℕ} (hqn : q ∣ n)
    (hdiv : ((X : Polynomial (ZMod n)) ^ r - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1)) :
    ((X : Polynomial (ZMod q)) ^ r - 1) ^ 2 ∣
      ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1) := by
  let φ : ZMod n →+* ZMod q := ZMod.castHom hqn (ZMod q)
  obtain ⟨u, hu⟩ := hdiv
  refine ⟨u.map φ, ?_⟩
  have hmap := congrArg (Polynomial.map φ) hu
  simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_one, map_X] using hmap

/-- The `p = 2` lifting branch for `3 ≤ k` (`k = 1, 2` discharged unconditionally by `8 ∣ n^2 - 1`),
with `Odd n`, `2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1`, and prime-field projections. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → ¬ n.Prime → Odd n → 3 ≤ k →
    2 ^ k ∣ n ^ 2 - 1 →
    (2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1) →
    ((X : Polynomial (ZMod n)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →
    2 ^ (k + 1) ∣ n ^ 2 - 1

/-- Odd prime `3 ≤ p` lifting branch when `p ^ k ∣ n - 1`: lifts directly to `p ^ (k + 1) ∣ n - 1`,
with prime-field projections at every prime `q ∣ n`. -/
def H2 : Prop :=
  ∀ n p k : ℕ, 1 < n → ¬ n.Prime → p.Prime → 3 ≤ p → n.Coprime p → 0 < k →
    p ^ k ∣ n - 1 →
    ((X : Polynomial (ZMod n)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →
    p ^ (k + 1) ∣ n - 1

/-- Odd prime `3 ≤ p` lifting branch when `p ^ k ∣ n + 1`: lifts directly to `p ^ (k + 1) ∣ n + 1`,
with prime-field projections at every prime `q ∣ n`. -/
def H3 : Prop :=
  ∀ n p k : ℕ, 1 < n → ¬ n.Prime → p.Prime → 3 ≤ p → n.Coprime p → 0 < k →
    p ^ k ∣ n + 1 →
    ((X : Polynomial (ZMod n)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →
    p ^ (k + 1) ∣ n + 1

theorem main : H1 → H2 → H3 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1.H2 := by
  intro hTwo hMinus hPlus n p k hn hcomp hp hcop hk hpk
  dsimp only
  intro hdiv
  have hproj : ∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1) :=
    fun q _ hqn => proj_prime_dvd hqn hdiv
  by_cases hp2 : p = 2
  · subst hp2
    have ho : Odd n := Nat.coprime_two_right.mp hcop
    have h8 : 8 ∣ n ^ 2 - 1 := eight_dvd_sq_sub_one_of_odd ho
    by_cases hk1 : k = 1
    · subst hk1
      exact dvd_trans (by decide : 2 ^ (1 + 1) ∣ 8) h8
    by_cases hk2 : k = 2
    · subst hk2
      simpa using h8
    have hk3 : 3 ≤ k := by omega
    have hbranch := two_pow_pred_dvd_sub_or_add hn ho hk3 hpk
    exact hTwo n k hn hcomp ho hk3 hpk hbranch hdiv hproj
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rcases odd_prime_pow_dvd_sub_or_add hn hp hp2 hpk with hsub | hadd
    · have hl := hMinus n p k hn hcomp hp hp3 hcop hk hsub hdiv hproj
      rw [sq_sub_one_eq_mul (by omega)]
      exact dvd_mul_of_dvd_left hl (n + 1)
    · have hl := hPlus n p k hn hcomp hp hp3 hcop hk hadd hdiv hproj
      rw [sq_sub_one_eq_mul (by omega)]
      exact dvd_mul_of_dvd_right hl (n - 1)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1

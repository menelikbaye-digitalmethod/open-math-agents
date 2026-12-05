import OMAReductions.R_mo_326123_R1
import Mathlib

-- Step mo-326123.R1.H1: no n with n ∣ 2 ^ n + 2 is divisible by 1093 ^ 2. In fact 1093 ∣ n already
-- forces n to be odd: 2 has order 364 modulo 1093 and 2 ^ r ≡ -2 (mod 1093) only for r = 183, so
-- n ≡ 183 (mod 364). And no odd n > 1 divides 2 ^ n + 2: write n - 1 = 2 ^ s m with m odd; every prime
-- p ∣ n has 2 ^ (n - 1) ≡ -1 (mod p), so 2 ^ m has order 2 ^ (s + 1) modulo p and p ≡ 1 (mod 2 ^ (s + 1));
-- then n ≡ 1 (mod 2 ^ (s + 1)), which contradicts 2 ^ s ∥ n - 1.

namespace OMAmo326123H1

open Nat

/-- If every prime factor of `n > 0` is `1` modulo `M ≥ 2`, then so is `n`. -/
theorem mod_eq_one_of_prime_factors (M : ℕ) (hM : 2 ≤ M) :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p % M = 1) → n % M = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hp
    rcases lt_or_ge n 2 with h1 | h1
    · have : n = 1 := by omega
      subst this
      exact mod_eq_of_lt (by omega)
    · have hmin := minFac_prime (show n ≠ 1 by omega)
      obtain ⟨k, hk⟩ := minFac_dvd n
      have hkpos : 0 < k := pos_of_ne_zero fun h0 => by simp [h0] at hk; omega
      have hklt : k < n := by
        rw [hk]
        have : 2 ≤ n.minFac := hmin.two_le
        nlinarith
      have hk1 : k % M = 1 := ih k hklt hkpos fun p hp' hpk => hp p hp' (by rw [hk]; exact Dvd.dvd.mul_left hpk _)
      have hp1 : n.minFac % M = 1 := hp _ hmin ⟨k, hk⟩
      rw [hk, mul_mod, hp1, hk1]
      exact mod_eq_of_lt (by omega)

/-- No odd `n > 1` divides `2 ^ n + 2`: every prime factor `p` of such an `n` has `2 ^ (n - 1) = -1`
modulo `p`, so with `n - 1 = 2 ^ s m`, `m` odd, the order of `2 ^ m` modulo `p` is `2 ^ (s + 1)`, and
`p ≡ 1 (mod 2 ^ (s + 1))`; then `n ≡ 1 (mod 2 ^ (s + 1))`, against `2 ^ s ∥ n - 1`. -/
theorem odd_not_dvd (n : ℕ) (hn1 : 1 < n) (hodd : Odd n) (h : n ∣ 2 ^ n + 2) : False := by
  obtain ⟨s, m, hm, hsm⟩ := exists_eq_two_pow_mul_odd (show n - 1 ≠ 0 by omega)
  have hM : 2 ≤ 2 ^ (s + 1) := Nat.le_self_pow (by omega) 2
  have key : ∀ p : ℕ, p.Prime → p ∣ n → p % 2 ^ (s + 1) = 1 := by
    intro p hpp hpn
    haveI := Fact.mk hpp
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hodd
      omega
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      have := (ZMod.natCast_eq_zero_iff 2 p).1 h2'
      have := le_of_dvd (by norm_num) this
      have := hpp.two_le
      omega
    have h1 : (2 : ZMod p) ^ (n - 1) = -1 := by
      have h0 : ((2 ^ n + 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hpn.trans h)
      push_cast at h0
      have e : (2 : ZMod p) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← _root_.pow_succ']
        congr 1
        omega
      rw [e] at h0
      have h3 : (2 : ZMod p) * (2 ^ (n - 1) + 1) = 0 := by rw [mul_add, mul_one]; exact h0
      have h4 := (mul_eq_zero.1 h3).resolve_left h2ne
      exact eq_neg_of_add_eq_zero_left h4
    have hx : ((2 : ZMod p) ^ m) ^ 2 ^ s = -1 := by
      rw [← pow_mul, mul_comm, ← hsm]
      exact h1
    have hne1 : (-1 : ZMod p) ≠ 1 := by
      intro h'
      apply h2ne
      linear_combination -h'
    have hord : orderOf ((2 : ZMod p) ^ m) = 2 ^ (s + 1) := by
      apply orderOf_eq_prime_pow
      · rw [hx]
        exact hne1
      · rw [pow_succ, pow_mul, hx]
        norm_num
    have hdv : orderOf ((2 : ZMod p) ^ m) ∣ p - 1 :=
      ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ h2ne)
    rw [hord] at hdv
    obtain ⟨c, hc⟩ := hdv
    have hp1 : p = 2 ^ (s + 1) * c + 1 := by have := hpp.two_le; omega
    rw [hp1, mul_add_mod]
    exact mod_eq_of_lt (by omega)
  have hn := mod_eq_one_of_prime_factors (2 ^ (s + 1)) hM n (by omega) key
  -- 2 ^ (s + 1) divides n - 1 = 2 ^ s m, so m is even
  have hdvd : 2 ^ (s + 1) ∣ n - 1 := by
    have := div_add_mod n (2 ^ (s + 1))
    rw [hn] at this
    exact ⟨n / 2 ^ (s + 1), by omega⟩
  rw [hsm, pow_succ] at hdvd
  have h2m : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvd
  obtain ⟨c, hc⟩ := hm
  omega

end OMAmo326123H1

open Nat OMAmo326123H1 in
theorem OMA.solution : OMA.R_mo_326123_R1.H1 := by
  intro n hn h hsq
  have h1093 : 1093 ∣ n := (dvd_pow_self 1093 (by norm_num)).trans hsq
  have hn1 : 1 < n := by
    have := le_of_dvd hn hsq
    omega
  -- 2 has order 364 modulo 1093, and 2 ^ r = -2 there forces r = 183, so n is odd
  have hmod : (2 ^ n + 2) % 1093 = 0 := mod_eq_zero_of_dvd (h1093.trans h)
  have h364 : 2 ^ 364 % 1093 = 1 := by decide +kernel
  have hper : 2 ^ n % 1093 = 2 ^ (n % 364) % 1093 := by
    have e : 2 ^ n = (2 ^ 364) ^ (n / 364) * 2 ^ (n % 364) := by
      rw [← pow_mul, ← pow_add, div_add_mod]
    rw [e, mul_mod, pow_mod, h364]
    simp
  have hr : (2 ^ (n % 364) + 2) % 1093 = 0 := by
    rw [add_mod, ← hper, ← add_mod]
    exact hmod
  have hcheck : ∀ r, r < 364 → (2 ^ r + 2) % 1093 = 0 → r % 2 = 1 := by decide +kernel
  have hodd : Odd n := by
    have h1 := hcheck (n % 364) (mod_lt _ (by norm_num)) hr
    have h2 : n % 364 % 2 = n % 2 := mod_mod_of_dvd n (by norm_num : 2 ∣ 364)
    exact odd_iff.2 (h2 ▸ h1)
  exact odd_not_dvd n hn1 hodd h

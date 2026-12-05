import OMAReductions.R_oeis_a369375_R1

/-!
# A369375, even indices: one more residue class of k modulo 5

Step `H1` of `oeis-a369375.R1`: for even `n > 5`, `k ≥ 2` and `k` not divisible by 3, the number
`D n (2^n k - 1) = |2^(2^n - 1) - 1 - 2^(2^n k - 1)|` is not prime.

Write `T = 2^n`. The residue of `T` modulo the order of 2 decides which small primes can divide `D`:
- `n ≡ 0 (mod 4)`: `T ≡ 16 (mod 20)` and `ord_41(2) = 20`. For `k ≡ 4 (mod 5)` the exponents are
  `T - 1 ≡ 15` and `Tk - 1 ≡ 3 (mod 20)`, and `2^15 - 1 - 2^3 = 32759 = 41 * 799`, so `41 ∣ D`.
- `n ≡ 2 (mod 4)`: `T ≡ 4 (mod 10)` and `ord_11(2) = 10`. For `k ≡ 2 (mod 5)` the exponents are
  `T - 1 ≡ 3` and `Tk - 1 ≡ 7 (mod 10)`, and `2^3 - 1 - 2^7 = -121`, so `11 ∣ D`.
Since `D ≥ 2^(T-1) + 1 > 41`, `D` is not prime in these classes. The two hypotheses below are the
classes that remain, one for each residue of `n` modulo 4.

Source: https://oeis.org/A369375
-/

-- Credit: @muhuuh

namespace OMA.R_oeis_a369375_R1_H1_R1

open OMA.S_oeis_a369375

/-- Indices `n ≡ 0 (mod 4)`: the classes left after the factors 13 (`3 ∣ k`) and 41 (`k ≡ 4 mod 5`). -/
def H1 : Prop := ∀ n k : ℕ, 5 < n → n % 4 = 0 → 2 ≤ k → k % 3 ≠ 0 → k % 5 ≠ 4 →
  ¬ (D n (2 ^ n * k - 1)).Prime

/-- Indices `n ≡ 2 (mod 4)`: the classes left after the factors 13 (`3 ∣ k`) and 11 (`k ≡ 2 mod 5`). -/
def H2 : Prop := ∀ n k : ℕ, 5 < n → n % 4 = 2 → 2 ≤ k → k % 3 ≠ 0 → k % 5 ≠ 2 →
  ¬ (D n (2 ^ n * k - 1)).Prime

lemma pow_eq_of_period' {R : Type*} [Monoid R] (a : R) {period exponent : ℕ}
    (h : a ^ period = 1) : a ^ exponent = a ^ (exponent % period) := by
  calc
    a ^ exponent = a ^ (exponent % period + period * (exponent / period)) := by
      rw [Nat.mod_add_div]
    _ = a ^ (exponent % period) := by rw [pow_add, pow_mul, h, one_pow, mul_one]

/-- `2^(r + 4 j) mod M` stays at a fixed point of multiplication by `16`. -/
lemma two_pow_mod_fix (M a r : ℕ) (h0 : 2 ^ r % M = a)
    (hfix : ∀ x : ℕ, x % M = a → x * 16 % M = a) (j : ℕ) : 2 ^ (r + 4 * j) % M = a := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [show r + 4 * (j + 1) = r + 4 * j + 4 by ring, pow_add]
    exact hfix _ ih

/-- A prime `p` divides `D` once both exponents are known modulo a period of 2 in `ZMod p`. -/
lemma dvd_of_exponents (p P e₁ e₂ n m : ℕ) [NeZero p] (hP : (2 : ZMod p) ^ P = 1)
    (h₁ : (2 ^ n - 1) % P = e₁) (h₂ : m % P = e₂) (hz : (2 : ZMod p) ^ e₁ - 1 - 2 ^ e₂ = 0) :
    p ∣ D n m := by
  have hcast : (((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [pow_eq_of_period' 2 hP (exponent := 2 ^ n - 1), h₁,
      pow_eq_of_period' 2 hP (exponent := m), h₂]
    exact hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  have ha := Int.natAbs_dvd_natAbs.mpr hd
  simpa [D] using ha

/-- `D n (2^n k - 1)` is large: at least `2^(2^n - 1) + 1`. -/
lemma big (n k : ℕ) (hn : 5 < n) (hk : 2 ≤ k) : 41 < D n (2 ^ n * k - 1) := by
  have hT : 64 ≤ 2 ^ n := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hm : 2 ^ n ≤ 2 ^ n * k - 1 := by
    have : 2 ^ n * 2 ≤ 2 ^ n * k := Nat.mul_le_mul_left _ hk
    omega
  have hA : (2 : ℤ) ^ 6 ≤ 2 ^ (2 ^ n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hB : (2 : ℤ) ^ (2 ^ n - 1 + 1) ≤ 2 ^ (2 ^ n * k - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hB
  norm_num at hA
  have hneg := neg_le_abs ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ (2 ^ n * k - 1))
  have h : (41 : ℤ) < |(2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ (2 ^ n * k - 1)| := by linarith
  rw [← Int.natCast_natAbs] at h
  unfold D
  exact_mod_cast h

/-- `n ≡ 0 (mod 4)` and `k ≡ 4 (mod 5)`: `41 ∣ D`. -/
lemma forty_one_dvd (n k : ℕ) (hn : 5 < n) (h4 : n % 4 = 0) (hk : k % 5 = 4) :
    41 ∣ D n (2 ^ n * k - 1) := by
  have hT : 2 ^ n % 20 = 16 := by
    obtain ⟨j, rfl⟩ : ∃ j, n = 4 + 4 * j := ⟨(n - 4) / 4, by omega⟩
    exact two_pow_mod_fix 20 16 4 (by norm_num) (fun x hx => by omega) j
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hkpos : 1 ≤ k := by omega
  have hprod : 2 ^ n * k % 20 = 4 := by
    rw [Nat.mul_mod, hT]
    omega
  have hge : 1 ≤ 2 ^ n * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hpos.ne' (by omega))
  refine dvd_of_exponents 41 20 15 3 n _ (by decide) (by omega) (by omega) (by decide)

/-- `n ≡ 2 (mod 4)` and `k ≡ 2 (mod 5)`: `11 ∣ D`. -/
lemma eleven_dvd (n k : ℕ) (hn : 5 < n) (h4 : n % 4 = 2) (hk : k % 5 = 2) :
    11 ∣ D n (2 ^ n * k - 1) := by
  have hT : 2 ^ n % 10 = 4 := by
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 + 4 * j := ⟨(n - 2) / 4, by omega⟩
    exact two_pow_mod_fix 10 4 2 (by norm_num) (fun x hx => by omega) j
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hprod : 2 ^ n * k % 10 = 8 := by
    rw [Nat.mul_mod, hT]
    omega
  have hge : 1 ≤ 2 ^ n * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hpos.ne' (by omega))
  refine dvd_of_exponents 11 10 3 7 n _ (by decide) (by omega) (by omega) (by decide)

theorem main : H1 → H2 → OMA.R_oeis_a369375_R1.H1 := by
  intro h1 h2 n k hn he hk hk3 hp
  have hn4 : n % 4 = 0 ∨ n % 4 = 2 := by
    obtain ⟨r, hr⟩ := he
    omega
  rcases hn4 with h4 | h4
  · by_cases h5 : k % 5 = 4
    · exact Nat.not_prime_of_dvd_of_lt (forty_one_dvd n k hn h4 h5) (by norm_num)
        (big n k hn hk) hp
    · exact h1 n k hn h4 hk hk3 h5 hp
  · by_cases h5 : k % 5 = 2
    · exact Nat.not_prime_of_dvd_of_lt (eleven_dvd n k hn h4 h5) (by norm_num)
        (by have := big n k hn hk; omega) hp
    · exact h2 n k hn h4 hk hk3 h5 hp

end OMA.R_oeis_a369375_R1_H1_R1

import OMAReductions.R_oeis_a387907_R1_H1_R2
import Mathlib

/-! The last six digits of `2^n` (`n ≥ 6`) have period `12500` (`2^12500 ≡ 1 (mod 5^6)`); a kernel
check over the `375` relevant classes finds an odd digit among the last six for every class outside
the list. An odd digit at a fixed position is an odd element of `Nat.digits 10 (2^n)`. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.A387907.p12500 : 2 ^ 12500 % 15625 = 1 := by decide +kernel

theorem OMA.A387907.period (q a : ℕ) (ha : 6 ≤ a) :
    2 ^ (a + 12500 * q) % 1000000 = 2 ^ a % 1000000 := by
  have h5 : 2 ^ (a + 12500 * q) ≡ 2 ^ a [MOD 15625] := by
    rw [pow_add, pow_mul]
    have : (2 ^ 12500) ^ q ≡ 1 ^ q [MOD 15625] := Nat.ModEq.pow q OMA.A387907.p12500
    rw [one_pow] at this
    simpa using Nat.ModEq.mul_left (2 ^ a) this
  have h2 : 2 ^ (a + 12500 * q) ≡ 2 ^ a [MOD 64] := by
    have e1 : 64 ∣ 2 ^ (a + 12500 * q) :=
      (show (64 : ℕ) = 2 ^ 6 by norm_num) ▸ Nat.pow_dvd_pow 2 (by omega)
    have e2 : 64 ∣ 2 ^ a := (show (64 : ℕ) = 2 ^ 6 by norm_num) ▸ Nat.pow_dvd_pow 2 ha
    exact (Nat.modEq_zero_iff_dvd.2 e1).trans (Nat.modEq_zero_iff_dvd.2 e2).symm
  have := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 15625 64)).1 ⟨h5, h2⟩
  exact this

theorem OMA.A387907.reduce (n : ℕ) (hn : 6 ≤ n) :
    2 ^ n % 1000000 = 2 ^ (n % 12500 + 12500) % 1000000 := by
  by_cases hs : n < 12500
  · rw [Nat.mod_eq_of_lt hs, show n + 12500 = n + 12500 * 1 by ring, OMA.A387907.period 1 n hn]
  · have e : n = (n % 12500 + 12500) + 12500 * (n / 12500 - 1) := by omega
    conv_lhs => rw [e]
    exact OMA.A387907.period _ _ (by omega)

theorem OMA.A387907.table : ∀ r0 ∈ [6, 11, 19, 23, 26, 43, 50, 66, 71, 90, 91, 99, 106, 150, 190],
    ∀ j < 25, r0 + 500 * j ∉ ([6, 11, 43, 50, 66, 71, 91, 99, 190, 511, 523, 526, 543, 571, 590, 591, 599, 606, 650,
    1006, 1011, 1019, 1023, 1050, 1066, 1071, 1099, 1190, 1519, 1526, 1550, 1590, 2006, 2019,
    2066, 2090, 2091, 2106, 2150, 2506, 2511, 2543, 2550, 2566, 2571, 2591, 2599, 2690, 3011,
    3023, 3026, 3043, 3071, 3090, 3091, 3099, 3106, 3150, 3506, 3511, 3519, 3523, 3550, 3566,
    3571, 3599, 3690, 4019, 4026, 4050, 4090, 4506, 4519, 4566, 4590, 4591, 4606, 4650, 5006,
    5011, 5043, 5050, 5066, 5071, 5091, 5099, 5190, 5511, 5523, 5526, 5543, 5571, 5590, 5591,
    5599, 5606, 5650, 6006, 6011, 6019, 6023, 6050, 6066, 6071, 6099, 6190, 6519, 6526, 6550,
    6590, 7006, 7019, 7066, 7090, 7091, 7106, 7150, 7506, 7511, 7543, 7550, 7566, 7571, 7591,
    7599, 7690, 8011, 8023, 8026, 8043, 8071, 8090, 8091, 8099, 8106, 8150, 8506, 8511, 8519,
    8523, 8550, 8566, 8571, 8599, 8690, 9019, 9026, 9050, 9090, 9506, 9519, 9566, 9590, 9591,
    9606, 9650, 10006, 10011, 10043, 10050, 10066, 10071, 10091, 10099, 10190, 10511, 10523,
    10526, 10543, 10571, 10590, 10591, 10599, 10606, 10650, 11006, 11011, 11019, 11023, 11050,
    11066, 11071, 11099, 11190, 11519, 11526, 11550, 11590, 12006, 12019, 12066, 12090, 12091,
    12106, 12150] : List ℕ) →
    ∃ i < 6, 2 ^ (r0 + 500 * j + 12500) % 1000000 / 10 ^ i % 10 % 2 = 1 := by
  decide +kernel

theorem OMA.A387907.low (N i : ℕ) (hi : i < 6) :
    N / 10 ^ i % 10 = N % 1000000 / 10 ^ i % 10 := by
  interval_cases i <;> norm_num <;> omega

theorem OMA.solution : OMA.R_oeis_a387907_R1_H1_R2.H1 := by
  intro n hn hr hS
  have e : n % 12500 = n % 500 + 500 * (n % 12500 / 500) := by omega
  have hj : n % 12500 / 500 < 25 := by omega
  rw [e] at hS
  obtain ⟨i, hi, hodd⟩ := OMA.A387907.table _ hr _ hj hS
  rw [← e, ← OMA.A387907.reduce n (by omega), ← OMA.A387907.low _ _ hi] at hodd
  exact OMA.R_oeis_a387907_R1.odd_digit i (2 ^ n) hodd

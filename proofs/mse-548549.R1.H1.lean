import OMAReductions.R_mse_548549_R1
import Mathlib

/-!
mse-548549 R1, step H1: `1 + d * (1 + 10 + ... + 10^n)` with `1 ≤ d ≤ 8`, `n ≥ 1` is never a square.
With `9 S + 1 = 100 * 10^(n-1)` (S the digit sum), a square `r^2 = 1 + d S` is impossible modulo 5
for d = 1, 2, 6, 7 and modulo 8 for d = 3, 4. For d = 5, `(3r - 2)(3r + 2) = 5 * 10^(n+1)` and for
d = 8, `(3r - 1)(3r + 1) = 8 * 10^(n+1)`; only one factor is divisible by 5, so it carries the whole
5-power and is too large (d = 8 with n = 1, 2: 89 and 889 are checked directly). The congruence part
follows the answer posted on the source page (math.stackexchange.com/questions/548549).
Credit: @ptc-prover-bot.
-/
namespace MSE548549H1

open Finset OMA.S_mse_548549

theorem geom (n : ℕ) : 9 * ∑ j ∈ range (n + 1), 10 ^ j + 1 = 10 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ 10 (k + 1)]
    generalize (∑ j ∈ range (k + 1), 10 ^ j) = S at ih ⊢
    generalize (10 : ℕ) ^ (k + 1) = A at ih ⊢
    omega

theorem sq_mod8 (r : ℕ) : r * r % 8 = 0 ∨ r * r % 8 = 1 ∨ r * r % 8 = 4 := by
  rcases (by omega : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨ r % 8 = 4 ∨ r % 8 = 5 ∨
    r % 8 = 6 ∨ r % 8 = 7) with h | h | h | h | h | h | h | h <;> simp [Nat.mul_mod, h]

theorem sq_mod5 (r : ℕ) : r * r % 5 = 0 ∨ r * r % 5 = 1 ∨ r * r % 5 = 4 := by
  rcases (by omega : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4) with
    h | h | h | h | h <;> simp [Nat.mul_mod, h]

theorem p25 (k : ℕ) : 24 * 10 ^ (k + 4) + 4 < 25 ^ (k + 4) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, pow_succ, pow_succ 25]
    generalize (10 : ℕ) ^ (k + 4) = A at ih ⊢
    generalize (25 : ℕ) ^ (k + 4) = B at ih ⊢
    omega

/-- Five-power divisibility forces `5^e ≤ u + c` when `u * (u + c) = 5^e * M` and `5 ∤ c`. -/
theorem five_pow_le (e u c M : ℕ) (hc : ¬ 5 ∣ c) (hM : 0 < M) (hu : u * (u + c) = 5 ^ e * M) :
    5 ^ e ≤ u + c := by
  have hdvd : 5 ^ e ∣ u * (u + c) := ⟨M, hu⟩
  have hpos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, zero_mul] at hu
      have : 0 < 5 ^ e * M := Nat.mul_pos (by positivity) hM
      omega
    · exact h
  by_cases h5 : 5 ∣ u + c
  · have hn : ¬ 5 ∣ u := by
      intro h
      exact hc ((Nat.dvd_add_right h).mp h5)
    have hcop : Nat.Coprime (5 ^ e) u :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hn)
    exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd)
  · have hcop : Nat.Coprime (5 ^ e) (u + c) :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5)
    have := Nat.le_of_dvd hpos (hcop.dvd_of_dvd_mul_right hdvd)
    omega

theorem core8 (k u : ℕ) (hu : u * (u + 2) = 8 * 10 ^ (k + 4)) : False := by
  have h10 : (10 : ℕ) ^ (k + 4) = 5 ^ (k + 4) * 2 ^ (k + 4) := by
    rw [← mul_pow]; norm_num
  have hle := five_pow_le (k + 4) u 2 (8 * 2 ^ (k + 4)) (by omega) (by positivity)
    (by rw [hu, h10]; ring)
  have h25 : (5 : ℕ) ^ (k + 4) * 5 ^ (k + 4) = 25 ^ (k + 4) := by
    rw [← mul_pow]; norm_num
  have hb := p25 k
  have hsq : 5 ^ (k + 4) * 5 ^ (k + 4) ≤ (u + 2) * (u + 2) := Nat.mul_le_mul hle hle
  have hux : u ≤ u * (u + 2) := Nat.le_mul_of_pos_right u (by omega)
  have hexp : (u + 2) * (u + 2) = u * (u + 2) + 2 * u + 4 := by ring
  rw [h25, hexp, hu] at hsq
  rw [hu] at hux
  generalize (10 : ℕ) ^ (k + 4) = A at hsq hux hb
  generalize (25 : ℕ) ^ (k + 4) = B at hsq hux hb
  omega

theorem core5 (m u : ℕ) (hm : 1 ≤ m) (hu : u * (u + 4) = 5 * 10 ^ m) : False := by
  have h10 : (10 : ℕ) ^ m = 5 ^ m * 2 ^ m := by
    rw [← mul_pow]; norm_num
  have hle := five_pow_le (m + 1) u 4 (2 ^ m) (by omega) (by positivity)
    (by rw [hu, h10, pow_succ]; ring)
  have h25 : (5 : ℕ) ^ (m + 1) * 5 ^ (m + 1) = 25 * 25 ^ m := by
    rw [← mul_pow, pow_succ]; ring
  have hlt : (10 : ℕ) ^ m < 25 ^ m := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hsq : 5 ^ (m + 1) * 5 ^ (m + 1) ≤ (u + 4) * (u + 4) := Nat.mul_le_mul hle hle
  have hux : u ≤ u * (u + 4) := Nat.le_mul_of_pos_right u (by omega)
  have hexp : (u + 4) * (u + 4) = u * (u + 4) + 4 * u + 16 := by ring
  rw [h25, hexp, hu] at hsq
  rw [hu] at hux
  generalize (10 : ℕ) ^ m = A at hsq hux hlt
  generalize (25 : ℕ) ^ m = B at hsq hux hlt
  omega

theorem H1 : ∀ d n : ℕ, 1 ≤ d → d ≤ 8 → 1 ≤ n → ¬ IsSquare (ddd d n) := by
  intro d n hd1 hd8 hn ⟨r, hr⟩
  unfold ddd at hr
  have g := geom n
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hP : (10 : ℕ) ^ (k + 1 + 1) = 100 * 10 ^ k := by rw [pow_succ, pow_succ]; ring
  rw [hP] at g
  have m8 := sq_mod8 r
  have m5 := sq_mod5 r
  generalize (∑ j ∈ Finset.range (k + 1 + 1), 10 ^ j) = S at hr g
  interval_cases d
  · generalize r * r = s at hr m8 m5
    generalize (10 : ℕ) ^ k = P at g
    omega
  · generalize r * r = s at hr m8 m5
    generalize (10 : ℕ) ^ k = P at g
    omega
  · generalize r * r = s at hr m8 m5
    generalize (10 : ℕ) ^ k = P at g
    omega
  · generalize r * r = s at hr m8 m5
    generalize (10 : ℕ) ^ k = P at g
    omega
  · -- d = 5: (3r - 2)(3r + 2) = 5 * 10^(k+2)
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      omega
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    apply core5 (k + 2) (3 * t + 1) (by omega)
    have h2 : (10 : ℕ) ^ (k + 2) = 100 * 10 ^ k := by rw [pow_add]; ring
    rw [h2]
    nlinarith [hr, g]
  · generalize r * r = s at hr m8 m5
    generalize (10 : ℕ) ^ k = P at g
    omega
  · generalize r * r = s at hr m8 m5
    generalize (10 : ℕ) ^ k = P at g
    omega
  · -- d = 8: (3r - 1)(3r + 1) = 8 * 10^(k+2)
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      omega
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    rcases k with _ | _ | k
    · norm_num at g
      have hS : S = 11 := by omega
      subst hS
      have : t ≤ 9 := by nlinarith
      interval_cases t <;> omega
    · norm_num at g
      have hS : S = 111 := by omega
      subst hS
      have : t ≤ 29 := by nlinarith
      interval_cases t <;> omega
    · apply core8 k (3 * t + 2)
      have h2 : (10 : ℕ) ^ (k + 4) = 100 * 10 ^ (k + 2) := by rw [pow_add, pow_add]; ring
      rw [h2]
      nlinarith [hr, g]

end MSE548549H1

theorem OMA.solution : OMA.R_mse_548549_R1.H1 := MSE548549H1.H1


import OMAReductions.R_oeis_a235112_R1
import Mathlib

/-!
Reduction of the Rosser–Schoenfeld upper bound `p_n < n (log n + log log n)` for `n ≥ 6`
(Rosser–Schoenfeld 1962, (3.13)).

For `x ≥ 9·10^7` we assume the explicit Chebyshev bound `|θ(x) - x| ≤ x / log³ x`
(Dusart, Estimates of some functions over primes without R.H., 2010, Theorem 5.2); the same
statement is the hypothesis `Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H1`, so one
proof of it serves both. Splitting `log x = log p + log (x / p)` over the primes `p ≤ x` gives
`π(x) log x ≥ θ(x) + log 2 · π(x / 2)`, and Chebyshev's bound in Mathlib (`Chebyshev.pi_ge`) gives
`π(m) log m ≥ m log 2 - log (m + 1)`. For `n ≥ 6·10^6` and `x` the largest integer below
`n (log n + log log n)` this yields `π(x) ≥ n`, because the extra term `log 2 · π(x / 2)` (about
`0.24 x / log x`) exceeds both the error `x / log³ x` and the loss `n log log n / log n`
(at most `0.181 n`) coming from `log x ≤ log n + log log n + log log n / log n`.
The range `6 ≤ n < 6·10^6` is a finite computation and stays a separate hypothesis
(checked numerically: the smallest relative margin there is 5%).
-/

namespace OMA.R_oeis_a235112_R1_H2_R1

open Real Finset Nat Chebyshev

/-- Dusart's explicit Chebyshev bound (2010, Theorem 5.2) from `9·10^7` on. -/
def H1 : Prop := ∀ x : ℝ, 90000000 ≤ x →
  |Chebyshev.theta x - x| ≤ x / Real.log x ^ 3

/-- The finite range below `6·10^6`. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n < 6000000 →
  (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log n + Real.log (Real.log n))

lemma pi_mul_log_ge (n : ℕ) :
    Chebyshev.theta n + Real.log 2 * (Nat.primeCounting (n / 2) : ℝ) ≤
      (Nat.primeCounting n : ℝ) * Real.log n := by
  rw [theta_eq_sum_primesLE_log, ← primesLE_card_eq_primeCounting,
    ← primesLE_card_eq_primeCounting]
  have hsplit : (#(primesLE n) : ℝ) * Real.log n =
      ∑ p ∈ primesLE n, Real.log p + ∑ p ∈ primesLE n, (Real.log n - Real.log p) := by
    rw [← sum_add_distrib]
    simp
  rw [hsplit]
  gcongr
  have hsub : primesLE (n / 2) ⊆ primesLE n := primesLE_mono (Nat.div_le_self n 2)
  calc Real.log 2 * (#(primesLE (n / 2)) : ℝ)
      = ∑ p ∈ primesLE (n / 2), Real.log 2 := by simp [mul_comm]
    _ ≤ ∑ p ∈ primesLE (n / 2), (Real.log n - Real.log p) := by
        apply sum_le_sum
        intro p hp
        have h2 := two_le_of_mem_primesLE hp
        have hle := le_of_mem_primesLE hp
        have h2p : ((2 * p : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * p ≤ n)
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have := Real.log_le_log (by positivity) h2p
        rw [Nat.cast_mul, Real.log_mul (by norm_num) hp0.ne'] at this
        push_cast at this
        linarith
    _ ≤ ∑ p ∈ primesLE n, (Real.log n - Real.log p) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        have hle := le_of_mem_primesLE hp
        have h2 := two_le_of_mem_primesLE hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have := Real.log_le_log hp0 (Nat.cast_le.mpr hle)
        linarith

lemma exp_pow_lt {k : ℕ} {B : ℝ} (hk : k ≠ 0) (h : (2.7182818286 : ℝ) ^ k < B) : Real.exp k < B := by
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp k = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ k < 2.7182818286 ^ k := pow_lt_pow_left₀ h1 h0.le hk
    _ < B := h

lemma log_ge_of {x : ℝ} {k : ℕ} (hk0 : k ≠ 0) (hk : (2.7182818286 : ℝ) ^ k < x) : (k : ℝ) ≤ Real.log x := by
  have hx : 0 < x := lt_of_le_of_lt (by positivity) hk
  rw [Real.le_log_iff_exp_le hx]
  exact (exp_pow_lt hk0 hk).le

/-- `log L ≤ 0.181 L` for `L ≥ 15`. -/
lemma loglog_small {L : ℝ} (hL : 15 ≤ L) : Real.log L ≤ 0.181 * L := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < L / 16)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_lt_d9
  linarith

set_option maxHeartbeats 1000000 in
theorem large (h1 : H1) (n : ℕ) (hn : 6000000 ≤ n) :
    (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log n + Real.log (Real.log n)) := by
  have hnR : (6000000 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log n with hL
  have hL15 : (15 : ℝ) ≤ L := by
    have := log_ge_of (k := 15) (by norm_num) (x := n) (by norm_num; linarith)
    norm_num at this; exact this
  set LL := Real.log L with hLL
  have hLL2 : (2 : ℝ) ≤ LL := by
    have := log_ge_of (k := 2) (by norm_num) (x := L) (by norm_num; linarith)
    norm_num at this; exact this
  have hLLs : LL ≤ 0.181 * L := loglog_small hL15
  set y : ℝ := n * (L + LL) with hy
  have hy0 : 102000000 ≤ y := by
    have : (17 : ℝ) ≤ L + LL := by linarith
    nlinarith
  -- x: the largest natural number below y (up to one)
  set x : ℕ := ⌊y⌋₊ - 1 with hx
  have hfl := Nat.floor_le (by linarith : (0 : ℝ) ≤ y)
  have hfl2 := Nat.lt_floor_add_one y
  have hx1 : 1 ≤ ⌊y⌋₊ := by
    rw [Nat.one_le_floor_iff]; linarith
  have hxR : (x : ℝ) = (⌊y⌋₊ : ℝ) - 1 := by
    rw [hx, Nat.cast_sub hx1]; simp
  have hxy : (x : ℝ) < y := by rw [hxR]; linarith
  have hxy2 : y - 2 ≤ (x : ℝ) := by rw [hxR]; linarith
  have hx9 : (90000000 : ℝ) ≤ x := by linarith
  -- ℓ = log x
  set ℓ := Real.log x with hℓ
  have hℓ18 : (18 : ℝ) ≤ ℓ := by
    have := log_ge_of (k := 18) (by norm_num) (x := (x : ℝ)) (by norm_num; linarith)
    norm_num at this; exact this
  have hx0 : (0 : ℝ) < x := by linarith
  have hLpos : 0 < L := by linarith
  have hlogy : Real.log y = L + Real.log (L + LL) := by
    rw [hy, Real.log_mul (by positivity) (by positivity)]
  have hlogLL : Real.log (L + LL) ≤ LL + LL / L := by
    have : L + LL = L * (1 + LL / L) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + LL / L)
    linarith
  have hℓB : ℓ ≤ L + LL + LL / L := by
    have := Real.log_le_log hx0 hxy.le
    linarith
  have hLLL : LL / L ≤ 0.181 := by
    rw [div_le_iff₀ hLpos]; linarith
  -- the counting estimates at x
  have tn := (abs_le.mp (h1 x hx9)).1
  rw [← hℓ] at tn
  have key := pi_mul_log_ge x
  rw [← hℓ] at key
  set m := x / 2 with hm
  have hm2 : 2 ≤ m := by
    have : 90000000 ≤ x := by exact_mod_cast hx9
    omega
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have h2m : (x : ℝ) ≤ 2 * m + 1 := by exact_mod_cast (show x ≤ 2 * m + 1 by omega)
  have hmx : (m : ℝ) + 1 ≤ x := by
    have : 90000000 ≤ x := by exact_mod_cast hx9
    exact_mod_cast (show m + 1 ≤ x by omega)
  have hlm : Real.log m ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have hlm1 : Real.log (m + 1) ≤ ℓ := Real.log_le_log (by linarith) hmx
  have hlm0 : 0 < Real.log m := Real.log_pos hm1
  have pg := Chebyshev.pi_ge m
  rw [div_le_iff₀ hlm0] at pg
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hQ0 : (0 : ℝ) ≤ (Nat.primeCounting m : ℝ) := by positivity
  have hP0 : (0 : ℝ) ≤ (Nat.primeCounting x : ℝ) := by positivity
  have Qℓ : 0.69 * (m : ℝ) - ℓ ≤ (Nat.primeCounting m : ℝ) * ℓ := by
    have : (Nat.primeCounting m : ℝ) * Real.log m ≤ (Nat.primeCounting m : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_left hlm hQ0
    nlinarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ3 : (5832 : ℝ) ≤ ℓ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hℓ18 3
    norm_num at this ⊢; linarith
  have hℓ2 : (324 : ℝ) ≤ ℓ ^ 2 := by nlinarith
  -- θ(x) + log 2 π(m) ≥ x - x/ℓ^3 + 0.69 π(m)
  have hPℓ : (x : ℝ) - x / ℓ ^ 3 + 0.69 * (Nat.primeCounting m : ℝ) ≤
      (Nat.primeCounting x : ℝ) * ℓ := by
    have : 0.69 * (Nat.primeCounting m : ℝ) ≤ Real.log 2 * (Nat.primeCounting m : ℝ) :=
      mul_le_mul_of_nonneg_right hlog2 hQ0
    linarith
  have hnl : 0 ≤ (n : ℝ) * ℓ := by positivity
  -- x ≥ 0.98 n ℓ - 2
  have hxnℓ : 0.98 * ((n : ℝ) * ℓ) - 2 ≤ x := by
    have hB : ℓ * (1 - 0.181 / 15) ≤ L + LL := by linarith
    have : (n : ℝ) * (ℓ * (1 - 0.181 / 15)) ≤ (n : ℝ) * (L + LL) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have e : (n : ℝ) * (ℓ * (1 - 0.181 / 15)) = ((n : ℝ) * ℓ) * (1 - 0.181 / 15) := by ring
    rw [e] at this
    linarith
  have h4 : (n : ℝ) * ℓ ≤ (x : ℝ) + 2 + 0.181 * n := by
    have h41 : (n : ℝ) * ℓ ≤ (n : ℝ) * (L + LL + LL / L) :=
      mul_le_mul_of_nonneg_left hℓB (by positivity)
    have h42 : (n : ℝ) * (LL / L) ≤ (n : ℝ) * 0.181 :=
      mul_le_mul_of_nonneg_left hLLL (by positivity)
    have e : (n : ℝ) * (L + LL + LL / L) = y + (n : ℝ) * (LL / L) := by rw [hy]; ring
    linarith
  have hLx : ℓ ≤ (x : ℝ) / 1000 + 999 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < x / 1000)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have h1000 : Real.log 1000 ≤ 999 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000)
      linarith
    rw [← hℓ] at h
    linarith
  have hgoal : (n : ℝ) * ℓ * ℓ ≤ (Nat.primeCounting x : ℝ) * ℓ * ℓ := by
    have h3 := mul_le_mul_of_nonneg_right hPℓ hℓ0.le
    have e3 : ((x : ℝ) - x / ℓ ^ 3 + 0.69 * (Nat.primeCounting m : ℝ)) * ℓ =
        (x : ℝ) * ℓ - x / ℓ ^ 2 + 0.69 * ((Nat.primeCounting m : ℝ) * ℓ) := by
      field_simp
    rw [e3] at h3
    have err : (x : ℝ) / ℓ ^ 2 ≤ x / 324 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hℓ2
    have h5 := mul_le_mul_of_nonneg_right h4 hℓ0.le
    have e5 : ((x : ℝ) + 2 + 0.181 * n) * ℓ = (x : ℝ) * ℓ + 2 * ℓ + 0.181 * ((n : ℝ) * ℓ) := by ring
    rw [e5] at h5
    linarith
  have hgoal' : (n : ℝ) * ℓ ≤ (Nat.primeCounting x : ℝ) * ℓ := le_of_mul_le_mul_right hgoal hℓ0
  have hPn : (n : ℝ) ≤ (Nat.primeCounting x : ℝ) := le_of_mul_le_mul_right hgoal' hℓ0
  have hPn' : n ≤ Nat.primeCounting x := by exact_mod_cast hPn
  -- the n-th prime is at most x
  have hlt : n - 1 < Nat.count Nat.Prime (x + 1) := by
    have : Nat.primeCounting x = Nat.count Nat.Prime (x + 1) := rfl
    omega
  have hnth := Nat.nth_lt_of_lt_count hlt
  have hle : OMA.S_oeis_a235112.prime n ≤ x := by
    unfold OMA.S_oeis_a235112.prime; omega
  have hleR : (OMA.S_oeis_a235112.prime n : ℝ) ≤ x := by exact_mod_cast hle
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a235112_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n < 6000000
  · exact h2 n hn h
  · exact large h1 n (by omega)

end OMA.R_oeis_a235112_R1_H2_R1

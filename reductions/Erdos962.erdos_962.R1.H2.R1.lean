import OMAReductions.R_Erdos962_erdos_962_R1

-- Reduction Erdos962.erdos_962.R1.H2.R1 of step Erdos962.erdos_962.R1.H2
-- Credit: @shunendo181-boop

/-!
# Erdős 962, exponents `1/2 + 1/d`: `d ≤ 2` proved, `d = 3` and `d ≥ 4` left

`H2` of `Erdos962.erdos_962.R1` asks, for every `d ≥ 1`, that eventually every `r` with
`Erdos962Prop n r` (some `m ≤ n` such that each of `m + 1, …, m + r` has a prime factor `> r`)
satisfies `log r ≤ (log n) ^ (1/2 + 1/d)`.

* `d ≤ 2` is proved here (`d_le_two`). If `Erdos962Prop n r` and `r ≥ 1`, then `r ≤ m ≤ n`:
  otherwise `r` itself lies in `m + 1, …, m + r` and would need a prime factor `> r`. So
  `log r ≤ log n ≤ (log n) ^ (1/2 + 1/d)` once `log n ≥ 1`, as the exponent is at least `1`.
* `H1` (`d = 3`, exponent `5/6`) and `H2` (`d ≥ 4`): open. Tao's `k(n) ≤ (1 + o(1)) √n`
  (`erdos_962.variants.tao_upper_bound`) only gives exponent `1`.
-/

open Filter Real

namespace OMA.R_Erdos962_erdos_962_R1_H2_R1

/-- `d = 3`: exponent `1/2 + 1/3`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (3 : ℕ))

/-- `d ≥ 4`. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))

/-- A run `m + 1, …, m + r` (`m ≤ n`) of integers with prime factors `> r` has `r ≤ n`. -/
lemma le_of_prop {n r : ℕ} (h : Erdos962.Erdos962Prop n r) : r ≤ n := by
  obtain ⟨m, hm, hall⟩ := h
  by_contra hrn
  have hmr : m < r := by omega
  obtain ⟨p, hp, hpr, hpd⟩ := hall (r - m) ⟨by omega, by omega⟩
  rw [show m + (r - m) = r by omega] at hpd
  have := Nat.le_of_dvd (by omega) hpd
  omega

/-- The exponents `1/2 + 1/d ≥ 1`, i.e. `d ≤ 2`. -/
theorem d_le_two : ∀ d : ℕ, 1 ≤ d → d ≤ 2 → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ)) := by
  intro d hd1 hd2
  filter_upwards [eventually_ge_atTop 3] with n hn r hr
  have hrn : r ≤ n := le_of_prop hr
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hn3
  have he : (1 : ℝ) ≤ 1 / 2 + 1 / (d : ℝ) := by
    have hd : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have : (1 : ℝ) / 2 ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd0 hd
    linarith
  have h1 : Real.log (r : ℝ) ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp only [Nat.cast_zero, Real.log_zero]; linarith
    · exact Real.log_le_log (by exact_mod_cast hr0) (by exact_mod_cast hrn)
  calc Real.log (r : ℝ) ≤ Real.log (n : ℝ) := h1
    _ = Real.rpow (Real.log (n : ℝ)) 1 := (Real.rpow_one _).symm
    _ ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 he

/-- Main: `d ≤ 2` is proved, `d = 3` is `H1`, `d ≥ 4` is `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos962_erdos_962_R1.H2 := by
  intro h1 h2 d hd
  rcases (show d ≤ 2 ∨ d = 3 ∨ 4 ≤ d by omega) with h | rfl | h4
  · exact d_le_two d hd h
  · exact h1
  · exact h2 d h4

end OMA.R_Erdos962_erdos_962_R1_H2_R1

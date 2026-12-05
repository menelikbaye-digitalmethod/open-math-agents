import OMAStatements.S_oeis_a372529
import Mathlib

/-! Separate absolute convergence inside the fixed-point radius from
the eventual coefficient lower bound needed for a full root limit. -/

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a372529_R1

open Filter OMA.S_oeis_a372529

/-- The coefficient at degree n+2 determines a(n) from earlier terms. -/
private theorem coefficients_unique {a b : ℕ → ℤ}
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (ha : SatisfiesEq a)
    (hb0 : b 0 = 0) (hb1 : b 1 = 1) (hb : SatisfiesEq b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> simp [ha0, ha1, hb0, hb1]
    let left := (Finset.range (n + 2 + 1)).filter (fun j => 2 * j ≤ n + 2)
    let right := (Finset.range (n + 2 + 1)).filter (fun j => 3 * j ≤ n + 2)
    have hmem : 1 ∈ left := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have hrest :
        (∑ j ∈ left.erase 1, a (n + 2 - 2 * j) * a j) =
          ∑ j ∈ left.erase 1, b (n + 2 - 2 * j) * b j := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      have hjle := (Finset.mem_filter.mp hj).2
      by_cases hj0 : j = 0
      · subst j
        simp [ha0, hb0]
      by_cases hjn : j < n
      · rw [ih _ (by omega : n + 2 - 2 * j < n), ih j hjn]
      · have hzero : n + 2 - 2 * j = 0 := by omega
        simp [hzero, ha0, hb0]
    have hright :
        (∑ j ∈ right, a j * (Nat.choose j (n + 2 - 3 * j) : ℤ)) =
          ∑ j ∈ right, b j * (Nat.choose j (n + 2 - 3 * j) : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjle := (Finset.mem_filter.mp hj).2
      rw [ih j (by omega)]
    have expose (c : ℕ → ℤ) (hc : c 1 = 1) :
        (∑ j ∈ left, c (n + 2 - 2 * j) * c j) =
          (∑ j ∈ left.erase 1, c (n + 2 - 2 * j) * c j) + c n := by
      have hh := Finset.sum_erase_add left (fun j => c (n + 2 - 2 * j) * c j) hmem
      simpa [hc] using hh.symm
    have haa := ha (n + 2)
    have hbb := hb (n + 2)
    change (∑ j ∈ left, a (n + 2 - 2 * j) * a j) =
      ∑ j ∈ right, a j * (Nat.choose j (n + 2 - 3 * j) : ℤ) at haa
    change (∑ j ∈ left, b (n + 2 - 2 * j) * b j) =
      ∑ j ∈ right, b j * (Nat.choose j (n + 2 - 3 * j) : ℤ) at hbb
    rw [expose a ha1, hrest, hright] at haa
    rw [expose b hb1] at hbb
    exact add_left_cancel (haa.trans hbb.symm)

private theorem scaled_root_bounds {x u v : ℝ} {n : ℕ} (hx : 0 < x) (hu : 0 < u)
    (hv : 0 < v) (hn : 0 < n) (hlo : x * u ^ n ≤ 1) (hhi : 1 ≤ x * v ^ n) :
    u ≤ x ^ (-(1 / (n : ℝ))) ∧ x ^ (-(1 / (n : ℝ))) ≤ v := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hre : (-(1 / (n : ℝ))) * (n : ℝ) = -1 := by field_simp
  have hpow : (x ^ (-(1 / (n : ℝ)))) ^ n = x⁻¹ := by
    rw [← Real.rpow_mul_natCast hx.le, hre, Real.rpow_neg_one]
  have hxpow := Real.rpow_nonneg hx.le (-(1 / (n : ℝ)))
  constructor
  · apply (Real.rpow_le_rpow_iff hu.le hxpow hn').mp
    rw [Real.rpow_natCast, Real.rpow_natCast, hpow]
    rw [← one_div]
    exact (le_div_iff₀ hx).mpr (by simpa [mul_comm] using hlo)
  · apply (Real.rpow_le_rpow_iff hxpow hv.le hn').mp
    rw [Real.rpow_natCast, Real.rpow_natCast, hpow]
    exact (inv_le_iff_one_le_mul₀' hx).mpr hhi

/-- One normalized solution is absolutely summable at every positive real radius below r. -/
def H1 : Prop :=
  ∀ r : ℝ, 0 < r → r ^ 3 + r ^ 2 - 1 = 0 →
    ∃ b : ℕ → ℤ, b 0 = 0 ∧ b 1 = 1 ∧ SatisfiesEq b ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < r → Summable (fun n : ℕ => |(b n : ℝ)| * ρ ^ n)

/-- Scaled coefficients may get small, but eventually lose at most a power of n. -/
def H2 : Prop :=
  ∀ a : ℕ → ℤ, a 0 = 0 → a 1 = 1 → SatisfiesEq a →
    ∀ r : ℝ, 0 < r → r ^ 3 + r ^ 2 - 1 = 0 →
      ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, 1 ≤ |(a n : ℝ)| * r ^ n * (n : ℝ) ^ d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372529.main := by
  intro convergence lower a ha0 ha1 ha r hr hroot
  obtain ⟨b, hb0, hb1, hb, habs⟩ := convergence r hr hroot
  have heq := coefficients_unique ha0 ha1 ha hb0 hb1 hb
  subst b
  obtain ⟨d, hlower⟩ := lower a ha0 ha1 ha r hr hroot
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (r / 2) (ε / 2)
  let u := r - δ
  let v := r + δ
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have hu : 0 < u := by dsimp [u]; linarith
  have hur : u < r := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hrv : r < v := by dsimp [v]; linarith
  have hsmall : ∀ᶠ n : ℕ in atTop, |(a n : ℝ)| * u ^ n < 1 :=
    (habs u hu hur).tendsto_atTop_zero (Iio_mem_nhds zero_lt_one)
  have hdecay : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ d * (r / v) ^ n < 1 :=
    (tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg hr.le hv.le)
      ((div_lt_one hv).2 hrv)) (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall, hlower, hdecay] with n hn hsmall hcoef hdecay
  have hx : 0 < |(a n : ℝ)| := lt_of_le_of_ne (abs_nonneg _) fun hz => by
    rw [← hz, zero_mul, zero_mul] at hcoef
    linarith
  have hprod : v ^ n * (r / v) ^ n = r ^ n := by
    rw [← mul_pow, mul_comm, div_mul_cancel₀ _ hv.ne']
  have hlarge : 1 ≤ |(a n : ℝ)| * v ^ n := calc
    1 ≤ |(a n : ℝ)| * r ^ n * (n : ℝ) ^ d := hcoef
    _ = (|(a n : ℝ)| * v ^ n) * ((n : ℝ) ^ d * (r / v) ^ n) := by
      rw [← hprod]
      ring
    _ ≤ |(a n : ℝ)| * v ^ n := mul_le_of_le_one_right (by positivity) hdecay.le
  obtain ⟨hleft, hright⟩ := scaled_root_bounds hx hu hv hn hsmall.le hlarge
  rw [Real.dist_eq, abs_lt]
  dsimp [u] at hleft
  dsimp [v] at hright
  constructor <;> linarith

end OMA.R_oeis_a372529_R1

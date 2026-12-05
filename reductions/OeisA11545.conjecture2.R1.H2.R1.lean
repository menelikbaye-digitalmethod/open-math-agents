import OMAReductions.R_OeisA11545_conjecture2_R1

-- Reduction OeisA11545.conjecture2.R1.H2.R1 of step OeisA11545.conjecture2.R1.H2
-- Credit: @galkatz373

/-!
# Higher-order alternating-series refinement of the boundary window for OeisA11545.conjecture2.R1.H2

For `n ≥ 511`, `m = 10 ^ n`, `j = ⌊π * m⌋ + 1`, and `δ = m * j - π * m ^ 2 ∈ (1.0471975, 1.0471976)`:
substituting `j = π * m + δ / m` into the alternating Taylor series of `arctan (1 / m)` gives
`j * arctan (1 / m) - π = (δ - π / 3) / m^2 + (π / 5 - δ / 3) / m^4 + O(1 / m^6)`.
Because `π / 5 - δ / 3 ∈ (0.2792, 0.2793)` is strictly positive:
1. **Unconditional upper-half discharge:** the 7th-order lower bound
   `arctan x ≥ x - x^3 / 3 + x^5 / 5 - x^7 / 7` proves `π ≤ j * arctan (1 / m)` unconditionally
   whenever `π / 3 - 279 / (1000 * m^2) ≤ δ` (discharging the entire upper half `[π / 3, 1.0471976)`
   and an extra `279 / (1000 * m^2)` margin below `π / 3`).
2. **Pure `arctan`-free Diophantine lower half (`H1`):** the 5th-order upper bound
   `arctan x ≤ x - x^3 / 3 + x^5 / 5` proves `j * arctan (1 / m) < π` unconditionally whenever
   `δ ≤ π / 3 - 280 / (1000 * m^2)`, converting that entire region into the pure Diophantine
   exclusion `¬ (1.0471975 < δ ∧ δ ≤ π / 3 - 280 / (1000 * m^2))`.
3. **Ultra-narrow transition strip (`H2`):** isolates the remaining boundary to the `1 / (1000 * m^2)`-wide
   strip `π / 3 - 280 / (1000 * m^2) < δ < π / 3 - 279 / (1000 * m^2)`.
-/

namespace OMA.R_OeisA11545_conjecture2_R1_H2_R1

open Real Finset Filter
open scoped Topology

private theorem atan_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * (x ^ (2 * i + 1) / (2 * i + 1))) ≤ arctan x ∧
    arctan x ≤ ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * (x ^ (2 * i + 1) / (2 * i + 1)) := by
  let f (i : ℕ) := x ^ (2 * i + 1) / (2 * i + 1 : ℝ)
  have hanti : Antitone f := by
    intro i j hij
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx1.le (by omega)) (by positivity)
      (by exact_mod_cast (show 2 * i + 1 ≤ 2 * j + 1 by omega))
  have hsum := (Real.hasSum_arctan (x := x)
    (by simp [Real.norm_eq_abs, abs_of_nonneg hx, hx1])).tendsto_sum_nat
  have hlim : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * f i) atTop (𝓝 (arctan x)) := by
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_div_assoc] using hsum
  exact ⟨hanti.alternating_series_le_tendsto hlim k, hanti.tendsto_le_alternating_series hlim k⟩

private theorem atan_lower7 {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ arctan x := by
  have h := (atan_bounds hx hx1 2).1
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem atan_upper5 {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have h := (atan_bounds hx hx1 1).2
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem upper_region_ok {m j : ℝ} (hm : 1000 ≤ m)
    (hlo : 1.0471975 < m * j - π * m ^ 2)
    (hhi : m * j - π * m ^ 2 < 1.0471976)
    (hge : π / 3 - 279 / (1000 * m ^ 2) ≤ m * j - π * m ^ 2) :
    π ≤ j * arctan (1 / m) := by
  set δ := m * j - π * m ^ 2
  have hm0 : 0 < m := by linarith
  have hm2 : 1000000 ≤ m ^ 2 := by nlinarith only [hm]
  have hm4 : 1000000 * m ^ 2 ≤ m ^ 4 := by
    have : 0 ≤ (m ^ 2 - 1000000) * m ^ 2 := mul_nonneg (by linarith) (sq_nonneg m)
    linarith
  have hm6 : 1000000 * m ^ 4 ≤ m ^ 6 := by
    have : 0 ≤ (m ^ 2 - 1000000) * m ^ 4 := mul_nonneg (by linarith) (by positivity)
    linarith
  have hj_eq : j = π * m + δ / m := by
    dsimp only [δ]; field_simp; ring
  have hj_pos : 0 < j := by
    rw [hj_eq]; have := pi_gt_three; positivity
  have ha := atan_lower7 (x := 1 / m) (by positivity) (by rw [div_lt_one hm0]; linarith)
  have hmul : j * (1 / m - (1 / m) ^ 3 / 3 + (1 / m) ^ 5 / 5 - (1 / m) ^ 7 / 7) ≤
      j * arctan (1 / m) := mul_le_mul_of_nonneg_left ha hj_pos.le
  suffices h0 : 0 ≤ j * (1 / m - (1 / m) ^ 3 / 3 + (1 / m) ^ 5 / 5 - (1 / m) ^ 7 / 7) - π by
    linarith only [hmul, h0]
  have hident : j * (1 / m - (1 / m) ^ 3 / 3 + (1 / m) ^ 5 / 5 - (1 / m) ^ 7 / 7) - π =
      ((δ - π / 3) * m ^ 6 + (π / 5 - δ / 3) * m ^ 4 + (δ / 5 - π / 7) * m ^ 2 - δ / 7) / m ^ 8 := by
    rw [hj_eq]; field_simp; ring
  rw [hident]
  apply div_nonneg _ (by positivity)
  have hpi_lo : (3.14159265 : ℝ) < π := by linarith [pi_gt_d20]
  have hpi_hi : π < (3.14159266 : ℝ) := by linarith [pi_lt_d20]
  have hterm1 : -(279 / 1000 : ℝ) * m ^ 4 ≤ (δ - π / 3) * m ^ 6 := by
    have hmul' : (π / 3 - 279 / (1000 * m ^ 2)) * m ^ 6 ≤ δ * m ^ 6 :=
      mul_le_mul_of_nonneg_right hge (by positivity)
    have hclear : (279 / (1000 * m ^ 2)) * m ^ 6 = (279 / 1000 : ℝ) * m ^ 4 := by
      field_simp
    nlinarith only [hmul', hclear]
  have hterm2 : (2792 / 10000 : ℝ) * m ^ 4 ≤ (π / 5 - δ / 3) * m ^ 4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hpi_lo, hhi]
  have hterm3 : (-1 : ℝ) * m ^ 2 ≤ (δ / 5 - π / 7) * m ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hlo, hpi_hi]
  have hterm4 : -(1 : ℝ) ≤ -(δ / 7) := by linarith only [hhi]
  have hrem : m ^ 2 + 1 ≤ (2 / 10000 : ℝ) * m ^ 4 := by
    have : 2 * m ^ 2 ≤ (2 / 10000 : ℝ) * m ^ 4 := by nlinarith only [hm4]
    nlinarith only [hm2, this]
  nlinarith only [hterm1, hterm2, hterm3, hterm4, hrem]

private theorem lower_region_fails {m j : ℝ} (hm : 1000 ≤ m)
    (hlo : 1.0471975 < m * j - π * m ^ 2)
    (hhi : m * j - π * m ^ 2 < 1.0471976)
    (hle : m * j - π * m ^ 2 ≤ π / 3 - 280 / (1000 * m ^ 2)) :
    j * arctan (1 / m) < π := by
  set δ := m * j - π * m ^ 2
  have hm0 : 0 < m := by linarith
  have hm2 : 1000000 ≤ m ^ 2 := by nlinarith only [hm]
  have hm4 : 1000000 * m ^ 2 ≤ m ^ 4 := by
    have : 0 ≤ (m ^ 2 - 1000000) * m ^ 2 := mul_nonneg (by linarith) (sq_nonneg m)
    linarith
  have hj_eq : j = π * m + δ / m := by
    dsimp only [δ]; field_simp; ring
  have hj_pos : 0 < j := by
    rw [hj_eq]; have := pi_gt_three; positivity
  have ha := atan_upper5 (x := 1 / m) (by positivity) (by rw [div_lt_one hm0]; linarith)
  have hmul : j * arctan (1 / m) ≤ j * (1 / m - (1 / m) ^ 3 / 3 + (1 / m) ^ 5 / 5) :=
    mul_le_mul_of_nonneg_left ha hj_pos.le
  suffices h0 : j * (1 / m - (1 / m) ^ 3 / 3 + (1 / m) ^ 5 / 5) - π < 0 by
    linarith only [hmul, h0]
  have hident : j * (1 / m - (1 / m) ^ 3 / 3 + (1 / m) ^ 5 / 5) - π =
      ((δ - π / 3) * m ^ 4 + (π / 5 - δ / 3) * m ^ 2 + δ / 5) / m ^ 6 := by
    rw [hj_eq]; field_simp; ring
  rw [hident]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hpi_hi : π < (3.14159266 : ℝ) := by linarith [pi_lt_d20]
  have hterm1 : (δ - π / 3) * m ^ 4 ≤ -(280 / 1000 : ℝ) * m ^ 2 := by
    have hmul' : δ * m ^ 4 ≤ (π / 3 - 280 / (1000 * m ^ 2)) * m ^ 4 :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have hclear : (280 / (1000 * m ^ 2)) * m ^ 4 = (280 / 1000 : ℝ) * m ^ 2 := by
      field_simp
    nlinarith only [hmul', hclear]
  have hterm2 : (π / 5 - δ / 3) * m ^ 2 ≤ (2793 / 10000 : ℝ) * m ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hpi_hi, hlo]
  have hterm3 : δ / 5 < (1 : ℝ) := by linarith only [hhi]
  have hgap : (1 : ℝ) < (7 / 10000 : ℝ) * m ^ 2 := by nlinarith only [hm2]
  nlinarith only [hterm1, hterm2, hterm3, hgap]

/-- Pure `arctan`-free Diophantine exclusion on the lower half `(1.0471975, π / 3 - 280 / (1000 * m^2)]`,
where `j * arctan (1 / m) < π` holds unconditionally. -/
def H1 : Prop :=
  ∀ n : ℕ, 511 ≤ n → let m : ℤ := 10 ^ n; let j := ⌊π * (m : ℝ)⌋ + 1;
    1.0471975 < (m : ℝ) * (j : ℝ) - π * (m : ℝ) ^ 2 →
    π / 3 - 280 / (1000 * (m : ℝ) ^ 2) < (m : ℝ) * (j : ℝ) - π * (m : ℝ) ^ 2

/-- Ultra-narrow transition strip of width `1 / (1000 * 10^(2n))` straddling the exact threshold. -/
def H2 : Prop :=
  ∀ n : ℕ, 511 ≤ n → let m : ℤ := 10 ^ n; let j := ⌊π * (m : ℝ)⌋ + 1;
    π / 3 - 280 / (1000 * (m : ℝ) ^ 2) < (m : ℝ) * (j : ℝ) - π * (m : ℝ) ^ 2 →
    (m : ℝ) * (j : ℝ) - π * (m : ℝ) ^ 2 < π / 3 - 279 / (1000 * (m : ℝ) ^ 2) →
    π ≤ (j : ℝ) * arctan (1 / (m : ℝ))

theorem main : H1 → H2 → OMA.R_OeisA11545_conjecture2_R1.H2 := by
  intro hLow hStrip n hn
  dsimp only
  intro hlo hhi
  set m : ℤ := 10 ^ n
  set j : ℤ := ⌊π * (m : ℝ)⌋ + 1
  have hm : (1000 : ℝ) ≤ (m : ℝ) := by
    have hpow : (10 : ℝ) ^ 3 ≤ (10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hcast : ((m : ℤ) : ℝ) = (10 : ℝ) ^ n := by dsimp only [m]; push_cast; rfl
    rw [hcast]
    norm_num at hpow ⊢
    exact hpow
  by_cases hge : π / 3 - 279 / (1000 * (m : ℝ) ^ 2) ≤ (m : ℝ) * (j : ℝ) - π * (m : ℝ) ^ 2
  · exact upper_region_ok hm hlo hhi hge
  · push Not at hge
    have hgt : π / 3 - 280 / (1000 * (m : ℝ) ^ 2) < (m : ℝ) * (j : ℝ) - π * (m : ℝ) ^ 2 :=
      hLow n hn hlo
    exact hStrip n hn hgt hge

/-- Equivalence showing that `H1` is necessary (as `lower_region_fails` refutes the conclusion on
the lower half) whenever `H2` holds. -/
theorem H1_of_target : OMA.R_OeisA11545_conjecture2_R1.H2 → H1 := by
  intro hTarget n hn
  dsimp only
  intro hlo
  set m : ℤ := 10 ^ n
  set j : ℤ := ⌊π * (m : ℝ)⌋ + 1
  have hm : (1000 : ℝ) ≤ (m : ℝ) := by
    have hpow : (10 : ℝ) ^ 3 ≤ (10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hcast : ((m : ℤ) : ℝ) = (10 : ℝ) ^ n := by dsimp only [m]; push_cast; rfl
    rw [hcast]
    norm_num at hpow ⊢
    exact hpow
  by_contra hle
  simp only [not_lt] at hle
  have hpi_hi : π < (3.14159266 : ℝ) := by linarith [pi_lt_d20]
  have hhi : (m : ℝ) * (j : ℝ) - π * (m : ℝ) ^ 2 < 1.0471976 := by
    have hpos : (0 : ℝ) < 280 / (1000 * (m : ℝ) ^ 2) := by positivity
    linarith only [hle, hpi_hi, hpos]
  have hge := hTarget n hn hlo hhi
  have hlt := lower_region_fails hm hlo hhi hle
  linarith only [hge, hlt]

end OMA.R_OeisA11545_conjecture2_R1_H2_R1

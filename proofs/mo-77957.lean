import OMAStatements.S_mo_77957

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Counterexample77957

/-! ### Part 1: Piecewise linear base ramp `psi` -/

noncomputable def psi (y : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (Int.floor y : ℝ) + max 0 (y - (Int.floor y : ℝ) - 1 / 4)

lemma psi_add_int (y : ℝ) (m : ℤ) :
    psi (y + (m : ℝ)) = psi y + (3 / 4 : ℝ) * (m : ℝ) := by
  unfold psi
  rw [Int.floor_add_intCast]
  push_cast
  ring_nf

lemma psi_add_one (y : ℝ) : psi (y + 1) = psi y + 3 / 4 := by
  simpa using psi_add_int y 1

lemma psi_int (m : ℤ) : psi (m : ℝ) = (3 / 4 : ℝ) * (m : ℝ) := by
  unfold psi
  rw [Int.floor_intCast]
  have : max (0 : ℝ) ((m : ℝ) - (m : ℝ) - 1 / 4) = 0 := max_eq_left (by linarith)
  rw [this, add_zero]

lemma psi_eq_on_flat (m : ℤ) {y : ℝ} (hlo : (m : ℝ) ≤ y) (hhi : y ≤ (m : ℝ) + 1 / 4) :
    psi y = (3 / 4 : ℝ) * (m : ℝ) := by
  have hfl : Int.floor y = m := Int.floor_eq_iff.mpr ⟨hlo, by linarith⟩
  unfold psi
  rw [hfl]
  have : max (0 : ℝ) (y - (m : ℝ) - 1 / 4) = 0 := max_eq_left (by linarith)
  rw [this, add_zero]

lemma psi_diff_bounds_same_floor {y₁ y₂ : ℝ} (hle : y₁ ≤ y₂)
    (hfl : Int.floor y₁ = Int.floor y₂) :
    0 ≤ psi y₂ - psi y₁ ∧ psi y₂ - psi y₁ ≤ y₂ - y₁ := by
  unfold psi
  rw [← hfl]
  rcases le_total (y₁ - (Int.floor y₁ : ℝ) - 1 / 4) 0 with h1 | h1 <;>
  rcases le_total (y₂ - (Int.floor y₁ : ℝ) - 1 / 4) 0 with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2]; constructor <;> linarith
  · rw [max_eq_left h1, max_eq_right h2]; constructor <;> linarith
  · rw [max_eq_right h1, max_eq_left h2]; constructor <;> linarith
  · rw [max_eq_right h1, max_eq_right h2]; constructor <;> linarith

lemma psi_diff_bounds_to_ceil (y : ℝ) :
    0 ≤ psi ((Int.floor y : ℝ) + 1) - psi y ∧
    psi ((Int.floor y : ℝ) + 1) - psi y ≤ ((Int.floor y : ℝ) + 1) - y := by
  have hlo : (Int.floor y : ℝ) ≤ y := Int.floor_le y
  have hhi : y < (Int.floor y : ℝ) + 1 := Int.lt_floor_add_one y
  have hceil : psi ((Int.floor y : ℝ) + 1) = (3 / 4 : ℝ) * ((Int.floor y : ℝ) + 1) := by
    have := psi_int (Int.floor y + 1)
    push_cast at this
    exact this
  rw [hceil]
  unfold psi
  rcases le_total (y - (Int.floor y : ℝ) - 1 / 4) 0 with h | h
  · rw [max_eq_left h]; constructor <;> linarith
  · rw [max_eq_right h]; constructor <;> linarith

lemma psi_diff_bounds {y₁ y₂ : ℝ} (hle : y₁ ≤ y₂) :
    0 ≤ psi y₂ - psi y₁ ∧ psi y₂ - psi y₁ ≤ y₂ - y₁ := by
  have hfl_le : Int.floor y₁ ≤ Int.floor y₂ := Int.floor_mono hle
  rcases eq_or_lt_of_le hfl_le with hfl_eq | hfl_lt
  · exact psi_diff_bounds_same_floor hle hfl_eq
  · have hm : Int.floor y₁ + 1 ≤ Int.floor y₂ := by omega
    have hm_r : (Int.floor y₁ : ℝ) + 1 ≤ (Int.floor y₂ : ℝ) := by exact_mod_cast hm
    have h1 := psi_diff_bounds_to_ceil y₁
    have h2 : psi (Int.floor y₂ : ℝ) - psi ((Int.floor y₁ : ℝ) + 1) =
        (3 / 4 : ℝ) * ((Int.floor y₂ : ℝ) - ((Int.floor y₁ : ℝ) + 1)) := by
      have ha := psi_int (Int.floor y₂)
      have hb := psi_int (Int.floor y₁ + 1)
      push_cast at hb
      linarith
    have h3 := psi_diff_bounds_same_floor (Int.floor_le y₂) (by rw [Int.floor_intCast])
    constructor <;> linarith

lemma psi_lip (y₁ y₂ : ℝ) : |psi y₂ - psi y₁| ≤ |y₂ - y₁| := by
  rcases le_total y₁ y₂ with h | h
  · obtain ⟨h0, h1⟩ := psi_diff_bounds h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1
  · obtain ⟨h0, h1⟩ := psi_diff_bounds h
    rw [abs_sub_comm, abs_sub_comm y₂ y₁, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

lemma continuous_psi : Continuous psi := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ ?_).continuous
  simpa [Real.dist_eq, abs_sub_comm] using psi_lip y₂ y₁

lemma psi_sub_linear_bounds (y : ℝ) :
    -(3 / 16 : ℝ) ≤ psi y - (3 / 4 : ℝ) * y ∧ psi y - (3 / 4 : ℝ) * y ≤ 0 := by
  have hlo : (Int.floor y : ℝ) ≤ y := Int.floor_le y
  have hhi : y < (Int.floor y : ℝ) + 1 := Int.lt_floor_add_one y
  unfold psi
  rcases le_total (y - (Int.floor y : ℝ) - 1 / 4) 0 with h | h
  · rw [max_eq_left h]; constructor <;> linarith
  · rw [max_eq_right h]; constructor <;> linarith

lemma psi_deficit_right (y₀ : ℝ) {z : ℝ} (hz2 : z ≤ 2) :
    z - (psi (y₀ + z) - psi y₀) ≤ 1 / 2 := by
  have h2 := psi_diff_bounds (by linarith : y₀ + z ≤ y₀ + 2)
  have hshift := psi_add_int y₀ 2
  push_cast at hshift
  linarith

lemma psi_deficit_left (y₀ : ℝ) {z : ℝ} (hz2 : z ≤ 2) :
    z - (psi y₀ - psi (y₀ - z)) ≤ 1 / 2 := by
  have h2 := psi_diff_bounds (by linarith : y₀ - 2 ≤ y₀ - z)
  have hshift := psi_add_int (y₀ - 2) 2
  push_cast at hshift
  have hsub : y₀ - 2 + 2 = y₀ := by ring
  rw [hsub] at hshift
  linarith

/-! ### Part 2: Scale parameters `delta`, `sigma`, `eta` and layer maps `stepF` -/

noncomputable def delta (k : ℕ) : ℝ := ((4 : ℝ) ^ (4 * k ^ 2))⁻¹

def sigma (k : ℕ) : ℝ := if Even k then 1 else -1

noncomputable def eta (j : ℕ) : ℝ := ((2 : ℝ) ^ (3 * j + 6))⁻¹ * delta j

noncomputable def stepF (k : ℕ) (s x : ℝ) : ℝ :=
  delta k * psi ((sigma k * x - s) / delta k) + s

lemma delta_pos (k : ℕ) : 0 < delta k := by
  unfold delta; positivity

lemma delta_le_one (k : ℕ) : delta k ≤ 1 := by
  unfold delta
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma delta_antitone {j k : ℕ} (h : j ≤ k) : delta k ≤ delta j := by
  unfold delta
  refine inv_anti₀ (by positivity) ?_
  refine pow_le_pow_right₀ (by norm_num) ?_
  nlinarith

lemma delta_le_pow4_inv (k : ℕ) : delta k ≤ ((4 : ℝ) ^ k)⁻¹ := by
  unfold delta
  refine inv_anti₀ (by positivity) ?_
  refine pow_le_pow_right₀ (by norm_num) ?_
  cases k with
  | zero => norm_num
  | succ m => nlinarith

lemma tendsto_delta : Tendsto delta atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (delta_pos k).le) delta_le_pow4_inv ?_
  have h : (fun k : ℕ ↦ ((4 : ℝ) ^ k)⁻¹) = fun k : ℕ ↦ ((1 / 4 : ℝ) ^ k) := by
    ext k; rw [one_div, inv_pow]
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma eta_pos (j : ℕ) : 0 < eta j := by
  unfold eta; have := delta_pos j; positivity

lemma eta_le_eighth_delta (j : ℕ) : eta j ≤ delta j / 8 := by
  unfold eta
  have hd := delta_pos j
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * j + 6) := by
    have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [this]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv : ((2 : ℝ) ^ (3 * j + 6))⁻¹ ≤ 1 / 8 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hpow
  nlinarith

lemma eta_antitone {j k : ℕ} (h : j ≤ k) : eta k ≤ eta j := by
  unfold eta
  refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
    (delta_antitone h) (delta_pos k).le (by positivity)

lemma two_mul_delta_succ_lt_eta (m : ℕ) : 2 * delta (m + 1) < eta m := by
  unfold eta delta
  have h4eq : ∀ n : ℕ, (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := fun n ↦ by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  rw [h4eq, h4eq]
  have h1 : (2 : ℝ) * ((2 : ℝ) ^ (2 * (4 * (m + 1) ^ 2)))⁻¹ =
      ((2 : ℝ) ^ (8 * (m + 1) ^ 2 - 1))⁻¹ := by
    have hsq : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have heq : 2 * (4 * (m + 1) ^ 2) = (8 * (m + 1) ^ 2 - 1) + 1 := by omega
    rw [heq, pow_succ, mul_inv]
    field_simp
  have h2 : ((2 : ℝ) ^ (3 * m + 6))⁻¹ * ((2 : ℝ) ^ (2 * (4 * m ^ 2)))⁻¹ =
      ((2 : ℝ) ^ (8 * m ^ 2 + 3 * m + 6))⁻¹ := by
    rw [← mul_inv, ← pow_add]
    congr 2; ring
  rw [h1, h2]
  refine inv_strictAnti₀ (by positivity) ?_
  refine pow_lt_pow_right₀ (by norm_num) ?_
  have hexp : 8 * m ^ 2 + 3 * m + 6 < 8 * (m + 1) ^ 2 - 1 := by
    have h1' : 8 * (m + 1) ^ 2 = 8 * m ^ 2 + 16 * m + 8 := by ring
    omega
  exact hexp

lemma two_mul_delta_lt_eta {j k : ℕ} (h : j < k) : 2 * delta k < eta j := by
  have hk : k = (k - 1) + 1 := by omega
  have hlt := two_mul_delta_succ_lt_eta (k - 1)
  rw [← hk] at hlt
  exact lt_of_lt_of_le hlt (eta_antitone (by omega))

lemma abs_sigma (k : ℕ) : |sigma k| = 1 := by
  unfold sigma
  split_ifs <;> norm_num

lemma sigma_sq (k : ℕ) : sigma k ^ 2 = 1 := by
  unfold sigma
  split_ifs <;> norm_num

lemma continuous_stepF (k : ℕ) : Continuous (Function.uncurry (stepF k)) := by
  unfold Function.uncurry stepF
  have hlin : Continuous (fun p : ℝ × ℝ ↦ (sigma k * p.2 - p.1) / delta k) :=
    ((continuous_const.mul continuous_snd).sub continuous_fst).div_const _
  exact (continuous_const.mul (continuous_psi.comp hlin)).add continuous_fst

lemma stepF_mono_lip_s (k : ℕ) (x : ℝ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    0 ≤ stepF k s₂ x - stepF k s₁ x ∧ stepF k s₂ x - stepF k s₁ x ≤ s₂ - s₁ := by
  have hd := delta_pos k
  have hy : (sigma k * x - s₂) / delta k ≤ (sigma k * x - s₁) / delta k := by
    refine div_le_div_of_nonneg_right (by linarith) hd.le
  obtain ⟨h0, h1⟩ := psi_diff_bounds hy
  have hmul : delta k * (psi ((sigma k * x - s₁) / delta k) - psi ((sigma k * x - s₂) / delta k)) ≤
      s₂ - s₁ := by
    calc
      delta k * (psi ((sigma k * x - s₁) / delta k) - psi ((sigma k * x - s₂) / delta k))
          ≤ delta k * ((sigma k * x - s₁) / delta k - (sigma k * x - s₂) / delta k) :=
        mul_le_mul_of_nonneg_left h1 hd.le
      _ = s₂ - s₁ := by field_simp [hd.ne']; ring
  have hnn : 0 ≤ delta k * (psi ((sigma k * x - s₁) / delta k) - psi ((sigma k * x - s₂) / delta k)) :=
    mul_nonneg hd.le h0
  unfold stepF
  constructor <;> linarith

lemma stepF_lip_s (k : ℕ) (x s₁ s₂ : ℝ) :
    |stepF k s₂ x - stepF k s₁ x| ≤ |s₂ - s₁| := by
  rcases le_total s₁ s₂ with h | h
  · obtain ⟨h0, h1⟩ := stepF_mono_lip_s k x h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1
  · obtain ⟨h0, h1⟩ := stepF_mono_lip_s k x h
    rw [abs_sub_comm, abs_sub_comm s₂ s₁, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

lemma stepF_lip_x (k : ℕ) {f : ℝ → ℝ} (hf : ∀ x₁ x₂, |f x₂ - f x₁| ≤ |x₂ - x₁|) (x₁ x₂ : ℝ) :
    |stepF k (f x₂) x₂ - stepF k (f x₁) x₁| ≤ |x₂ - x₁| := by
  have hd := delta_pos k
  have hds := hf x₁ x₂
  have hds_lo : -|x₂ - x₁| ≤ f x₂ - f x₁ := neg_le_of_abs_le hds
  have hds_hi : f x₂ - f x₁ ≤ |x₂ - x₁| := le_of_abs_le hds
  have hsig_lo : -|x₂ - x₁| ≤ sigma k * (x₂ - x₁) := by
    have : |sigma k * (x₂ - x₁)| = |x₂ - x₁| := by rw [abs_mul, abs_sigma, one_mul]
    linarith [neg_abs_le (sigma k * (x₂ - x₁))]
  have hsig_hi : sigma k * (x₂ - x₁) ≤ |x₂ - x₁| := by
    have : |sigma k * (x₂ - x₁)| = |x₂ - x₁| := by rw [abs_mul, abs_sigma, one_mul]
    linarith [le_abs_self (sigma k * (x₂ - x₁))]
  set u₁ : ℝ := (sigma k * x₁ - f x₁) / delta k
  set u₂ : ℝ := (sigma k * x₂ - f x₂) / delta k
  have hdu : delta k * (u₂ - u₁) = sigma k * (x₂ - x₁) - (f x₂ - f x₁) := by
    dsimp only [u₁, u₂]; field_simp [hd.ne']; ring
  have hdiff_eq : stepF k (f x₂) x₂ - stepF k (f x₁) x₁ =
      delta k * (psi u₂ - psi u₁) + (f x₂ - f x₁) := by
    unfold stepF; dsimp only [u₁, u₂]; ring
  rw [hdiff_eq, abs_le]
  rcases le_total u₁ u₂ with hu | hu
  · obtain ⟨h0, h1⟩ := psi_diff_bounds hu
    have hlo : 0 ≤ delta k * (psi u₂ - psi u₁) := mul_nonneg hd.le h0
    have hhi : delta k * (psi u₂ - psi u₁) ≤ delta k * (u₂ - u₁) :=
      mul_le_mul_of_nonneg_left h1 hd.le
    constructor <;> linarith
  · obtain ⟨h0, h1⟩ := psi_diff_bounds hu
    have hhi : delta k * (psi u₂ - psi u₁) ≤ 0 := by
      have := mul_nonneg hd.le h0; linarith
    have hlo : delta k * (u₂ - u₁) ≤ delta k * (psi u₂ - psi u₁) := by
      have := mul_le_mul_of_nonneg_left h1 hd.le; linarith
    constructor <;> linarith

lemma stepF_add_mul_delta (k : ℕ) (s x : ℝ) (M : ℤ) :
    stepF k (s + (M : ℝ) * delta k) x = stepF k s x + (M : ℝ) * delta k / 4 := by
  have hd := delta_pos k
  unfold stepF
  have harg : (sigma k * x - (s + (M : ℝ) * delta k)) / delta k =
      (sigma k * x - s) / delta k + ((-M : ℤ) : ℝ) := by
    push_cast; field_simp [hd.ne']; ring
  rw [harg, psi_add_int]
  push_cast
  ring

lemma stepF_add_pow4 (k m : ℕ) (s x : ℝ) :
    stepF k (s + (4 : ℝ) ^ (m + 1)) x = stepF k s x + (4 : ℝ) ^ m := by
  let M : ℤ := ((4 : ℕ) ^ (m + 1 + 4 * k ^ 2) : ℕ)
  have hM : (M : ℝ) * delta k = (4 : ℝ) ^ (m + 1) := by
    dsimp only [M]; unfold delta
    push_cast
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  rw [← hM, stepF_add_mul_delta, hM, pow_succ]
  ring

lemma stepF_decomp (k : ℕ) (s x : ℝ) :
    stepF k s x = (1 / 4 : ℝ) * s + (3 / 4 : ℝ) * sigma k * x +
      delta k * (psi ((sigma k * x - s) / delta k) - (3 / 4 : ℝ) * ((sigma k * x - s) / delta k)) := by
  have hd := delta_pos k
  unfold stepF
  field_simp [hd.ne']
  ring

lemma stepF_contraction (k : ℕ) (s₁ s₂ x : ℝ) :
    |stepF k s₂ x - stepF k s₁ x| ≤ (1 / 4 : ℝ) * |s₂ - s₁| + (3 / 16 : ℝ) * delta k := by
  have hd := delta_pos k
  rw [stepF_decomp k s₂ x, stepF_decomp k s₁ x]
  set r₁ := psi ((sigma k * x - s₁) / delta k) - (3 / 4 : ℝ) * ((sigma k * x - s₁) / delta k)
  set r₂ := psi ((sigma k * x - s₂) / delta k) - (3 / 4 : ℝ) * ((sigma k * x - s₂) / delta k)
  have hr1 : -(3 / 16 : ℝ) ≤ r₁ ∧ r₁ ≤ 0 := psi_sub_linear_bounds ((sigma k * x - s₁) / delta k)
  have hr2 : -(3 / 16 : ℝ) ≤ r₂ ∧ r₂ ≤ 0 := psi_sub_linear_bounds ((sigma k * x - s₂) / delta k)
  have hrdiff : |r₂ - r₁| ≤ 3 / 16 := by
    rw [abs_le]; constructor <;> linarith
  have heq : ((1 / 4 : ℝ) * s₂ + (3 / 4 : ℝ) * sigma k * x + delta k * r₂) -
      ((1 / 4 : ℝ) * s₁ + (3 / 4 : ℝ) * sigma k * x + delta k * r₁) =
      (1 / 4 : ℝ) * (s₂ - s₁) + delta k * (r₂ - r₁) := by ring
  rw [heq]
  calc
    |(1 / 4 : ℝ) * (s₂ - s₁) + delta k * (r₂ - r₁)|
        ≤ |(1 / 4 : ℝ) * (s₂ - s₁)| + |delta k * (r₂ - r₁)| := abs_add_le _ _
    _ = (1 / 4 : ℝ) * |s₂ - s₁| + delta k * |r₂ - r₁| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_of_pos hd]
    _ ≤ (1 / 4 : ℝ) * |s₂ - s₁| + (3 / 16 : ℝ) * delta k := by nlinarith

lemma stepF_four_mul_sub (k : ℕ) (s x : ℝ) :
    |stepF k (4 * s) x - s| ≤ (3 / 4 : ℝ) * |x| + (3 / 16 : ℝ) * delta k := by
  have hd := delta_pos k
  rw [stepF_decomp k (4 * s) x]
  set r := psi ((sigma k * x - 4 * s) / delta k) - (3 / 4 : ℝ) * ((sigma k * x - 4 * s) / delta k)
  have hr : -(3 / 16 : ℝ) ≤ r ∧ r ≤ 0 := psi_sub_linear_bounds ((sigma k * x - 4 * s) / delta k)
  have hrabs : |r| ≤ 3 / 16 := by rw [abs_le]; constructor <;> linarith
  have heq : (1 / 4 : ℝ) * (4 * s) + (3 / 4 : ℝ) * sigma k * x + delta k * r - s =
      (3 / 4 : ℝ) * sigma k * x + delta k * r := by ring
  rw [heq]
  calc
    |(3 / 4 : ℝ) * sigma k * x + delta k * r|
        ≤ |(3 / 4 : ℝ) * sigma k * x| + |delta k * r| := abs_add_le _ _
    _ = (3 / 4 : ℝ) * |x| + delta k * |r| := by
      rw [mul_assoc, abs_mul, abs_mul, abs_mul, abs_sigma, one_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), abs_of_pos hd]
    _ ≤ (3 / 4 : ℝ) * |x| + (3 / 16 : ℝ) * delta k := by nlinarith

/-! ### Part 3: Finite compositions `compF`, approximants `approxT`, and limits `T` -/

noncomputable def compF : ℕ → ℕ → ℝ → ℝ → ℝ
  | _, 0, s, _ => s
  | k, d + 1, s, x => stepF k (compF (k + 1) d s x) x

lemma compF_add (k d₁ d₂ : ℕ) (s x : ℝ) :
    compF k (d₁ + d₂) s x = compF k d₁ (compF (k + d₁) d₂ s x) x := by
  induction d₁ generalizing k with
  | zero => simp [compF]
  | succ d₁ ih =>
    have h1 : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
    have h2 : k + (d₁ + 1) = (k + 1) + d₁ := by omega
    rw [h1, compF, compF, ih (k + 1), h2]

lemma compF_succ_right (k d : ℕ) (s x : ℝ) :
    compF k (d + 1) s x = compF k d (stepF (k + d) s x) x := by
  simpa [compF] using compF_add k d 1 s x

lemma continuous_compF (k d : ℕ) : Continuous (Function.uncurry (compF k d)) := by
  induction d generalizing k with
  | zero => exact continuous_fst
  | succ d ih =>
    have hstep := continuous_stepF k
    have hpair : Continuous (fun p : ℝ × ℝ ↦ (compF (k + 1) d p.1 p.2, p.2)) :=
      (ih (k + 1)).prodMk continuous_snd
    change Continuous ((Function.uncurry (stepF k)) ∘ fun p : ℝ × ℝ ↦ (compF (k + 1) d p.1 p.2, p.2))
    exact hstep.comp hpair

lemma compF_mono_lip_s (k d : ℕ) (x : ℝ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    0 ≤ compF k d s₂ x - compF k d s₁ x ∧ compF k d s₂ x - compF k d s₁ x ≤ s₂ - s₁ := by
  induction d generalizing k with
  | zero => simp only [compF]; constructor <;> linarith
  | succ d ih =>
    obtain ⟨h0, h1⟩ := ih (k + 1)
    obtain ⟨g0, g1⟩ := stepF_mono_lip_s k x (by linarith : compF (k + 1) d s₁ x ≤ compF (k + 1) d s₂ x)
    simp only [compF]
    constructor <;> linarith

lemma compF_lip_s (k d : ℕ) (x s₁ s₂ : ℝ) :
    |compF k d s₂ x - compF k d s₁ x| ≤ |s₂ - s₁| := by
  rcases le_total s₁ s₂ with h | h
  · obtain ⟨h0, h1⟩ := compF_mono_lip_s k d x h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1
  · obtain ⟨h0, h1⟩ := compF_mono_lip_s k d x h
    rw [abs_sub_comm, abs_sub_comm s₂ s₁, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

lemma compF_lip_x (k d : ℕ) (c x₁ x₂ : ℝ) :
    |compF k d c x₂ - compF k d c x₁| ≤ |x₂ - x₁| := by
  induction d generalizing k x₁ x₂ with
  | zero => simp [compF]
  | succ d ih =>
    exact stepF_lip_x k (f := fun x ↦ compF (k + 1) d c x) (fun a b ↦ ih (k + 1) a b) x₁ x₂

lemma compF_add_pow4 (k d : ℕ) (s x : ℝ) :
    compF k d (s + (4 : ℝ) ^ (k + d)) x = compF k d s x + (4 : ℝ) ^ k := by
  induction d generalizing k with
  | zero => simp [compF]
  | succ d ih =>
    have h1 : k + (d + 1) = (k + 1) + d := by omega
    rw [compF, h1, ih (k + 1), stepF_add_pow4 k k]
    rfl

lemma compF_contraction (k d : ℕ) (s₁ s₂ x : ℝ) :
    |compF k d s₂ x - compF k d s₁ x| ≤ ((4 : ℝ) ^ d)⁻¹ * |s₂ - s₁| + (1 / 4 : ℝ) * delta k := by
  induction d generalizing k with
  | zero =>
    simp only [compF, pow_zero, inv_one, one_mul]
    linarith [delta_pos k]
  | succ d ih =>
    simp only [compF]
    have hstep := stepF_contraction k (compF (k + 1) d s₁ x) (compF (k + 1) d s₂ x) x
    have hind := ih (k + 1)
    have hdel : delta (k + 1) ≤ delta k := delta_antitone (Nat.le_succ k)
    have hpow : (1 / 4 : ℝ) * ((4 : ℝ) ^ d)⁻¹ = ((4 : ℝ) ^ (d + 1))⁻¹ := by
      rw [pow_succ', mul_inv, one_div]
    calc
      |stepF k (compF (k + 1) d s₂ x) x - stepF k (compF (k + 1) d s₁ x) x|
          ≤ (1 / 4 : ℝ) * |compF (k + 1) d s₂ x - compF (k + 1) d s₁ x| + (3 / 16 : ℝ) * delta k :=
        hstep
      _ ≤ (1 / 4 : ℝ) * (((4 : ℝ) ^ d)⁻¹ * |s₂ - s₁| + (1 / 4 : ℝ) * delta (k + 1)) +
            (3 / 16 : ℝ) * delta k := by linarith
      _ ≤ ((4 : ℝ) ^ (d + 1))⁻¹ * |s₂ - s₁| + (1 / 4 : ℝ) * delta k := by
        rw [← hpow]; linarith

noncomputable def approxT (k n : ℕ) (t x : ℝ) : ℝ :=
  compF k n ((4 : ℝ) ^ (k + n) * t) x

lemma approxT_step (k n : ℕ) (t x : ℝ) :
    approxT k (n + 1) t x = stepF k (approxT (k + 1) n t x) x := by
  unfold approxT
  have h : k + (n + 1) = (k + 1) + n := by omega
  rw [compF, h]

lemma approxT_diff_le (k n : ℕ) (t x : ℝ) :
    |approxT k (n + 1) t x - approxT k n t x| ≤ (|x| + 1) * ((1 / 2 : ℝ) ^ n) := by
  unfold approxT
  rw [compF_succ_right]
  have h4 : (4 : ℝ) ^ (k + (n + 1)) * t = 4 * ((4 : ℝ) ^ (k + n) * t) := by
    rw [show k + (n + 1) = (k + n) + 1 by omega, pow_succ']; ring
  rw [h4]
  set s := (4 : ℝ) ^ (k + n) * t
  set n₁ := n / 2
  set n₂ := n - n / 2
  have hn_eq : n = n₁ + n₂ := by omega
  rw [hn_eq, compF_add, compF_add]
  have h1 := compF_lip_s k n₁ x (compF (k + n₁) n₂ s x)
    (compF (k + n₁) n₂ (stepF (k + (n₁ + n₂)) (4 * s) x) x)
  have h2 := compF_contraction (k + n₁) n₂ s (stepF (k + (n₁ + n₂)) (4 * s) x) x
  have h3 := stepF_four_mul_sub (k + (n₁ + n₂)) s x
  have h4n2 : ((4 : ℝ) ^ n₂)⁻¹ ≤ (1 / 2 : ℝ) ^ n := by
    rw [one_div, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    have h42 : (4 : ℝ) ^ n₂ = (2 : ℝ) ^ (2 * n₂) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h42]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdel_n1 : delta (k + n₁) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    have hle := (delta_le_pow4_inv (k + n₁)).trans
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : n₁ ≤ k + n₁)))
    refine hle.trans ?_
    have h42 : (4 : ℝ) ^ n₁ = (2 : ℝ) ^ (2 * n₁) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h42, one_div, inv_pow]
    have h2ge : (2 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ (2 * n₁) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (2 * n₁) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2]
    linarith
  have hdel_le1 : delta (k + (n₁ + n₂)) ≤ 1 := delta_le_one _
  have hstep_le : |stepF (k + (n₁ + n₂)) (4 * s) x - s| ≤ (3 / 4 : ℝ) * |x| + 3 / 16 := by
    linarith
  have hprod : ((4 : ℝ) ^ n₂)⁻¹ * |stepF (k + (n₁ + n₂)) (4 * s) x - s| ≤
      (1 / 2 : ℝ) ^ n * ((3 / 4 : ℝ) * |x| + 3 / 16) := by
    refine mul_le_mul h4n2 hstep_le (abs_nonneg _) (by positivity)
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hlin : (1 / 2 : ℝ) ^ n * ((3 / 4 : ℝ) * |x| + 3 / 16) + (1 / 4 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) ≤
      (|x| + 1) * (1 / 2 : ℝ) ^ n := by
    have hax : 0 ≤ |x| := abs_nonneg x
    nlinarith only [hpow_nn, hax]
  have hlin' : (1 / 2 : ℝ) ^ n * ((3 / 4 : ℝ) * |x| + 3 / 16) + (1 / 4 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) ≤
      (|x| + 1) * (1 / 2 : ℝ) ^ (n₁ + n₂) := by
    rw [← hn_eq]; exact hlin
  linarith

noncomputable def T (k : ℕ) (t x : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ approxT k n t x)

lemma tendsto_approxT (k : ℕ) (t x : ℝ) :
    Tendsto (fun n ↦ approxT k n t x) atTop (𝓝 (T k t x)) := by
  have hcauchy : CauchySeq (fun n ↦ approxT k n t x) := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (|x| + 1) (by norm_num) fun n ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact approxT_diff_le k n t x
  exact hcauchy.tendsto_limUnder

lemma dist_approxT_T_le (k n : ℕ) (t x : ℝ) :
    |approxT k n t x - T k t x| ≤ 2 * (|x| + 1) * ((1 / 2 : ℝ) ^ n) := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) (|x| + 1) (by norm_num)
    (fun m ↦ by rw [Real.dist_eq, abs_sub_comm]; exact approxT_diff_le k m t x)
    (tendsto_approxT k t x) n
  rw [Real.dist_eq] at h
  have hrew : (|x| + 1) * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) = 2 * (|x| + 1) * (1 / 2 : ℝ) ^ n := by
    ring
  linarith

lemma continuous_T (k : ℕ) : Continuous (Function.uncurry (T k)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  let R : ℝ := |x₀| + 1
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc (-R) R
  have hunif : TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ approxT k n p.1 p.2)
      (Function.uncurry (T k)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ 2 * (R + 1) * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * (R + 1))
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn p hp
    have hpx : |p.2| ≤ R := abs_le.mpr ⟨hp.2.1, hp.2.2⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hd := dist_approxT_T_le k n p.1 p.2
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hle : 2 * (|p.2| + 1) * (1 / 2 : ℝ) ^ n ≤ 2 * (R + 1) * (1 / 2 : ℝ) ^ n := by
      nlinarith only [hpx, hpow_nn]
    exact lt_of_le_of_lt (hd.trans hle) hn
  have hcont_on : ContinuousOn (Function.uncurry (T k)) S := by
    refine hunif.continuousOn ((Eventually.of_forall fun n ↦ ?_).frequently)
    have hpair : Continuous (fun p : ℝ × ℝ ↦ ((4 : ℝ) ^ (k + n) * p.1, p.2)) :=
      (continuous_const.mul continuous_fst).prodMk continuous_snd
    exact ((continuous_compF k n).comp hpair).continuousOn
  have hmem : S ∈ 𝓝 (t₀, x₀) := by
    have hIcc : Set.Icc (-R) R ∈ 𝓝 x₀ := by
      refine Icc_mem_nhds ?_ ?_
      · dsimp only [R]; linarith [neg_abs_le x₀]
      · dsimp only [R]; linarith [le_abs_self x₀]
    exact prod_mem_nhds Filter.univ_mem hIcc
  exact hcont_on.continuousAt hmem

lemma T_mono_t (k : ℕ) (x : ℝ) : Monotone (fun t ↦ T k t x) := by
  intro t₁ t₂ ht
  refine le_of_tendsto_of_tendsto (tendsto_approxT k t₁ x) (tendsto_approxT k t₂ x)
    (Eventually.of_forall fun n ↦ ?_)
  unfold approxT
  have hmul : (4 : ℝ) ^ (k + n) * t₁ ≤ (4 : ℝ) ^ (k + n) * t₂ :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  linarith [(compF_mono_lip_s k n x hmul).1]

lemma T_lip_x (k : ℕ) (t x₁ x₂ : ℝ) : |T k t x₂ - T k t x₁| ≤ |x₂ - x₁| := by
  have htend : Tendsto (fun n ↦ |approxT k n t x₂ - approxT k n t x₁|) atTop
      (𝓝 |T k t x₂ - T k t x₁|) :=
    ((tendsto_approxT k t x₂).sub (tendsto_approxT k t x₁)).abs
  refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  exact compF_lip_x k n ((4 : ℝ) ^ (k + n) * t) x₁ x₂

lemma T_rec (k : ℕ) (t x : ℝ) : T k t x = stepF k (T (k + 1) t x) x := by
  have h1 : Tendsto (fun n ↦ approxT k (n + 1) t x) atTop (𝓝 (T k t x)) :=
    (tendsto_approxT k t x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ stepF k (approxT (k + 1) n t x) x) atTop
      (𝓝 (stepF k (T (k + 1) t x) x)) := by
    have hcont : Continuous (fun s ↦ stepF k s x) := by
      change Continuous ((Function.uncurry (stepF k)) ∘ fun s ↦ (s, x))
      exact (continuous_stepF k).comp (continuous_id.prodMk continuous_const)
    exact (hcont.tendsto _).comp (tendsto_approxT (k + 1) t x)
  have heq : (fun n ↦ approxT k (n + 1) t x) = fun n ↦ stepF k (approxT (k + 1) n t x) x := by
    funext n; exact approxT_step k n t x
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma T_eq_compF (k : ℕ) (t x : ℝ) : T 0 t x = compF 0 k (T k t x) x := by
  induction k with
  | zero => simp [compF]
  | succ k ih =>
    rw [ih, T_rec k t x, compF_succ_right, zero_add]

lemma T_add_one (k : ℕ) (t x : ℝ) : T k (t + 1) x = T k t x + (4 : ℝ) ^ k := by
  have h1 := tendsto_approxT k (t + 1) x
  have h2 : Tendsto (fun n ↦ approxT k n t x + (4 : ℝ) ^ k) atTop (𝓝 (T k t x + (4 : ℝ) ^ k)) :=
    (tendsto_approxT k t x).add tendsto_const_nhds
  have heq : ∀ n, approxT k n (t + 1) x = approxT k n t x + (4 : ℝ) ^ k := fun n ↦ by
    unfold approxT
    have : (4 : ℝ) ^ (k + n) * (t + 1) = (4 : ℝ) ^ (k + n) * t + (4 : ℝ) ^ (k + n) := by ring
    rw [this, compF_add_pow4]
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### Part 4: Good sets and oscillation at every `delta k` -/

def Good (j : ℕ) (x₀ : ℝ) : Set ℝ :=
  {t ∈ Ioc 0 1 | ∃ m : ℤ, (m : ℝ) * delta j + eta j < sigma j * x₀ - T (j + 1) t x₀ ∧
    sigma j * x₀ - T (j + 1) t x₀ < (m : ℝ) * delta j + delta j / 4 - eta j}

lemma T_diff_eq_of_good {x₀ t : ℝ} (hgood : ∀ j, t ∈ Good j x₀) (k : ℕ) :
    T 0 t (x₀ + delta k) - T 0 t x₀ = T k t (x₀ + delta k) - T k t x₀ := by
  suffices h : ∀ j ≤ k, T 0 t (x₀ + delta k) - T 0 t x₀ = T j t (x₀ + delta k) - T j t x₀ from
    h k le_rfl
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hjk
    have hlt : j < k := by omega
    have hprev := ih (by omega)
    rw [hprev, T_rec j t (x₀ + delta k), T_rec j t x₀]
    obtain ⟨_, m, hm_lo, hm_hi⟩ := hgood j
    have hsep := two_mul_delta_lt_eta hlt
    have hdj := delta_pos j
    have hdk := delta_pos k
    have hlip := T_lip_x (j + 1) t x₀ (x₀ + delta k)
    have hdx : |x₀ + delta k - x₀| = delta k := by
      rw [add_sub_cancel_left, abs_of_pos hdk]
    rw [hdx] at hlip
    have hsig : |sigma j * (x₀ + delta k) - sigma j * x₀| = delta k := by
      have : sigma j * (x₀ + delta k) - sigma j * x₀ = sigma j * delta k := by ring
      rw [this, abs_mul, abs_sigma, one_mul, abs_of_pos hdk]
    have harg_diff : |(sigma j * (x₀ + delta k) - T (j + 1) t (x₀ + delta k)) -
        (sigma j * x₀ - T (j + 1) t x₀)| ≤ 2 * delta k := by
      have heq : (sigma j * (x₀ + delta k) - T (j + 1) t (x₀ + delta k)) -
          (sigma j * x₀ - T (j + 1) t x₀) =
          (sigma j * (x₀ + delta k) - sigma j * x₀) -
            (T (j + 1) t (x₀ + delta k) - T (j + 1) t x₀) := by ring
      rw [heq]
      calc
        |(sigma j * (x₀ + delta k) - sigma j * x₀) -
            (T (j + 1) t (x₀ + delta k) - T (j + 1) t x₀)|
            ≤ |sigma j * (x₀ + delta k) - sigma j * x₀| +
                |T (j + 1) t (x₀ + delta k) - T (j + 1) t x₀| := abs_sub _ _
        _ ≤ 2 * delta k := by linarith
    have harg0_lo : (m : ℝ) ≤ (sigma j * x₀ - T (j + 1) t x₀) / delta j := by
      rw [le_div_iff₀ hdj]; linarith [eta_pos j]
    have harg0_hi : (sigma j * x₀ - T (j + 1) t x₀) / delta j ≤ (m : ℝ) + 1 / 4 := by
      rw [div_le_iff₀ hdj]; linarith [eta_pos j]
    have harg1_lo : (m : ℝ) ≤ (sigma j * (x₀ + delta k) - T (j + 1) t (x₀ + delta k)) / delta j := by
      rw [le_div_iff₀ hdj]
      have := (abs_le.mp harg_diff).1
      linarith
    have harg1_hi : (sigma j * (x₀ + delta k) - T (j + 1) t (x₀ + delta k)) / delta j ≤
        (m : ℝ) + 1 / 4 := by
      rw [div_le_iff₀ hdj]
      have := (abs_le.mp harg_diff).2
      linarith
    unfold stepF
    rw [psi_eq_on_flat m harg0_lo harg0_hi, psi_eq_on_flat m harg1_lo harg1_hi]
    ring

lemma H_osc_even {x₀ t : ℝ} (hgood : ∀ j, t ∈ Good j x₀) {k : ℕ} (heven : Even k) :
    (1 / 2 : ℝ) ≤ (T 0 t (x₀ + delta k) - T 0 t x₀) / delta k := by
  have hdk := delta_pos k
  rw [T_diff_eq_of_good hgood k, T_rec k t (x₀ + delta k), T_rec k t x₀]
  have hsig : sigma k = 1 := if_pos heven
  have hlip := T_lip_x (k + 1) t x₀ (x₀ + delta k)
  rw [add_sub_cancel_left, abs_of_pos hdk] at hlip
  set Δ := T (k + 1) t (x₀ + delta k) - T (k + 1) t x₀
  set y₀ := (x₀ - T (k + 1) t x₀) / delta k
  set z := (delta k - Δ) / delta k
  have hz2 : z ≤ 2 := by
    rw [div_le_iff₀ hdk]; linarith [(abs_le.mp hlip).1]
  have harg : (x₀ + delta k - T (k + 1) t (x₀ + delta k)) / delta k = y₀ + z := by
    dsimp only [y₀, z, Δ]; field_simp [hdk.ne']; ring
  have hdef := psi_deficit_right y₀ hz2
  unfold stepF
  rw [hsig, one_mul, one_mul, harg]
  have hdiff : (delta k * psi (y₀ + z) + T (k + 1) t (x₀ + delta k)) -
      (delta k * psi y₀ + T (k + 1) t x₀) =
      delta k * (1 - (z - (psi (y₀ + z) - psi y₀))) := by
    have : Δ = delta k - delta k * z := by dsimp only [z]; field_simp [hdk.ne']; ring
    dsimp only [y₀, Δ] at this ⊢
    linarith
  rw [hdiff, mul_div_cancel_left₀ _ hdk.ne']
  linarith

lemma H_osc_odd {x₀ t : ℝ} (hgood : ∀ j, t ∈ Good j x₀) {k : ℕ} (hodd : ¬ Even k) :
    (T 0 t (x₀ + delta k) - T 0 t x₀) / delta k ≤ -(1 / 2 : ℝ) := by
  have hdk := delta_pos k
  rw [T_diff_eq_of_good hgood k, T_rec k t (x₀ + delta k), T_rec k t x₀]
  have hsig : sigma k = -1 := if_neg hodd
  have hlip := T_lip_x (k + 1) t x₀ (x₀ + delta k)
  rw [add_sub_cancel_left, abs_of_pos hdk] at hlip
  set Δ := T (k + 1) t (x₀ + delta k) - T (k + 1) t x₀
  set w₀ := (-x₀ - T (k + 1) t x₀) / delta k
  set z := (delta k + Δ) / delta k
  have hz2 : z ≤ 2 := by
    rw [div_le_iff₀ hdk]; linarith [(abs_le.mp hlip).2]
  have harg : (-(x₀ + delta k) - T (k + 1) t (x₀ + delta k)) / delta k = w₀ - z := by
    dsimp only [w₀, z, Δ]; field_simp [hdk.ne']; ring
  have hdef := psi_deficit_left w₀ hz2
  unfold stepF
  rw [hsig, neg_one_mul, neg_one_mul, harg]
  have hdiff : (delta k * psi (w₀ - z) + T (k + 1) t (x₀ + delta k)) -
      (delta k * psi w₀ + T (k + 1) t x₀) =
      delta k * (-1 + (z - (psi w₀ - psi (w₀ - z)))) := by
    have : Δ = delta k * z - delta k := by dsimp only [z]; field_simp [hdk.ne']; ring
    dsimp only [w₀, Δ] at this ⊢
    linarith
  rw [hdiff, mul_div_cancel_left₀ _ hdk.ne']
  linarith

lemma not_differentiableAt_of_good {x₀ t : ℝ} (hgood : ∀ j, t ∈ Good j x₀) :
    ¬ DifferentiableAt ℝ (T 0 t) x₀ := by
  intro hdiff
  have hderiv : HasDerivAt (T 0 t) (deriv (T 0 t) x₀) x₀ := hdiff.hasDerivAt
  have hslope : Tendsto (fun h : ℝ ↦ (T 0 t (x₀ + h) - T 0 t x₀) / h) (𝓝[≠] 0)
      (𝓝 (deriv (T 0 t) x₀)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hd_even : Tendsto (fun n : ℕ ↦ delta (2 * n)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (delta_pos _).ne')
    exact tendsto_delta.comp (tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ 2 * n) tendsto_id)
  have hd_odd : Tendsto (fun n : ℕ ↦ delta (2 * n + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (delta_pos _).ne')
    exact tendsto_delta.comp (tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ 2 * n + 1) tendsto_id)
  have hge : (1 / 2 : ℝ) ≤ deriv (T 0 t) x₀ := by
    refine ge_of_tendsto (hslope.comp hd_even) (Eventually.of_forall fun n ↦ ?_)
    exact H_osc_even hgood ⟨n, by omega⟩
  have hle : deriv (T 0 t) x₀ ≤ -(1 / 2 : ℝ) := by
    refine le_of_tendsto (hslope.comp hd_odd) (Eventually.of_forall fun n ↦ ?_)
    exact H_osc_odd hgood (by rw [Nat.even_add_one]; simp)
  linarith

/-! ### Part 5: Measure lower bound for `⋂ j, Good j x₀` and disproof -/

def badCell (j : ℕ) (x₀ : ℝ) (m : ℤ) : Set ℝ :=
  {t ∈ Ioc 0 1 | (m : ℝ) * delta j + delta j / 4 - eta j ≤ sigma j * x₀ - T (j + 1) t x₀ ∧
    sigma j * x₀ - T (j + 1) t x₀ ≤ ((m + 1 : ℤ) : ℝ) * delta j + eta j}

lemma stepF_badCell_diff (j : ℕ) (x₀ : ℝ) (m : ℤ) :
    let a : ℝ := sigma j * x₀ - (((m + 1 : ℤ) : ℝ) * delta j + eta j)
    let b : ℝ := sigma j * x₀ - ((m : ℝ) * delta j + delta j / 4 - eta j)
    stepF j b x₀ - stepF j a x₀ = 2 * eta j := by
  intro a b
  have hdj := delta_pos j
  have heta_pos := eta_pos j
  have heta_le := eta_le_eighth_delta j
  have ha_lo : ((m + 1 : ℤ) : ℝ) ≤ (sigma j * x₀ - a) / delta j := by
    dsimp only [a]; rw [le_div_iff₀ hdj]; linarith
  have ha_hi : (sigma j * x₀ - a) / delta j ≤ ((m + 1 : ℤ) : ℝ) + 1 / 4 := by
    dsimp only [a]; rw [div_le_iff₀ hdj]; linarith
  have hb_lo : (m : ℝ) ≤ (sigma j * x₀ - b) / delta j := by
    dsimp only [b]; rw [le_div_iff₀ hdj]; linarith
  have hb_hi : (sigma j * x₀ - b) / delta j ≤ (m : ℝ) + 1 / 4 := by
    dsimp only [b]; rw [div_le_iff₀ hdj]; linarith
  unfold stepF
  rw [psi_eq_on_flat (m + 1) ha_lo ha_hi, psi_eq_on_flat m hb_lo hb_hi]
  dsimp only [a, b]
  push_cast
  ring

lemma measure_badCell_le (j : ℕ) (x₀ : ℝ) (m : ℤ) :
    (OMA.S_mo_77957.stieltjesSlice (T 0) (continuous_T 0) (T_mono_t 0) x₀).measure
      (badCell j x₀ m) ≤ ENNReal.ofReal (2 * eta j) := by
  set μ := (OMA.S_mo_77957.stieltjesSlice (T 0) (continuous_T 0) (T_mono_t 0) x₀).measure
  by_cases hne : (badCell j x₀ m).Nonempty
  · have hsub_Ioc : badCell j x₀ m ⊆ Ioc 0 1 := fun _ ht ↦ ht.1
    have hbb : BddBelow (badCell j x₀ m) := ⟨0, fun _ ht ↦ ht.1.1.le⟩
    have hba : BddAbove (badCell j x₀ m) := ⟨1, fun _ ht ↦ ht.1.2⟩
    let t₁ : ℝ := sInf (badCell j x₀ m)
    let t₂ : ℝ := sSup (badCell j x₀ m)
    have hsub_Icc : badCell j x₀ m ⊆ Icc t₁ t₂ := fun t ht ↦ ⟨csInf_le hbb ht, le_csSup hba ht⟩
    let C : Set ℝ := {t : ℝ | (m : ℝ) * delta j + delta j / 4 - eta j ≤
      sigma j * x₀ - T (j + 1) t x₀ ∧
      sigma j * x₀ - T (j + 1) t x₀ ≤ ((m + 1 : ℤ) : ℝ) * delta j + eta j}
    have hcont_g : Continuous (fun t ↦ sigma j * x₀ - T (j + 1) t x₀) :=
      continuous_const.sub ((continuous_T (j + 1)).comp (continuous_id.prodMk continuous_const))
    have hC_closed : IsClosed C :=
      (isClosed_le continuous_const hcont_g).inter (isClosed_le hcont_g continuous_const)
    have hsub_C : badCell j x₀ m ⊆ C := fun _ ht ↦ ht.2
    have ht1_C : t₁ ∈ C := hC_closed.closure_subset_iff.mpr hsub_C (csInf_mem_closure hne hbb)
    have ht2_C : t₂ ∈ C := hC_closed.closure_subset_iff.mpr hsub_C (csSup_mem_closure hne hba)
    let a : ℝ := sigma j * x₀ - (((m + 1 : ℤ) : ℝ) * delta j + eta j)
    let b : ℝ := sigma j * x₀ - ((m : ℝ) * delta j + delta j / 4 - eta j)
    have ha_le : a ≤ T (j + 1) t₁ x₀ := by dsimp only [a]; linarith [ht1_C.2]
    have hb_ge : T (j + 1) t₂ x₀ ≤ b := by dsimp only [b]; linarith [ht2_C.1]
    have ht12 : t₁ ≤ t₂ := le_csSup_of_le hba hne.some_mem (csInf_le hbb hne.some_mem)
    have hT_mono : T (j + 1) t₁ x₀ ≤ T (j + 1) t₂ x₀ := T_mono_t (j + 1) x₀ ht12
    have hstep_le : stepF j (T (j + 1) t₂ x₀) x₀ - stepF j (T (j + 1) t₁ x₀) x₀ ≤ 2 * eta j := by
      have h1 := (stepF_mono_lip_s j x₀ ha_le).1
      have h2 := (stepF_mono_lip_s j x₀ hb_ge).1
      have hdiff := stepF_badCell_diff j x₀ m
      dsimp only at hdiff
      linarith
    have hH_le : T 0 t₂ x₀ - T 0 t₁ x₀ ≤ 2 * eta j := by
      rw [T_eq_compF j t₂ x₀, T_eq_compF j t₁ x₀, T_rec j t₂ x₀, T_rec j t₁ x₀]
      have hs_le : stepF j (T (j + 1) t₁ x₀) x₀ ≤ stepF j (T (j + 1) t₂ x₀) x₀ := by
        linarith [(stepF_mono_lip_s j x₀ hT_mono).1]
      have hcomp := (compF_mono_lip_s 0 j x₀ hs_le).2
      linarith
    have hleft : Function.leftLim (OMA.S_mo_77957.stieltjesSlice (T 0) (continuous_T 0)
        (T_mono_t 0) x₀) t₁ = T 0 t₁ x₀ := by
      have hcont_t : Continuous (fun t ↦ T 0 t x₀) :=
        (continuous_T 0).comp (continuous_id.prodMk continuous_const)
      exact leftLim_eq_of_tendsto ((hcont_t.continuousAt (x := t₁)).tendsto.mono_left
        nhdsWithin_le_nhds)
    calc
      μ (badCell j x₀ m) ≤ μ (Icc t₁ t₂) := measure_mono hsub_Icc
      _ = ENNReal.ofReal (T 0 t₂ x₀ - Function.leftLim (OMA.S_mo_77957.stieltjesSlice (T 0)
            (continuous_T 0) (T_mono_t 0) x₀) t₁) := StieltjesFunction.measure_Icc _ t₁ t₂
      _ = ENNReal.ofReal (T 0 t₂ x₀ - T 0 t₁ x₀) := by rw [hleft]
      _ ≤ ENNReal.ofReal (2 * eta j) := ENNReal.ofReal_le_ofReal hH_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

lemma measure_sdiff_Good_le (j : ℕ) (x₀ : ℝ) :
    (OMA.S_mo_77957.stieltjesSlice (T 0) (continuous_T 0) (T_mono_t 0) x₀).measure
      (Ioc 0 1 \ Good j x₀) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) := by
  set μ := (OMA.S_mo_77957.stieltjesSlice (T 0) (continuous_T 0) (T_mono_t 0) x₀).measure
  have hdj := delta_pos j
  let L : ℝ := sigma j * x₀ - T (j + 1) 1 x₀
  let U : ℝ := sigma j * x₀ - T (j + 1) 0 x₀
  let N : ℕ := 4 ^ (j + 1 + 4 * j ^ 2)
  have hUL : U / delta j = L / delta j + (N : ℝ) := by
    dsimp only [U, L, N]; unfold delta
    have hadd := T_add_one (j + 1) 0 x₀
    rw [zero_add] at hadd
    rw [hadd]
    push_cast
    rw [pow_add]
    field_simp [hdj.ne']
    ring
  let M_lo : ℤ := Int.floor (L / delta j) - 1
  let M_hi : ℤ := Int.floor (U / delta j) + 1
  have hcover : Ioc 0 1 \ Good j x₀ ⊆ ⋃ m ∈ Finset.Icc M_lo M_hi, badCell j x₀ m := by
    intro t ht
    rcases ht with ⟨ht_Ioc, ht_ngood⟩
    set v := sigma j * x₀ - T (j + 1) t x₀
    have hv_lo : L ≤ v := by
      dsimp only [L, v]; linarith [T_mono_t (j + 1) x₀ ht_Ioc.2]
    have hv_hi : v ≤ U := by
      dsimp only [U, v]; linarith [T_mono_t (j + 1) x₀ ht_Ioc.1.le]
    let m₀ : ℤ := Int.floor (v / delta j)
    have hm0_lo : (m₀ : ℝ) * delta j ≤ v := by
      have := Int.floor_le (v / delta j)
      exact (le_div_iff₀ hdj).mp this
    have hm0_hi : v < ((m₀ : ℝ) + 1) * delta j := by
      have := Int.lt_floor_add_one (v / delta j)
      exact (div_lt_iff₀ hdj).mp this
    have hm0_ge : Int.floor (L / delta j) ≤ m₀ :=
      Int.floor_mono (div_le_div_of_nonneg_right hv_lo hdj.le)
    have hm0_le : m₀ ≤ Int.floor (U / delta j) :=
      Int.floor_mono (div_le_div_of_nonneg_right hv_hi hdj.le)
    by_cases h1 : v ≤ (m₀ : ℝ) * delta j + eta j
    · refine Set.mem_iUnion₂.mpr ⟨m₀ - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht_Ioc, ?_, ?_⟩
      · have heta := eta_le_eighth_delta j
        push_cast; linarith
      · push_cast; linarith
    · by_cases h2 : (m₀ : ℝ) * delta j + delta j / 4 - eta j ≤ v
      · refine Set.mem_iUnion₂.mpr ⟨m₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht_Ioc, h2, ?_⟩
        push_cast; linarith [eta_pos j]
      · exfalso
        exact ht_ngood ⟨ht_Ioc, m₀, by linarith, by linarith⟩
  have hcard : (Finset.Icc M_lo M_hi).card = N + 3 := by
    have hfl_U : Int.floor (U / delta j) = Int.floor (L / delta j) + (N : ℤ) := by
      rw [hUL]
      exact Int.floor_add_natCast (L / delta j) N
    have hsub : M_hi + 1 - M_lo = ((N + 3 : ℕ) : ℤ) := by
      dsimp only [M_lo, M_hi]; rw [hfl_U]; push_cast; ring
    rw [Int.card_Icc, hsub, Int.toNat_natCast]
  have hN_ge4 : 4 ≤ N := by
    dsimp only [N]
    have : 4 ^ 1 ≤ 4 ^ (j + 1 + 4 * j ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hbound_real : ((N + 3 : ℕ) : ℝ) * (2 * eta j) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    have hN3 : ((N + 3 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : N + 3 ≤ 2 * N := by omega
      exact_mod_cast this
    have hmul_eq : 2 * (N : ℝ) * (2 * eta j) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
      dsimp only [N]; unfold eta delta
      push_cast
      have h42 : (4 : ℝ) ^ (j + 1 + 4 * j ^ 2) = 4 * (2 : ℝ) ^ (2 * j) * (4 : ℝ) ^ (4 * j ^ 2) := by
        rw [pow_add, pow_succ, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; ring
      have h23 : (2 : ℝ) ^ (3 * j + 6) = 64 * (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ j := by
        rw [pow_add, show 3 * j = 2 * j + j by omega, pow_add]
        norm_num; ring
      rw [h42, h23, show (1 / 2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ by rw [one_div, inv_pow]]
      field_simp
      ring
    have heta_nn : 0 ≤ 2 * eta j := by linarith [eta_pos j]
    nlinarith only [hN3, hmul_eq, heta_nn]
  calc
    μ (Ioc 0 1 \ Good j x₀)
        ≤ μ (⋃ m ∈ Finset.Icc M_lo M_hi, badCell j x₀ m) := measure_mono hcover
    _ ≤ ∑ m ∈ Finset.Icc M_lo M_hi, μ (badCell j x₀ m) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc M_lo M_hi, ENNReal.ofReal (2 * eta j) :=
      Finset.sum_le_sum fun m _ ↦ measure_badCell_le j x₀ m
    _ = ((N + 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * eta j) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = ENNReal.ofReal (((N + 3 : ℕ) : ℝ) * (2 * eta j)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) := ENNReal.ofReal_le_ofReal hbound_real

lemma not_ae_diff_at_x (x₀ : ℝ) :
    ¬ (∀ᵐ t ∂(OMA.S_mo_77957.stieltjesSlice (T 0) (continuous_T 0) (T_mono_t 0) x₀).measure,
      DifferentiableAt ℝ (T 0 t) x₀) := by
  set μ := (OMA.S_mo_77957.stieltjesSlice (T 0) (continuous_T 0) (T_mono_t 0) x₀).measure
  intro hae
  have hzero : μ {t | ¬ DifferentiableAt ℝ (T 0 t) x₀} = 0 := ae_iff.mp hae
  have hgood_zero : μ (⋂ j : ℕ, Good j x₀) = 0 :=
    measure_mono_null (fun t ht ↦ not_differentiableAt_of_good (Set.mem_iInter.mp ht)) hzero
  have hsdiff_le : μ (Ioc 0 1 \ ⋂ j : ℕ, Good j x₀) ≤ ENNReal.ofReal (1 / 2) := by
    have heq : Ioc 0 1 \ ⋂ j : ℕ, Good j x₀ = ⋃ j : ℕ, (Ioc 0 1 \ Good j x₀) := by
      ext t; simp
    rw [heq]
    calc
      μ (⋃ j : ℕ, (Ioc 0 1 \ Good j x₀))
          ≤ ∑' j : ℕ, μ (Ioc 0 1 \ Good j x₀) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) :=
        ENNReal.tsum_le_tsum fun j ↦ measure_sdiff_Good_le j x₀
      _ = ∑' j : ℕ, ENNReal.ofReal (1 / 4) * (2⁻¹ : ℝ≥0∞) ^ j := by
        refine tsum_congr fun j ↦ ?_
        have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), hhalf]
      _ = ENNReal.ofReal (1 / 4) * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 / 4) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = ENNReal.ofReal (1 / 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
  have hIoc_one : μ (Ioc 0 1) = 1 := by
    rw [StieltjesFunction.measure_Ioc]
    have hadd := T_add_one 0 0 x₀
    simp only [OMA.S_mo_77957.stieltjesSlice, zero_add, pow_zero] at hadd ⊢
    rw [hadd, add_sub_cancel_left, ENNReal.ofReal_one]
  have hcover : Ioc 0 1 ⊆ (⋂ j : ℕ, Good j x₀) ∪ (Ioc 0 1 \ ⋂ j : ℕ, Good j x₀) := fun t ht ↦ by
    by_cases h : t ∈ ⋂ j : ℕ, Good j x₀
    · exact Or.inl h
    · exact Or.inr ⟨ht, h⟩
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := by
    calc
      (1 : ℝ≥0∞) = μ (Ioc 0 1) := hIoc_one.symm
      _ ≤ μ ((⋂ j : ℕ, Good j x₀) ∪ (Ioc 0 1 \ ⋂ j : ℕ, Good j x₀)) := measure_mono hcover
      _ ≤ μ (⋂ j : ℕ, Good j x₀) + μ (Ioc 0 1 \ ⋂ j : ℕ, Good j x₀) := measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal (1 / 2) := add_le_add hgood_zero.le hsdiff_le
      _ = ENNReal.ofReal (1 / 2) := zero_add _
  have hlt : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  exact not_le_of_gt hlt hle

lemma lip_H (t : ℝ) : LipschitzWith 1 (T 0 t) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  simpa [Real.dist_eq, abs_sub_comm] using T_lip_x 0 t x₂ x₁

end Counterexample77957

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77957.main) := by
  intro hmain
  have hae := hmain (Counterexample77957.T 0) (Counterexample77957.T 0)
    (Counterexample77957.continuous_T 0) (Counterexample77957.continuous_T 0)
    ⟨1, Counterexample77957.lip_H⟩ ⟨1, Counterexample77957.lip_H⟩
    (Counterexample77957.T_mono_t 0) (Counterexample77957.T_mono_t 0)
  have hfalse : ∀ᵐ x ∂(volume : Measure ℝ), False :=
    hae.mono fun x hx ↦ Counterexample77957.not_ae_diff_at_x x hx
  rw [MeasureTheory.ae_iff] at hfalse
  simp at hfalse

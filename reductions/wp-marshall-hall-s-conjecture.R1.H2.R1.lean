import OMAReductions.R_wp_marshall_hall_s_conjecture_R1
import Mathlib

-- Reduction wp-marshall-hall-s-conjecture.R1.H2.R1
-- of step wp-marshall-hall-s-conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Domain reduction and positive/negative Mordell branch split for `wp-marshall-hall-s-conjecture.R1.H2`

We unconditionally eliminate every pair `(x, y) : ℤ × ℤ` outside the thin parabolic neighborhood
`0 < |y ^ 2 - x ^ 3| < x` (`1 ≤ x` non-square, `0 < y`):
1. **Non-positive `x` elimination (`hall_of_nonpos`):** for every `x ≤ 0` with `y ^ 2 ≠ x ^ 3` and
   every `0 < c ≤ 1 / 2`, `c * |x| ^ (1/2 - ε) < |y ^ 2 - x ^ 3|` (for `x = 0`, `|0|^(1/2 - ε) ≤ 1`
   even when `ε = 1 / 2`, while `|y ^ 2| ≥ 1 > 1 / 2`; for `x ≤ -1`, `|y ^ 2 - x ^ 3| = y ^ 2 + |x| ^ 3 ≥ |x|`).
2. **Large-gap elimination (`hall_of_large_gap`):** for every `1 ≤ x` with `x ≤ |y ^ 2 - x ^ 3|`
   and every `0 < c ≤ 1 / 2`, `c * x ^ (1/2 - ε) ≤ (1 / 2) * x < x ≤ |y ^ 2 - x ^ 3|`.
3. **Sign normalization (`y ↔ -y`):** inside `0 < |y ^ 2 - x ^ 3| < x` with `1 ≤ x`, we have `y ≠ 0`,
   so replacing `y` by `|y|` normalizes to `0 < y`.
4. **Mordell-curve branch split:**
   - `H1`: positive Mordell branch `0 < y ^ 2 - x ^ 3 < x` (`1 ≤ x` non-square, `0 < y`);
   - `H2`: negative Mordell branch `0 < x ^ 3 - y ^ 2 < x` (`1 ≤ x` non-square, `0 < y`).
-/

namespace OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R1

private theorem rpow_le_self_of_one_le {t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε) :
    t ^ ((1 : ℝ) / 2 - ε) ≤ t := by
  calc t ^ ((1 : ℝ) / 2 - ε) ≤ t ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    _ = t := Real.rpow_one t

private theorem hall_of_nonpos {ε c : ℝ} (hε : 0 < ε) (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    {x y : ℤ} (hx : x ≤ 0) (hxy : y ^ 2 ≠ x ^ 3) :
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
  rcases eq_or_lt_of_le hx with rfl | hxneg
  · have hy_ne : y ≠ 0 := fun h0 => hxy (by simp [h0])
    have hy_sq : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ y ^ 2 := by
        rcases lt_or_gt_of_ne hy_ne with h | h <;> nlinarith
      exact_mod_cast this
    have hpow_le : |(0 : ℝ)| ^ ((1 : ℝ) / 2 - ε) ≤ 1 := by
      rw [abs_zero]
      by_cases h0 : (1 : ℝ) / 2 - ε = 0
      · rw [h0, Real.rpow_zero]
      · rw [Real.zero_rpow h0]; norm_num
    have hdiff : |(y : ℝ) ^ 2 - ((0 : ℤ) : ℝ) ^ 3| = (y : ℝ) ^ 2 := by
      simp [abs_of_nonneg (sq_nonneg (y : ℝ))]
    rw [hdiff]
    simp only [Int.cast_zero]
    nlinarith
  · have habs : 1 ≤ |(x : ℝ)| := by
      have h1 : (1 : ℤ) ≤ -x := by omega
      have h2 : (1 : ℝ) ≤ -(x : ℝ) := by exact_mod_cast h1
      rwa [abs_of_neg (by linarith : (x : ℝ) < 0)]
    have hpow : |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) ≤ |(x : ℝ)| := rpow_le_self_of_one_le habs hε
    have hneg_cube : -((x : ℝ) ^ 3) = |(x : ℝ)| ^ 3 := by
      rw [abs_of_neg (by exact_mod_cast hxneg : (x : ℝ) < 0)]
      ring
    have hdiff : |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| = (y : ℝ) ^ 2 + |(x : ℝ)| ^ 3 := by
      have hnonneg : 0 ≤ (y : ℝ) ^ 2 - (x : ℝ) ^ 3 := by
        have h1 : 0 ≤ (y : ℝ) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ |(x : ℝ)| ^ 3 := pow_nonneg (abs_nonneg _) 3
        linarith
      rw [abs_of_nonneg hnonneg]
      linarith
    have hcube_ge : |(x : ℝ)| ≤ |(x : ℝ)| ^ 3 := by
      have : 1 ≤ |(x : ℝ)| ^ 2 := by nlinarith
      nlinarith
    have hy_nonneg : 0 ≤ (y : ℝ) ^ 2 := sq_nonneg _
    rw [hdiff]
    nlinarith

private theorem hall_of_large_gap {ε c : ℝ} (hε : 0 < ε) (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    {x y : ℤ} (hx : 1 ≤ x) (hgap : x ≤ |y ^ 2 - x ^ 3|) :
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have habs : |(x : ℝ)| = (x : ℝ) := abs_of_pos (by linarith)
  have hpow : |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) ≤ (x : ℝ) := by
    rw [habs]; exact rpow_le_self_of_one_le hxR hε
  have hgapR : (x : ℝ) ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by exact_mod_cast hgap
  nlinarith

/-- Positive Mordell-curve branch `0 < y ^ 2 - x ^ 3 < x` with `1 ≤ x` non-square and `0 < y`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, 1 ≤ x → 0 < y →
    (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) → 0 < y ^ 2 - x ^ 3 → y ^ 2 - x ^ 3 < x →
    c * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) < (y : ℝ) ^ 2 - (x : ℝ) ^ 3

/-- Negative Mordell-curve branch `0 < x ^ 3 - y ^ 2 < x` with `1 ≤ x` non-square and `0 < y`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, 1 ≤ x → 0 < y →
    (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) → 0 < x ^ 3 - y ^ 2 → x ^ 3 - y ^ 2 < x →
    c * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) < (x : ℝ) ^ 3 - (y : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_wp_marshall_hall_s_conjecture_R1.H2 := by
  intro hpos hneg ε hε
  obtain ⟨c₁, hc₁, hb₁⟩ := hpos ε hε
  obtain ⟨c₂, hc₂, hb₂⟩ := hneg ε hε
  refine ⟨min (1 / 2) (min c₁ c₂), lt_min (by norm_num) (lt_min hc₁ hc₂), ?_⟩
  set c := min (1 / 2) (min c₁ c₂)
  have hc0 : 0 < c := lt_min (by norm_num) (lt_min hc₁ hc₂)
  have hchalf : c ≤ 1 / 2 := min_le_left _ _
  have hc_le1 : c ≤ c₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le2 : c ≤ c₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  intro x y hns hxy
  by_cases hx0 : x ≤ 0
  · exact hall_of_nonpos hε hc0 hchalf hx0 hxy
  · have hx1 : 1 ≤ x := by omega
    by_cases hgap : x ≤ |y ^ 2 - x ^ 3|
    · exact hall_of_large_gap hε hc0 hchalf hx1 hgap
    · have hsmall : |y ^ 2 - x ^ 3| < x := by omega
      have hy_ne : y ≠ 0 := by
        intro h0
        subst h0
        have hx2 : 1 ≤ x ^ 2 := by nlinarith
        have hx3 : x ≤ x ^ 3 := by nlinarith
        have habs3 : |((0 : ℤ) ^ 2) - x ^ 3| = x ^ 3 := by
          have : (0 : ℤ) ^ 2 - x ^ 3 = -x ^ 3 := by ring
          rw [this, abs_neg, abs_of_pos (by nlinarith : (0 : ℤ) < x ^ 3)]
        omega
      set y' : ℤ := |y|
      have hy'_pos : 0 < y' := abs_pos.mpr hy_ne
      have hy'_sq : y' ^ 2 = y ^ 2 := sq_abs y
      have hy'_sqR : (y' : ℝ) ^ 2 = (y : ℝ) ^ 2 := by exact_mod_cast hy'_sq
      have habs_x : |(x : ℝ)| = (x : ℝ) := abs_of_pos (by exact_mod_cast (by omega : 0 < x))
      have hpow_nonneg : 0 ≤ (x : ℝ) ^ ((1 : ℝ) / 2 - ε) :=
        Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ x)) _
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hd_pos : 0 < x ^ 3 - y' ^ 2 := by omega
        have hd_lt : x ^ 3 - y' ^ 2 < x := by
          rw [hy'_sq]
          have : |y ^ 2 - x ^ 3| = x ^ 3 - y ^ 2 := by
            rw [abs_of_neg (by omega : y ^ 2 - x ^ 3 < 0)]; ring
          omega
        have hbd := hb₂ x y' hx1 hy'_pos hns hd_pos hd_lt
        have habs_diff : |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| = (x : ℝ) ^ 3 - (y' : ℝ) ^ 2 := by
          rw [← hy'_sqR, abs_of_neg (by exact_mod_cast (by omega : y' ^ 2 - x ^ 3 < 0))]
          ring
        rw [habs_x, habs_diff]
        nlinarith
      · have hd_pos : 0 < y' ^ 2 - x ^ 3 := by omega
        have hd_lt : y' ^ 2 - x ^ 3 < x := by
          rw [hy'_sq]
          have : |y ^ 2 - x ^ 3| = y ^ 2 - x ^ 3 := abs_of_pos (by omega)
          omega
        have hbd := hb₁ x y' hx1 hy'_pos hns hd_pos hd_lt
        have habs_diff : |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| = (y' : ℝ) ^ 2 - (x : ℝ) ^ 3 := by
          rw [← hy'_sqR, abs_of_pos (by exact_mod_cast (by omega : 0 < y' ^ 2 - x ^ 3))]
        rw [habs_x, habs_diff]
        nlinarith

end OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R1

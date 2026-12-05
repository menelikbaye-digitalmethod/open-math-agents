import OMAStatements.S_mo_506695
import Mathlib

namespace MO506695

open Filter Topology MeasureTheory Real
open scoped BigOperators

/-! ### Section 1: Rising factorial (Pochhammer symbol) -/

private def poch (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => poch x n * (x + (n : ℝ))

private lemma poch_zero (x : ℝ) : poch x 0 = 1 := rfl

private lemma poch_succ (x : ℝ) (n : ℕ) : poch x (n + 1) = poch x n * (x + (n : ℝ)) := rfl

private lemma poch_pos {x : ℝ} (hx : 0 < x) : ∀ n : ℕ, 0 < poch x n
  | 0 => by simp [poch]
  | n + 1 => mul_pos (poch_pos hx n) (by positivity)

private lemma poch_ne_zero {x : ℝ} (h : ∀ j : ℕ, x + (j : ℝ) ≠ 0) : ∀ n : ℕ, poch x n ≠ 0
  | 0 => by simp [poch]
  | n + 1 => mul_ne_zero (poch_ne_zero h n) (h n)

private lemma poch_add_one (x : ℝ) : ∀ n : ℕ, x * poch (x + 1) n = poch x n * (x + (n : ℝ))
  | 0 => by simp [poch]
  | n + 1 => by
    rw [poch_succ, poch_succ]
    have ih := poch_add_one x n
    calc x * (poch (x + 1) n * (x + 1 + (n : ℝ)))
        = (x * poch (x + 1) n) * (x + 1 + (n : ℝ)) := by ring
      _ = (poch x n * (x + (n : ℝ))) * (x + 1 + (n : ℝ)) := by rw [ih]
      _ = poch x n * (x + (n : ℝ)) * (x + ((n + 1 : ℕ) : ℝ)) := by push_cast; ring

private lemma poch_sub_one (x : ℝ) (n : ℕ) :
    (x - 1) * poch x n = poch (x - 1) n * (x - 1 + (n : ℝ)) := by
  have h := poch_add_one (x - 1) n
  have h1 : x - 1 + 1 = x := by ring
  simpa [h1] using h

private lemma poch_div_add_one {x : ℝ} (hx : 0 < x) (n : ℕ) :
    poch x n / poch (x + 1) n = x / (x + (n : ℝ)) := by
  have h1 : poch (x + 1) n ≠ 0 := (poch_pos (by linarith) n).ne'
  have h2 : x + (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  exact (poch_add_one x n).symm

private lemma poch_one_eq_factorial : ∀ n : ℕ, poch 1 n = (n.factorial : ℝ)
  | 0 => by simp [poch]
  | n + 1 => by
    rw [poch_succ, poch_one_eq_factorial n, Nat.factorial_succ]
    push_cast
    ring

private lemma poch_one_div_three_halves_sq_le :
    ∀ n : ℕ, (poch 1 n / poch (3 / 2 : ℝ) n) ^ 2 ≤ 1 / ((n : ℝ) + 1)
  | 0 => by simp [poch]
  | n + 1 => by
    have ih := poch_one_div_three_halves_sq_le n
    rw [poch_succ, poch_succ]
    have hden : 0 < (3 / 2 : ℝ) + (n : ℝ) := by positivity
    have hrat :
        (poch 1 n * (1 + (n : ℝ)) / (poch (3 / 2 : ℝ) n * (3 / 2 + (n : ℝ)))) ^ 2 =
          (poch 1 n / poch (3 / 2 : ℝ) n) ^ 2 * ((1 + (n : ℝ)) / (3 / 2 + (n : ℝ))) ^ 2 := by
      rw [← mul_pow, div_mul_div_comm]
    rw [hrat]
    have hmul :
        (poch 1 n / poch (3 / 2 : ℝ) n) ^ 2 * ((1 + (n : ℝ)) / (3 / 2 + (n : ℝ))) ^ 2 ≤
          (1 / ((n : ℝ) + 1)) * ((1 + (n : ℝ)) / (3 / 2 + (n : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_right ih (sq_nonneg _)
    refine hmul.trans ?_
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have h32 : (0 : ℝ) < (3 / 2 + (n : ℝ)) ^ 2 := by positivity
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (mul_pos hn1 h32) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith

private lemma abs_poch_one_div_three_halves_le (n : ℕ) :
    |poch 1 n / poch (3 / 2 : ℝ) n| ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
  have hnn : 0 ≤ poch 1 n / poch (3 / 2 : ℝ) n :=
    div_nonneg (poch_pos (by norm_num) n).le (poch_pos (by norm_num) n).le
  rw [abs_of_nonneg hnn]
  have hsq := poch_one_div_three_halves_sq_le n
  have h1 : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by positivity
  have hsq' : (poch 1 n / poch (3 / 2 : ℝ) n) ^ 2 ≤ (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
    have hrhs : (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 = 1 / ((n : ℝ) + 1) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    rw [hrhs]
    exact hsq
  nlinarith [sq_nonneg (poch 1 n / poch (3 / 2 : ℝ) n - 1 / Real.sqrt ((n : ℝ) + 1))]

private lemma poch_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∀ n : ℕ, poch x n ≤ poch y n
  | 0 => by simp [poch]
  | n + 1 => by
    rw [poch_succ, poch_succ]
    exact mul_le_mul (poch_mono hx hxy n) (by linarith) (by positivity) (poch_pos (by linarith) n).le

private lemma poch_one_div_four_le :
    ∀ n : ℕ, poch 1 n / poch 4 n ≤ 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))
  | 0 => by norm_num [poch]
  | n + 1 => by
    have ih := poch_one_div_four_le n
    rw [poch_succ, poch_succ]
    have h1 : poch 1 n * (1 + (n : ℝ)) / (poch 4 n * (4 + (n : ℝ))) =
        (poch 1 n / poch 4 n) * ((1 + (n : ℝ)) / (4 + (n : ℝ))) := by
      rw [div_mul_div_comm]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (1 + (n : ℝ)) / (4 + (n : ℝ)))
    refine h2.trans ?_
    push_cast
    have hden1 : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * (4 + (n : ℝ)) := by positivity
    have hden2 : (0 : ℝ) < ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 2) * ((n : ℝ) + 1 + 3) := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ hden1 hden2]
    nlinarith

private lemma abs_poch_div_le_one {x y : ℝ} (hy : 0 < y) (hxy : ∀ j : ℕ, |x + (j : ℝ)| ≤ y + (j : ℝ)) :
    ∀ n : ℕ, |poch x n / poch y n| ≤ 1
  | 0 => by simp [poch]
  | n + 1 => by
    rw [poch_succ, poch_succ]
    have h1 : poch x n * (x + (n : ℝ)) / (poch y n * (y + (n : ℝ))) =
        (poch x n / poch y n) * ((x + (n : ℝ)) / (y + (n : ℝ))) := by
      rw [div_mul_div_comm]
    rw [h1, abs_mul]
    have h2 : |(x + (n : ℝ)) / (y + (n : ℝ))| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < y + (n : ℝ))]
      exact (div_le_one (by positivity : 0 < y + (n : ℝ))).mpr (hxy n)
    calc |poch x n / poch y n| * |(x + (n : ℝ)) / (y + (n : ℝ))|
        ≤ 1 * 1 := mul_le_mul (abs_poch_div_le_one hy hxy n) h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma poch_div_add_two {x : ℝ} (hx : 0 < x) (n : ℕ) :
    poch x n / poch (x + 2) n = x * (x + 1) / ((x + (n : ℝ)) * (x + 1 + (n : ℝ))) := by
  have h1 : poch x n / poch (x + 2) n =
      (poch x n / poch (x + 1) n) * (poch (x + 1) n / poch (x + 1 + 1) n) := by
    have hp : poch (x + 1) n ≠ 0 := (poch_pos (by linarith) n).ne'
    have h2 : x + 1 + 1 = x + 2 := by ring
    rw [h2]; field_simp [hp]
  rw [h1, poch_div_add_one hx n, poch_div_add_one (by linarith) n, div_mul_div_comm]

/-! ### Section 2: `OmegaInf` and Cycle A (3 applications of `Shift A_inf`) -/

private noncomputable def tauInf (n : ℕ) (a b c d : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * poch b n * poch c n * poch d n /
    (poch (1 + a - b) n * poch (1 + a - c) n * poch (1 + a - d) n)

private noncomputable def OmegaInf (a b c d : ℝ) : ℝ :=
  ∑' n : ℕ, (a + 2 * (n : ℝ)) * tauInf n a b c d

private lemma tauInf_succ (n : ℕ) (a b c d : ℝ) :
    tauInf (n + 1) a b c d =
      tauInf n a b c d * (-(b + (n : ℝ)) * (c + (n : ℝ)) * (d + (n : ℝ)) /
        ((1 + a - b + (n : ℝ)) * (1 + a - c + (n : ℝ)) * (1 + a - d + (n : ℝ)))) := by
  simp only [tauInf, poch_succ, pow_succ]
  rw [div_mul_div_comm]
  congr 1 <;> ring

private lemma tauInf_shiftA (n : ℕ) (a b c d : ℝ)
    (hb : b ≠ 0) (hac : 0 < 1 + a - c) (had : 0 < 1 + a - d) :
    tauInf n (a + 1) (b + 1) c d =
      tauInf n a b c d *
        (((b + (n : ℝ)) / b) * ((1 + a - c) / (1 + a - c + (n : ℝ))) *
          ((1 + a - d) / (1 + a - d + (n : ℝ)))) := by
  simp only [tauInf]
  have hab : 1 + (a + 1) - (b + 1) = 1 + a - b := by ring
  have hac' : 1 + (a + 1) - c = (1 + a - c) + 1 := by ring
  have had' : 1 + (a + 1) - d = (1 + a - d) + 1 := by ring
  rw [hab, hac', had']
  have hp1 := poch_add_one b n
  have hp2 := poch_add_one (1 + a - c) n
  have hp3 := poch_add_one (1 + a - d) n
  have hne1 : poch (1 + a - c) n ≠ 0 := (poch_pos hac n).ne'
  have hne2 : poch (1 + a - c + 1) n ≠ 0 := (poch_pos (by linarith) n).ne'
  have hne3 : poch (1 + a - d) n ≠ 0 := (poch_pos had n).ne'
  have hne4 : poch (1 + a - d + 1) n ≠ 0 := (poch_pos (by linarith) n).ne'
  have hne5 : 1 + a - c + (n : ℝ) ≠ 0 := by positivity
  have hne6 : 1 + a - d + (n : ℝ) ≠ 0 := by positivity
  have h2 : poch (b + 1) n = poch b n * (b + (n : ℝ)) / b := by
    field_simp [hb]; linarith
  have h3 : poch (1 + a - c + 1) n = poch (1 + a - c) n * (1 + a - c + (n : ℝ)) / (1 + a - c) := by
    have hne : 1 + a - c ≠ 0 := hac.ne'
    field_simp [hne]; linarith
  have h4 : poch (1 + a - d + 1) n = poch (1 + a - d) n * (1 + a - d + (n : ℝ)) / (1 + a - d) := by
    have hne : 1 + a - d ≠ 0 := had.ne'
    field_simp [hne]; linarith
  rw [h2, h3, h4]
  field_simp [hb, hac.ne', had.ne', hne1, hne3, hne5, hne6]

private lemma shiftA_inf_pointwise (n : ℕ) (a b c d : ℝ)
    (hb : b ≠ 0) (hab : 0 < 1 + a - b) (hac : 0 < 1 + a - c) (had : 0 < 1 + a - d) :
    (a + 2 * (n : ℝ)) * tauInf n a b c d -
      (b * (1 + a - c - d) / ((1 + a - c) * (1 + a - d))) *
        ((a + 1) + 2 * (n : ℝ)) * tauInf n (a + 1) (b + 1) c d =
      (a - b + (n : ℝ)) * tauInf n a b c d -
        (a - b + ((n + 1 : ℕ) : ℝ)) * tauInf (n + 1) a b c d := by
  rw [tauInf_shiftA n a b c d hb hac had, tauInf_succ n a b c d]
  have h1 : 1 + a - b + (n : ℝ) ≠ 0 := by positivity
  have h2 : 1 + a - c + (n : ℝ) ≠ 0 := by positivity
  have h3 : 1 + a - d + (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hb, hac.ne', had.ne', h1, h2, h3]
  ring

private lemma tsum_sub_telescope {f g H : ℕ → ℝ}
    (hf : Summable f) (hg : Summable g)
    (hstep : ∀ n, f n - g n = H n - H (n + 1))
    (hH : Tendsto H atTop (𝓝 0)) :
    (∑' n, f n) - (∑' n, g n) = H 0 := by
  have hsub : HasSum (fun n => f n - g n) ((∑' n, f n) - (∑' n, g n)) :=
    hf.hasSum.sub hg.hasSum
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, (f n - g n) = H 0 - H N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hstep N]
      ring
  have hlim : Tendsto (fun N => ∑ n ∈ Finset.range N, (f n - g n)) atTop (𝓝 (H 0)) := by
    simp_rw [htel]
    simpa using tendsto_const_nhds.sub hH
  exact tendsto_nhds_unique hsub.tendsto_sum_nat hlim

private lemma shiftA_inf_eq {a b c d : ℝ}
    (hb : b ≠ 0) (hab : 0 < 1 + a - b) (hac : 0 < 1 + a - c) (had : 0 < 1 + a - d)
    (hs1 : Summable (fun n : ℕ => (a + 2 * (n : ℝ)) * tauInf n a b c d))
    (hs2 : Summable (fun n : ℕ => ((a + 1) + 2 * (n : ℝ)) * tauInf n (a + 1) (b + 1) c d))
    (hH : Tendsto (fun n : ℕ => (a - b + (n : ℝ)) * tauInf n a b c d) atTop (𝓝 0)) :
    OmegaInf a b c d = (a - b) +
      (b * (1 + a - c - d) / ((1 + a - c) * (1 + a - d))) * OmegaInf (a + 1) (b + 1) c d := by
  set M := b * (1 + a - c - d) / ((1 + a - c) * (1 + a - d))
  have h := tsum_sub_telescope hs1 (hs2.mul_left M)
    (fun n => by
      simpa [M, mul_assoc] using shiftA_inf_pointwise n a b c d hb hab hac had) hH
  rw [tsum_mul_left] at h
  have h0 : (a - b + ((0 : ℕ) : ℝ)) * tauInf 0 a b c d = a - b := by
    simp [tauInf, poch]
  rw [h0] at h
  unfold OmegaInf
  linarith

private lemma OmegaInf_symm_bc (a b c d : ℝ) : OmegaInf a b c d = OmegaInf a c b d := by
  unfold OmegaInf tauInf
  congr 1; ext n; ring

private lemma summable_rpow_neg_three_halves :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    h.comp_injective Nat.succ_injective
  refine h1.congr fun n => ?_
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  push_cast; rfl

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  calc x ^ (3 / 2 : ℝ) = x ^ ((1 : ℝ) + 1 / 2) := by norm_num
    _ = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := Real.rpow_add hx 1 (1 / 2)
    _ = x * Real.sqrt x := by rw [Real.rpow_one, Real.sqrt_eq_rpow]

private lemma summable_inv_sq_succ : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  have h1 := h.comp_injective Nat.succ_injective
  refine h1.congr fun n => ?_
  simp only [Function.comp_def, Nat.cast_succ, one_div]

private lemma tauInf_standard_bound {a b c : ℝ}
    (ha : 3 / 2 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (h1 : 1 + a - c = b + 1) (h2 : 1 + a - b = c + 1) (n : ℕ) :
    |tauInf n a b c 1| ≤ b * c / ((b + (n : ℝ)) * (c + (n : ℝ)) * Real.sqrt ((n : ℝ) + 1)) := by
  unfold tauInf
  rw [h1, h2]
  have ha1 : 1 + a - 1 = a := by ring
  rw [ha1]
  have hsplit :
      (-1 : ℝ) ^ n * poch b n * poch c n * poch 1 n /
          (poch (c + 1) n * poch (b + 1) n * poch a n) =
        (-1 : ℝ) ^ n * (poch b n / poch (b + 1) n) * (poch c n / poch (c + 1) n) *
          (poch 1 n / poch a n) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hsplit, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [poch_div_add_one hb n, poch_div_add_one hc n]
  rw [abs_of_pos (by positivity : 0 < b / (b + (n : ℝ))),
      abs_of_pos (by positivity : 0 < c / (c + (n : ℝ)))]
  have hpa : poch (3 / 2 : ℝ) n ≤ poch a n := poch_mono (by norm_num) ha n
  have hdiv : |poch 1 n / poch a n| ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
    rw [abs_of_pos (div_pos (poch_pos (by norm_num) n) (poch_pos (by linarith) n))]
    refine (div_le_div_of_nonneg_left (poch_pos (by norm_num) n).le (poch_pos (by norm_num) n) hpa).trans ?_
    have hle := abs_poch_one_div_three_halves_le n
    rwa [abs_of_pos (div_pos (poch_pos (by norm_num) n) (poch_pos (by norm_num) n))] at hle
  calc (b / (b + (n : ℝ))) * (c / (c + (n : ℝ))) * |poch 1 n / poch a n|
      ≤ (b / (b + (n : ℝ))) * (c / (c + (n : ℝ))) * (1 / Real.sqrt ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = b * c / ((b + (n : ℝ)) * (c + (n : ℝ)) * Real.sqrt ((n : ℝ) + 1)) := by
        rw [div_mul_div_comm, div_mul_div_comm]; congr 1; ring

private lemma omegaInf_standard_summable_and_H {a b c : ℝ}
    (ha : 3 / 2 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (h1 : 1 + a - c = b + 1) (h2 : 1 + a - b = c + 1) :
    Summable (fun n : ℕ => (a + 2 * (n : ℝ)) * tauInf n a b c 1) ∧
      Tendsto (fun n : ℕ => (a - b + (n : ℝ)) * tauInf n a b c 1) atTop (𝓝 0) := by
  have hterm : ∀ n : ℕ, ‖(a + 2 * (n : ℝ)) * tauInf n a b c 1‖ ≤
      ((a + 2) * b * c / (min 1 b * min 1 c)) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < a + 2 * (n : ℝ))]
    have htb := tauInf_standard_bound ha hb hc h1 h2 n
    have hbn : min 1 b * ((n : ℝ) + 1) ≤ b + (n : ℝ) := by
      have hm1 : min 1 b ≤ 1 := min_le_left _ _
      have hm2 : min 1 b ≤ b := min_le_right _ _
      nlinarith
    have hcn : min 1 c * ((n : ℝ) + 1) ≤ c + (n : ℝ) := by
      have hm1 : min 1 c ≤ 1 := min_le_left _ _
      have hm2 : min 1 c ≤ c := min_le_right _ _
      nlinarith
    have hmpos : 0 < min 1 b * min 1 c := mul_pos (lt_min one_pos hb) (lt_min one_pos hc)
    have hrpow : ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (3 / 2 : ℝ) :=
      (rpow_three_halves_eq (by positivity)).symm
    calc (a + 2 * (n : ℝ)) * |tauInf n a b c 1|
        ≤ (a + 2 * (n : ℝ)) * (b * c / ((b + (n : ℝ)) * (c + (n : ℝ)) * Real.sqrt ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left htb (by positivity)
      _ ≤ ((a + 2) * ((n : ℝ) + 1)) * (b * c / ((min 1 b * ((n : ℝ) + 1)) * (min 1 c * ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1))) := by
          refine mul_le_mul (by nlinarith) ?_ (by positivity) (by positivity)
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul hbn hcn (by positivity) (by positivity)) (Real.sqrt_nonneg _)
      _ = ((a + 2) * b * c / (min 1 b * min 1 c)) * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))⁻¹ := by
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hs1 : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hmpos.ne', hn1, hs1]
      _ = ((a + 2) * b * c / (min 1 b * min 1 c)) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [hrpow, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hsum : Summable (fun n : ℕ => (a + 2 * (n : ℝ)) * tauInf n a b c 1) :=
    Summable.of_norm_bounded (summable_rpow_neg_three_halves.mul_left _) hterm
  refine ⟨hsum, ?_⟩
  have hH_le : ∀ n : ℕ, ‖(a - b + (n : ℝ)) * tauInf n a b c 1‖ ≤
      ((|a - b| + 1) * b * c / (min 1 b * min 1 c)) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul]
    have habn : |a - b + (n : ℝ)| ≤ (|a - b| + 1) * ((n : ℝ) + 1) := by
      calc |a - b + (n : ℝ)| ≤ |a - b| + |(n : ℝ)| := abs_add_le _ _
        _ = |a - b| + (n : ℝ) := by rw [Nat.abs_cast]
        _ ≤ (|a - b| + 1) * ((n : ℝ) + 1) := by nlinarith [abs_nonneg (a - b)]
    have htb := tauInf_standard_bound ha hb hc h1 h2 n
    have hbn : min 1 b * ((n : ℝ) + 1) ≤ b + (n : ℝ) := by
      have hm1 : min 1 b ≤ 1 := min_le_left _ _
      have hm2 : min 1 b ≤ b := min_le_right _ _
      nlinarith
    have hcn : min 1 c * ((n : ℝ) + 1) ≤ c + (n : ℝ) := by
      have hm1 : min 1 c ≤ 1 := min_le_left _ _
      have hm2 : min 1 c ≤ c := min_le_right _ _
      nlinarith
    have hmpos : 0 < min 1 b * min 1 c := mul_pos (lt_min one_pos hb) (lt_min one_pos hc)
    have hrpow : ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (3 / 2 : ℝ) :=
      (rpow_three_halves_eq (by positivity)).symm
    calc |a - b + (n : ℝ)| * |tauInf n a b c 1|
        ≤ ((|a - b| + 1) * ((n : ℝ) + 1)) *
            (b * c / ((min 1 b * ((n : ℝ) + 1)) * (min 1 c * ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1))) := by
          refine mul_le_mul habn ?_ (abs_nonneg _) (by positivity)
          refine htb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hbn hcn (by positivity) (by positivity)) (Real.sqrt_nonneg _)
      _ = ((|a - b| + 1) * b * c / (min 1 b * min 1 c)) * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))⁻¹ := by
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hs1 : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hmpos.ne', hn1, hs1]
      _ = ((|a - b| + 1) * b * c / (min 1 b * min 1 c)) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [hrpow, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  exact (Summable.of_norm_bounded (summable_rpow_neg_three_halves.mul_left _) hH_le).tendsto_atTop_zero

private noncomputable def omegaA (k : ℕ) : ℝ :=
  OmegaInf (3 / 2 + 3 * (k : ℝ)) (1 + 2 * (k : ℝ)) (1 / 2 + (k : ℝ)) 1

private noncomputable def Mstep (k : ℕ) : ℝ :=
  8 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 3 /
    (3 * (2 * (k : ℝ) + 3) ^ 2 * (6 * (k : ℝ) + 5) * (6 * (k : ℝ) + 7))

private noncomputable def CA (k : ℕ) : ℝ :=
  let x : ℝ := k
  (2 * x + 1) / 2 +
    ((2 * x + 1) / (3 * (x + 1))) * ((2 * x + 1) / 2) +
    ((2 * x + 1) / (3 * (x + 1))) * (8 * (x + 1) ^ 2 / ((2 * x + 3) * (6 * x + 5))) * (2 * x + 3)

private lemma omegaA_step (k : ℕ) :
    omegaA k = CA k + Mstep k * omegaA (k + 1) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have hs0 := omegaInf_standard_summable_and_H
    (a := 3 / 2 + 3 * x) (b := 1 + 2 * x) (c := 1 / 2 + x)
    (by linarith) (by positivity) (by positivity) (by ring) (by ring)
  have hs1 := omegaInf_standard_summable_and_H
    (a := 5 / 2 + 3 * x) (b := 2 + 2 * x) (c := 1 / 2 + x)
    (by linarith) (by positivity) (by positivity) (by ring) (by ring)
  have hs2 := omegaInf_standard_summable_and_H
    (a := 7 / 2 + 3 * x) (b := 3 + 2 * x) (c := 1 / 2 + x)
    (by linarith) (by positivity) (by positivity) (by ring) (by ring)
  have hs3 := omegaInf_standard_summable_and_H
    (a := 9 / 2 + 3 * x) (b := 3 + 2 * x) (c := 3 / 2 + x)
    (by linarith) (by positivity) (by positivity) (by ring) (by ring)
  have hstep1 : OmegaInf (3 / 2 + 3 * x) (1 + 2 * x) (1 / 2 + x) 1 =
      (2 * x + 1) / 2 + ((2 * x + 1) / (3 * (x + 1))) *
        OmegaInf (5 / 2 + 3 * x) (2 + 2 * x) (1 / 2 + x) 1 := by
    have h := shiftA_inf_eq (a := 3 / 2 + 3 * x) (b := 1 + 2 * x) (c := 1 / 2 + x) (d := 1)
      (by positivity) (by linarith) (by linarith) (by linarith) hs0.1
      (by convert hs1.1 using 2; ring) hs0.2
    have heq1 : 3 / 2 + 3 * x + 1 = 5 / 2 + 3 * x := by ring
    have heq2 : 1 + 2 * x + 1 = 2 + 2 * x := by ring
    rw [heq1, heq2] at h
    rw [h]
    have hC : 3 / 2 + 3 * x - (1 + 2 * x) = (2 * x + 1) / 2 := by ring
    have hM : (1 + 2 * x) * (1 + (3 / 2 + 3 * x) - (1 / 2 + x) - 1) /
        ((1 + (3 / 2 + 3 * x) - (1 / 2 + x)) * (1 + (3 / 2 + 3 * x) - 1)) =
        (2 * x + 1) / (3 * (x + 1)) := by
      rw [show 1 + (3 / 2 + 3 * x) - (1 / 2 + x) = 2 * (x + 1) by ring,
          show 1 + (3 / 2 + 3 * x) - 1 = 3 * (2 * x + 1) / 2 by ring]
      have hd1 : (x + 1 : ℝ) ≠ 0 := by positivity
      have hd2 : (2 * x + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    rw [hC, hM]
  have hstep2 : OmegaInf (5 / 2 + 3 * x) (2 + 2 * x) (1 / 2 + x) 1 =
      (2 * x + 1) / 2 + (8 * (x + 1) ^ 2 / ((2 * x + 3) * (6 * x + 5))) *
        OmegaInf (7 / 2 + 3 * x) (3 + 2 * x) (1 / 2 + x) 1 := by
    have h := shiftA_inf_eq (a := 5 / 2 + 3 * x) (b := 2 + 2 * x) (c := 1 / 2 + x) (d := 1)
      (by positivity) (by linarith) (by linarith) (by linarith) hs1.1
      (by convert hs2.1 using 2; ring) hs1.2
    have heq1 : 5 / 2 + 3 * x + 1 = 7 / 2 + 3 * x := by ring
    have heq2 : 2 + 2 * x + 1 = 3 + 2 * x := by ring
    rw [heq1, heq2] at h
    rw [h]
    have hC : 5 / 2 + 3 * x - (2 + 2 * x) = (2 * x + 1) / 2 := by ring
    have hM : (2 + 2 * x) * (1 + (5 / 2 + 3 * x) - (1 / 2 + x) - 1) /
        ((1 + (5 / 2 + 3 * x) - (1 / 2 + x)) * (1 + (5 / 2 + 3 * x) - 1)) =
        8 * (x + 1) ^ 2 / ((2 * x + 3) * (6 * x + 5)) := by
      rw [show 1 + (5 / 2 + 3 * x) - (1 / 2 + x) = 2 * x + 3 by ring,
          show 1 + (5 / 2 + 3 * x) - 1 = (6 * x + 5) / 2 by ring]
      have hd1 : (2 * x + 3 : ℝ) ≠ 0 := by positivity
      have hd2 : (6 * x + 5 : ℝ) ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    rw [hC, hM]
  have hstep3 : OmegaInf (7 / 2 + 3 * x) (3 + 2 * x) (1 / 2 + x) 1 =
      (2 * x + 3) + ((2 * x + 1) ^ 2 / ((2 * x + 3) * (6 * x + 7))) *
        OmegaInf (9 / 2 + 3 * x) (3 + 2 * x) (3 / 2 + x) 1 := by
    rw [OmegaInf_symm_bc (7 / 2 + 3 * x) (3 + 2 * x) (1 / 2 + x) 1,
        OmegaInf_symm_bc (9 / 2 + 3 * x) (3 + 2 * x) (3 / 2 + x) 1]
    have hs2' := omegaInf_standard_summable_and_H
      (a := 7 / 2 + 3 * x) (b := 1 / 2 + x) (c := 3 + 2 * x)
      (by linarith) (by positivity) (by positivity) (by ring) (by ring)
    have hs3' := omegaInf_standard_summable_and_H
      (a := 9 / 2 + 3 * x) (b := 3 / 2 + x) (c := 3 + 2 * x)
      (by linarith) (by positivity) (by positivity) (by ring) (by ring)
    have h := shiftA_inf_eq (a := 7 / 2 + 3 * x) (b := 1 / 2 + x) (c := 3 + 2 * x) (d := 1)
      (by positivity) (by linarith) (by linarith) (by linarith) hs2'.1
      (by convert hs3'.1 using 2; ring) hs2'.2
    have heq1 : 7 / 2 + 3 * x + 1 = 9 / 2 + 3 * x := by ring
    have heq2 : 1 / 2 + x + 1 = 3 / 2 + x := by ring
    rw [heq1, heq2] at h
    rw [h]
    have hC : 7 / 2 + 3 * x - (1 / 2 + x) = 2 * x + 3 := by ring
    have hM : (1 / 2 + x) * (1 + (7 / 2 + 3 * x) - (3 + 2 * x) - 1) /
        ((1 + (7 / 2 + 3 * x) - (3 + 2 * x)) * (1 + (7 / 2 + 3 * x) - 1)) =
        (2 * x + 1) ^ 2 / ((2 * x + 3) * (6 * x + 7)) := by
      rw [show 1 + (7 / 2 + 3 * x) - (3 + 2 * x) = (2 * x + 3) / 2 by ring,
          show 1 + (7 / 2 + 3 * x) - 1 = (6 * x + 7) / 2 by ring]
      have hd1 : (2 * x + 3 : ℝ) ≠ 0 := by positivity
      have hd2 : (6 * x + 7 : ℝ) ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    rw [hC, hM]
  have hnext : omegaA (k + 1) = OmegaInf (9 / 2 + 3 * x) (3 + 2 * x) (3 / 2 + x) 1 := by
    unfold omegaA
    congr 1 <;> push_cast <;> ring
  change OmegaInf (3 / 2 + 3 * x) (1 + 2 * x) (1 / 2 + x) 1 = CA k + Mstep k * omegaA (k + 1)
  unfold CA Mstep
  rw [hstep1, hstep2, hstep3, ← hnext]
  have hd1 : (0 : ℝ) < 3 * (x + 1) := by positivity
  have hd2 : (0 : ℝ) < (2 * x + 3) * (6 * x + 5) := by positivity
  have hd3 : (0 : ℝ) < (2 * x + 3) * (6 * x + 7) := by positivity
  have hd4 : (0 : ℝ) < 3 * (2 * x + 3) ^ 2 * (6 * x + 5) * (6 * x + 7) := by positivity
  dsimp only
  have hMprod :
      ((2 * x + 1) / (3 * (x + 1))) * (8 * (x + 1) ^ 2 / ((2 * x + 3) * (6 * x + 5))) *
        ((2 * x + 1) ^ 2 / ((2 * x + 3) * (6 * x + 7))) =
      8 * (x + 1) * (2 * x + 1) ^ 3 / (3 * (2 * x + 3) ^ 2 * (6 * x + 5) * (6 * x + 7)) := by
    field_simp [hd1.ne', hd2.ne', hd3.ne', hd4.ne']
  linear_combination omegaA (k + 1) * hMprod

private lemma abs_omegaA_bound (k : ℕ) (hk : 1 ≤ k) :
    |omegaA k| ≤ 12 * (3 * (k : ℝ) + 4) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have hx1 : (1 : ℝ) ≤ x := by
    simpa [x] using (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
  have ha4 : (4 : ℝ) ≤ 3 / 2 + 3 * x := by linarith
  have hterm : ∀ n : ℕ, ‖((3 / 2 + 3 * x) + 2 * (n : ℝ)) *
      tauInf n (3 / 2 + 3 * x) (1 + 2 * x) (1 / 2 + x) 1‖ ≤
      12 * (3 * x + 4) * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    unfold tauInf
    have hsplit :
        (-1 : ℝ) ^ n * poch (1 + 2 * x) n * poch (1 / 2 + x) n * poch 1 n /
            (poch (1 + (3 / 2 + 3 * x) - (1 + 2 * x)) n *
              poch (1 + (3 / 2 + 3 * x) - (1 / 2 + x)) n *
              poch (1 + (3 / 2 + 3 * x) - 1) n) =
          (-1 : ℝ) ^ n *
            (poch (1 + 2 * x) n / poch ((1 + 2 * x) + 1) n) *
            (poch (1 / 2 + x) n / poch ((1 / 2 + x) + 1) n) *
            (poch 1 n / poch (3 / 2 + 3 * x) n) := by
      have e1 : 1 + (3 / 2 + 3 * x) - (1 + 2 * x) = (1 / 2 + x) + 1 := by ring
      have e2 : 1 + (3 / 2 + 3 * x) - (1 / 2 + x) = (1 + 2 * x) + 1 := by ring
      have e3 : 1 + (3 / 2 + 3 * x) - 1 = 3 / 2 + 3 * x := by ring
      rw [e1, e2, e3]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hsplit, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [poch_div_add_one (by positivity) n, poch_div_add_one (by positivity) n]
    have hle1 : |(1 + 2 * x) / (1 + 2 * x + (n : ℝ))| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hle2 : |(1 / 2 + x) / (1 / 2 + x + (n : ℝ))| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hle3 : |poch 1 n / poch (3 / 2 + 3 * x) n| ≤
        6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
      rw [abs_of_pos (div_pos (poch_pos (by norm_num) n) (poch_pos (by positivity) n))]
      exact (div_le_div_of_nonneg_left (poch_pos (by norm_num) n).le
        (poch_pos (by norm_num) n) (poch_mono (by norm_num) ha4 n)).trans (poch_one_div_four_le n)
    have hprod :
        |(1 + 2 * x) / (1 + 2 * x + (n : ℝ))| * |(1 / 2 + x) / (1 / 2 + x + (n : ℝ))| *
          |poch 1 n / poch (3 / 2 + 3 * x) n| ≤
        6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
      calc _ ≤ 1 * 1 * (6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))) :=
            mul_le_mul (mul_le_mul hle1 hle2 (abs_nonneg _) zero_le_one) hle3
              (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    calc (3 / 2 + 3 * x + 2 * (n : ℝ)) * _
        ≤ (3 / 2 + 3 * x + 2 * (n : ℝ)) * (6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ 12 * (3 * x + 4) * (1 / ((n : ℝ) + 1) ^ 2) := by
          have hd1 : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by positivity
          have hd2 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
          rw [mul_div_assoc', mul_one_div, div_le_div_iff₀ hd1 hd2]
          have hA : (3 / 2 + 3 * x + 2 * (n : ℝ)) * 6 ≤ 12 * (3 * x + 4) * ((n : ℝ) + 2) := by nlinarith
          have hB : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 3) := by nlinarith
          have hAB := mul_le_mul hA hB (by positivity) (by positivity)
          linarith
  have hs := Summable.of_norm_bounded (summable_inv_sq_succ.mul_left _) hterm
  have h1 := norm_tsum_le_tsum_norm hs.norm
  rw [Real.norm_eq_abs] at h1
  unfold omegaA OmegaInf
  refine h1.trans ?_
  have h2 := Summable.tsum_le_tsum hterm hs.norm (summable_inv_sq_succ.mul_left _)
  simpa [tsum_mul_left] using h2

/-! ### Section 3: `Omega` and Cycle B (`Shift A`, `Shift A`, `Shift D`) -/

private noncomputable def tau (n : ℕ) (a b c d e : ℝ) : ℝ :=
  poch b n * poch c n * poch d n * poch e n /
    (poch (1 + a - b) n * poch (1 + a - c) n * poch (1 + a - d) n * poch (1 + a - e) n)

private noncomputable def Omega (a b c d e : ℝ) : ℝ :=
  ∑' n : ℕ, (a + 2 * (n : ℝ)) * tau n a b c d e

private lemma tau_succ (n : ℕ) (a b c d e : ℝ) :
    tau (n + 1) a b c d e =
      tau n a b c d e * ((b + (n : ℝ)) * (c + (n : ℝ)) * (d + (n : ℝ)) * (e + (n : ℝ)) /
        ((1 + a - b + (n : ℝ)) * (1 + a - c + (n : ℝ)) *
          (1 + a - d + (n : ℝ)) * (1 + a - e + (n : ℝ)))) := by
  simp only [tau, poch_succ]
  rw [div_mul_div_comm]
  congr 1 <;> ring

private lemma tau_shiftA (n : ℕ) (a b c d e : ℝ)
    (hb : b ≠ 0) (hac : 0 < 1 + a - c) (had : 0 < 1 + a - d) (hae : 0 < 1 + a - e) :
    tau n (a + 1) (b + 1) c d e =
      tau n a b c d e *
        (((b + (n : ℝ)) / b) * ((1 + a - c) / (1 + a - c + (n : ℝ))) *
          ((1 + a - d) / (1 + a - d + (n : ℝ))) * ((1 + a - e) / (1 + a - e + (n : ℝ)))) := by
  simp only [tau]
  have hab : 1 + (a + 1) - (b + 1) = 1 + a - b := by ring
  have hac' : 1 + (a + 1) - c = (1 + a - c) + 1 := by ring
  have had' : 1 + (a + 1) - d = (1 + a - d) + 1 := by ring
  have hae' : 1 + (a + 1) - e = (1 + a - e) + 1 := by ring
  rw [hab, hac', had', hae']
  have hp1 := poch_add_one b n
  have hp2 := poch_add_one (1 + a - c) n
  have hp3 := poch_add_one (1 + a - d) n
  have hp4 := poch_add_one (1 + a - e) n
  have h2 : poch (b + 1) n = poch b n * (b + (n : ℝ)) / b := by
    field_simp [hb]; linarith
  have h3 : poch (1 + a - c + 1) n = poch (1 + a - c) n * (1 + a - c + (n : ℝ)) / (1 + a - c) := by
    field_simp [hac.ne']; linarith
  have h4 : poch (1 + a - d + 1) n = poch (1 + a - d) n * (1 + a - d + (n : ℝ)) / (1 + a - d) := by
    field_simp [had.ne']; linarith
  have h5 : poch (1 + a - e + 1) n = poch (1 + a - e) n * (1 + a - e + (n : ℝ)) / (1 + a - e) := by
    field_simp [hae.ne']; linarith
  rw [h2, h3, h4, h5]
  have hn1 : poch (1 + a - c) n ≠ 0 := (poch_pos hac n).ne'
  have hn2 : poch (1 + a - d) n ≠ 0 := (poch_pos had n).ne'
  have hn3 : poch (1 + a - e) n ≠ 0 := (poch_pos hae n).ne'
  have hn4 : 1 + a - c + (n : ℝ) ≠ 0 := by positivity
  have hn5 : 1 + a - d + (n : ℝ) ≠ 0 := by positivity
  have hn6 : 1 + a - e + (n : ℝ) ≠ 0 := by positivity
  field_simp [hb, hac.ne', had.ne', hae.ne', hn1, hn2, hn3, hn4, hn5, hn6]

private lemma tau_shiftD (n : ℕ) (a b c d e : ℝ)
    (hb1 : ∀ j : ℕ, b - 1 + (j : ℝ) ≠ 0) (hab : 0 < 1 + a - b) :
    tau n a (b - 1) c d e =
      tau n a b c d e *
        (((b - 1) / (b - 1 + (n : ℝ))) * ((1 + a - b) / (1 + a - b + (n : ℝ)))) := by
  simp only [tau]
  have hab' : 1 + a - (b - 1) = (1 + a - b) + 1 := by ring
  rw [hab']
  have hp1 := poch_sub_one b n
  have hp2 := poch_add_one (1 + a - b) n
  have hne_b : b - 1 + (n : ℝ) ≠ 0 := hb1 n
  have h2 : poch (b - 1) n = (b - 1) * poch b n / (b - 1 + (n : ℝ)) := by
    field_simp [hne_b]; linarith
  have h3 : poch (1 + a - b + 1) n = poch (1 + a - b) n * (1 + a - b + (n : ℝ)) / (1 + a - b) := by
    field_simp [hab.ne']; linarith
  rw [h2, h3]
  have hn1 : poch (1 + a - b) n ≠ 0 := (poch_pos hab n).ne'
  have hn2 : 1 + a - b + (n : ℝ) ≠ 0 := by positivity
  field_simp [hab.ne', hne_b, hn1, hn2]

private lemma shiftA_pointwise (n : ℕ) (a b c d e : ℝ)
    (hb : b ≠ 0) (hab : 0 < 1 + a - b) (hac : 0 < 1 + a - c)
    (had : 0 < 1 + a - d) (hae : 0 < 1 + a - e) (hs : 1 + 2 * a - b - c - d - e ≠ 0) :
    (a + 2 * (n : ℝ)) * tau n a b c d e -
      (b * (1 + a - c - d) * (1 + a - c - e) * (1 + a - d - e) /
        ((1 + a - c) * (1 + a - d) * (1 + a - e) * (1 + 2 * a - b - c - d - e))) *
        ((a + 1) + 2 * (n : ℝ)) * tau n (a + 1) (b + 1) c d e =
      ((a - b + (n : ℝ)) * (1 + 2 * a - c - d - e + (n : ℝ)) / (1 + 2 * a - b - c - d - e)) *
        tau n a b c d e -
      ((a - b + ((n + 1 : ℕ) : ℝ)) * (1 + 2 * a - c - d - e + ((n + 1 : ℕ) : ℝ)) /
        (1 + 2 * a - b - c - d - e)) * tau (n + 1) a b c d e := by
  rw [tau_shiftA n a b c d e hb hac had hae, tau_succ n a b c d e]
  set T : ℝ := tau n a b c d e
  set s : ℝ := 1 + 2 * a - b - c - d - e
  have h1 : 1 + a - b + (n : ℝ) ≠ 0 := by positivity
  have h2 : 1 + a - c + (n : ℝ) ≠ 0 := by positivity
  have h3 : 1 + a - d + (n : ℝ) ≠ 0 := by positivity
  have h4 : 1 + a - e + (n : ℝ) ≠ 0 := by positivity
  push_cast
  have hL :
      (b * (1 + a - c - d) * (1 + a - c - e) * (1 + a - d - e) /
        ((1 + a - c) * (1 + a - d) * (1 + a - e) * s)) *
        ((a + 1) + 2 * (n : ℝ)) *
        (T * (((b + (n : ℝ)) / b) * ((1 + a - c) / (1 + a - c + (n : ℝ))) *
          ((1 + a - d) / (1 + a - d + (n : ℝ))) * ((1 + a - e) / (1 + a - e + (n : ℝ))))) =
      T * ((1 + a - c - d) * (1 + a - c - e) * (1 + a - d - e) * ((a + 1) + 2 * (n : ℝ)) * (b + (n : ℝ)) /
        (s * (1 + a - c + (n : ℝ)) * (1 + a - d + (n : ℝ)) * (1 + a - e + (n : ℝ)))) := by
    field_simp [hb, hac.ne', had.ne', hae.ne', hs, h2, h3, h4]
  have hR :
      ((a - b + ((n : ℝ) + 1)) * (1 + 2 * a - c - d - e + ((n : ℝ) + 1)) / s) *
        (T * ((b + (n : ℝ)) * (c + (n : ℝ)) * (d + (n : ℝ)) * (e + (n : ℝ)) /
          ((1 + a - b + (n : ℝ)) * (1 + a - c + (n : ℝ)) *
            (1 + a - d + (n : ℝ)) * (1 + a - e + (n : ℝ))))) =
      T * ((1 + 2 * a - c - d - e + ((n : ℝ) + 1)) * (b + (n : ℝ)) * (c + (n : ℝ)) * (d + (n : ℝ)) * (e + (n : ℝ)) /
        (s * (1 + a - c + (n : ℝ)) * (1 + a - d + (n : ℝ)) * (1 + a - e + (n : ℝ)))) := by
    have heq : a - b + ((n : ℝ) + 1) = 1 + a - b + (n : ℝ) := by ring
    rw [heq]
    field_simp [hs, h1, h2, h3, h4]
  rw [hL, hR]
  have hcoeff :
      (a + 2 * (n : ℝ)) -
        (1 + a - c - d) * (1 + a - c - e) * (1 + a - d - e) * ((a + 1) + 2 * (n : ℝ)) * (b + (n : ℝ)) /
          (s * (1 + a - c + (n : ℝ)) * (1 + a - d + (n : ℝ)) * (1 + a - e + (n : ℝ))) =
      (a - b + (n : ℝ)) * (1 + 2 * a - c - d - e + (n : ℝ)) / s -
        (1 + 2 * a - c - d - e + ((n : ℝ) + 1)) * (b + (n : ℝ)) * (c + (n : ℝ)) * (d + (n : ℝ)) * (e + (n : ℝ)) /
          (s * (1 + a - c + (n : ℝ)) * (1 + a - d + (n : ℝ)) * (1 + a - e + (n : ℝ))) := by
    field_simp [hs, h2, h3, h4]
    simp only [s]
    ring
  linear_combination T * hcoeff

private lemma shiftD_pointwise (n : ℕ) (a b c d e : ℝ)
    (hb1 : ∀ j : ℕ, b - 1 + (j : ℝ) ≠ 0) (hab : 0 < 1 + a - b) (hac : 0 < 1 + a - c)
    (had : 0 < 1 + a - d) (hae : 0 < 1 + a - e) (hs : 1 + 2 * a - b - c - d - e ≠ 0) :
    (a + 2 * (n : ℝ)) * tau n a b c d e -
      (-(1 + a - b - c) * (1 + a - b - d) * (1 + a - b - e) /
        ((b - 1) * (1 + a - b) * (1 + 2 * a - b - c - d - e))) *
        (a + 2 * (n : ℝ)) * tau n a (b - 1) c d e =
      ((a - c + (n : ℝ)) * (a - d + (n : ℝ)) * (a - e + (n : ℝ)) /
        ((1 + 2 * a - b - c - d - e) * (b + (n : ℝ) - 1))) * tau n a b c d e -
      ((a - c + ((n + 1 : ℕ) : ℝ)) * (a - d + ((n + 1 : ℕ) : ℝ)) * (a - e + ((n + 1 : ℕ) : ℝ)) /
        ((1 + 2 * a - b - c - d - e) * (b + ((n + 1 : ℕ) : ℝ) - 1))) * tau (n + 1) a b c d e := by
  rw [tau_shiftD n a b c d e hb1 hab, tau_succ n a b c d e]
  set T : ℝ := tau n a b c d e
  set s : ℝ := 1 + 2 * a - b - c - d - e
  have h1 : 1 + a - b + (n : ℝ) ≠ 0 := by positivity
  have h2 : 1 + a - c + (n : ℝ) ≠ 0 := by positivity
  have h3 : 1 + a - d + (n : ℝ) ≠ 0 := by positivity
  have h4 : 1 + a - e + (n : ℝ) ≠ 0 := by positivity
  have h5 : b - 1 ≠ 0 := by simpa using hb1 0
  have h6 : b - 1 + (n : ℝ) ≠ 0 := hb1 n
  have h6' : b + (n : ℝ) - 1 ≠ 0 := by rwa [sub_add_eq_add_sub] at h6
  have h7 : b + ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
    have := hb1 (n + 1)
    rwa [sub_add_eq_add_sub] at this
  push_cast at h7 ⊢
  have hL :
      (-(1 + a - b - c) * (1 + a - b - d) * (1 + a - b - e) / ((b - 1) * (1 + a - b) * s)) *
        (a + 2 * (n : ℝ)) *
        (T * (((b - 1) / (b - 1 + (n : ℝ))) * ((1 + a - b) / (1 + a - b + (n : ℝ))))) =
      T * (-(1 + a - b - c) * (1 + a - b - d) * (1 + a - b - e) * (a + 2 * (n : ℝ)) /
        (s * (b - 1 + (n : ℝ)) * (1 + a - b + (n : ℝ)))) := by
    field_simp [hab.ne', hs, h1, h5, h6]
  have hR :
      ((a - c + ((n : ℝ) + 1)) * (a - d + ((n : ℝ) + 1)) * (a - e + ((n : ℝ) + 1)) /
          (s * (b + ((n : ℝ) + 1) - 1))) *
        (T * ((b + (n : ℝ)) * (c + (n : ℝ)) * (d + (n : ℝ)) * (e + (n : ℝ)) /
          ((1 + a - b + (n : ℝ)) * (1 + a - c + (n : ℝ)) *
            (1 + a - d + (n : ℝ)) * (1 + a - e + (n : ℝ))))) =
      T * ((c + (n : ℝ)) * (d + (n : ℝ)) * (e + (n : ℝ)) / (s * (1 + a - b + (n : ℝ)))) := by
    have e1 : a - c + ((n : ℝ) + 1) = 1 + a - c + (n : ℝ) := by ring
    have e2 : a - d + ((n : ℝ) + 1) = 1 + a - d + (n : ℝ) := by ring
    have e3 : a - e + ((n : ℝ) + 1) = 1 + a - e + (n : ℝ) := by ring
    have e4 : b + ((n : ℝ) + 1) - 1 = b + (n : ℝ) := by ring
    rw [e1, e2, e3, e4]
    have h7' : b + (n : ℝ) ≠ 0 := by rwa [e4] at h7
    field_simp [hs, h1, h2, h3, h4, h7']
  rw [hL, hR]
  have h6eq : b + (n : ℝ) - 1 = b - 1 + (n : ℝ) := by ring
  rw [h6eq]
  have hcoeff :
      (a + 2 * (n : ℝ)) -
        -(1 + a - b - c) * (1 + a - b - d) * (1 + a - b - e) * (a + 2 * (n : ℝ)) /
          (s * (b - 1 + (n : ℝ)) * (1 + a - b + (n : ℝ))) =
      (a - c + (n : ℝ)) * (a - d + (n : ℝ)) * (a - e + (n : ℝ)) / (s * (b - 1 + (n : ℝ))) -
        (c + (n : ℝ)) * (d + (n : ℝ)) * (e + (n : ℝ)) / (s * (1 + a - b + (n : ℝ))) := by
    field_simp [hs, h1, h6]
    simp only [s]
    ring
  linear_combination T * hcoeff

private lemma shiftA_eq {a b c d e : ℝ}
    (hb : b ≠ 0) (hab : 0 < 1 + a - b) (hac : 0 < 1 + a - c)
    (had : 0 < 1 + a - d) (hae : 0 < 1 + a - e) (hs : 1 + 2 * a - b - c - d - e ≠ 0)
    (hs1 : Summable (fun n : ℕ => (a + 2 * (n : ℝ)) * tau n a b c d e))
    (hs2 : Summable (fun n : ℕ => ((a + 1) + 2 * (n : ℝ)) * tau n (a + 1) (b + 1) c d e))
    (hH : Tendsto (fun n : ℕ =>
      ((a - b + (n : ℝ)) * (1 + 2 * a - c - d - e + (n : ℝ)) / (1 + 2 * a - b - c - d - e)) *
        tau n a b c d e) atTop (𝓝 0)) :
    Omega a b c d e =
      ((a - b) * (1 + 2 * a - c - d - e) / (1 + 2 * a - b - c - d - e)) +
      (b * (1 + a - c - d) * (1 + a - c - e) * (1 + a - d - e) /
        ((1 + a - c) * (1 + a - d) * (1 + a - e) * (1 + 2 * a - b - c - d - e))) *
        Omega (a + 1) (b + 1) c d e := by
  set M := b * (1 + a - c - d) * (1 + a - c - e) * (1 + a - d - e) /
    ((1 + a - c) * (1 + a - d) * (1 + a - e) * (1 + 2 * a - b - c - d - e))
  have h := tsum_sub_telescope hs1 (hs2.mul_left M)
    (fun n => by
      simpa [M, mul_assoc] using shiftA_pointwise n a b c d e hb hab hac had hae hs) hH
  rw [tsum_mul_left] at h
  have h0 : ((a - b + ((0 : ℕ) : ℝ)) * (1 + 2 * a - c - d - e + ((0 : ℕ) : ℝ)) /
      (1 + 2 * a - b - c - d - e)) * tau 0 a b c d e =
      (a - b) * (1 + 2 * a - c - d - e) / (1 + 2 * a - b - c - d - e) := by
    simp [tau, poch]
  rw [h0] at h
  unfold Omega
  linarith

private lemma shiftD_eq {a b c d e : ℝ}
    (hb1 : ∀ j : ℕ, b - 1 + (j : ℝ) ≠ 0) (hab : 0 < 1 + a - b) (hac : 0 < 1 + a - c)
    (had : 0 < 1 + a - d) (hae : 0 < 1 + a - e) (hs : 1 + 2 * a - b - c - d - e ≠ 0)
    (hs1 : Summable (fun n : ℕ => (a + 2 * (n : ℝ)) * tau n a b c d e))
    (hs2 : Summable (fun n : ℕ => (a + 2 * (n : ℝ)) * tau n a (b - 1) c d e))
    (hH : Tendsto (fun n : ℕ =>
      ((a - c + (n : ℝ)) * (a - d + (n : ℝ)) * (a - e + (n : ℝ)) /
        ((1 + 2 * a - b - c - d - e) * (b + (n : ℝ) - 1))) * tau n a b c d e) atTop (𝓝 0)) :
    Omega a b c d e =
      ((a - c) * (a - d) * (a - e) / ((1 + 2 * a - b - c - d - e) * (b - 1))) +
      (-(1 + a - b - c) * (1 + a - b - d) * (1 + a - b - e) /
        ((b - 1) * (1 + a - b) * (1 + 2 * a - b - c - d - e))) *
        Omega a (b - 1) c d e := by
  set M := -(1 + a - b - c) * (1 + a - b - d) * (1 + a - b - e) /
    ((b - 1) * (1 + a - b) * (1 + 2 * a - b - c - d - e))
  have h := tsum_sub_telescope hs1 (hs2.mul_left M)
    (fun n => by
      simpa [M, mul_assoc] using shiftD_pointwise n a b c d e hb1 hab hac had hae hs) hH
  rw [tsum_mul_left] at h
  have h0 : ((a - c + ((0 : ℕ) : ℝ)) * (a - d + ((0 : ℕ) : ℝ)) * (a - e + ((0 : ℕ) : ℝ)) /
      ((1 + 2 * a - b - c - d - e) * (b + ((0 : ℕ) : ℝ) - 1))) * tau 0 a b c d e =
      (a - c) * (a - d) * (a - e) / ((1 + 2 * a - b - c - d - e) * (b - 1)) := by
    simp [tau, poch]
  rw [h0] at h
  unfold Omega
  linarith

private lemma Omega_swap_bc (a b c d e : ℝ) : Omega a b c d e = Omega a c b d e := by
  unfold Omega tau; congr 1; ext n; ring

private lemma Omega_swap_bd (a b c d e : ℝ) : Omega a b c d e = Omega a d c b e := by
  unfold Omega tau; congr 1; ext n; ring

private lemma half_sub_nat_add_ne_zero (k j : ℕ) :
    ((1 / 2 : ℝ) - (k : ℝ)) - 1 + (j : ℝ) ≠ 0 := by
  intro h
  have h2 : (2 * (j : ℤ) - 2 * (k : ℤ) - 1 : ℤ) = 0 := by
    have hR : ((2 * (j : ℤ) - 2 * (k : ℤ) - 1 : ℤ) : ℝ) = 0 := by
      push_cast; linarith
    exact_mod_cast hR
  omega

private lemma tauB0_bound (k n : ℕ) :
    |tau n (1 + 2 * (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1| ≤
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1)) ^ 2 *
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1)) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  unfold tau
  have e1 : 1 + (1 + 2 * x) - (1 / 2 + x) = (1 / 2 + x) + 1 := by ring
  have e2 : 1 + (1 + 2 * x) - (1 / 2 - x) = 3 / 2 + 3 * x := by ring
  have e3 : 1 + (1 + 2 * x) - 1 = 1 + 2 * x := by ring
  rw [e1, e2, e3]
  have hsplit :
      poch (1 / 2 + x) n * poch (1 / 2 + x) n * poch (1 / 2 - x) n * poch 1 n /
          (poch (1 / 2 + x + 1) n * poch (1 / 2 + x + 1) n *
            poch (3 / 2 + 3 * x) n * poch (1 + 2 * x) n) =
        (poch (1 / 2 + x) n / poch (1 / 2 + x + 1) n) ^ 2 *
          (poch (1 / 2 - x) n / poch (3 / 2 + 3 * x) n) *
          (poch 1 n / poch (1 + 2 * x) n) := by
    rw [div_pow, div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  rw [hsplit, abs_mul, abs_mul, abs_pow, poch_div_add_one (by positivity) n]
  have hr1 : |(1 / 2 + x) / (1 / 2 + x + (n : ℝ))| = (2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1) := by
    rw [abs_of_pos (by positivity)]
    have h1 : (0 : ℝ) < 1 / 2 + x + (n : ℝ) := by positivity
    have h2 : (0 : ℝ) < 2 * x + 2 * (n : ℝ) + 1 := by positivity
    field_simp [h1.ne', h2.ne']; ring
  rw [hr1]
  have hmid : |poch (1 / 2 - x) n / poch (3 / 2 + 3 * x) n| ≤
      (2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1) := by
    clear hr1 hsplit e1 e2 e3
    induction n with
    | zero => simp [poch]; rw [div_self (by positivity)]
    | succ m ih =>
      rw [poch_succ, poch_succ]
      have h1 : poch (1 / 2 - x) m * (1 / 2 - x + (m : ℝ)) /
          (poch (3 / 2 + 3 * x) m * (3 / 2 + 3 * x + (m : ℝ))) =
          (poch (1 / 2 - x) m / poch (3 / 2 + 3 * x) m) *
          ((1 / 2 - x + (m : ℝ)) / (3 / 2 + 3 * x + (m : ℝ))) := by
        rw [div_mul_div_comm]
      have habs : |(1 / 2 - x + (m : ℝ)) / (3 / 2 + 3 * x + (m : ℝ))| =
          |1 / 2 - x + (m : ℝ)| / (3 / 2 + 3 * x + (m : ℝ)) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 3 / 2 + 3 * x + (m : ℝ))]
      rw [h1, abs_mul, habs]
      have hstep : |1 / 2 - x + (m : ℝ)| / (3 / 2 + 3 * x + (m : ℝ)) ≤
          (2 * x + 2 * (m : ℝ) + 1) / (2 * x + 2 * ((m + 1 : ℕ) : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have hmul_abs : |1 / 2 - x + (m : ℝ)| * (2 * x + 2 * ((m : ℝ) + 1) + 1) =
            |(1 / 2 - x + (m : ℝ)) * (2 * x + 2 * ((m : ℝ) + 1) + 1)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * x + 2 * ((m : ℝ) + 1) + 1)]
        rw [hmul_abs, abs_le]
        constructor <;> nlinarith
      calc |poch (1 / 2 - x) m / poch (3 / 2 + 3 * x) m| *
              (|1 / 2 - x + (m : ℝ)| / (3 / 2 + 3 * x + (m : ℝ)))
          ≤ ((2 * x + 1) / (2 * x + 2 * (m : ℝ) + 1)) *
              ((2 * x + 2 * (m : ℝ) + 1) / (2 * x + 2 * ((m + 1 : ℕ) : ℝ) + 1)) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = (2 * x + 1) / (2 * x + 2 * ((m + 1 : ℕ) : ℝ) + 1) := by
            have hne1 : (2 * x + 2 * (m : ℝ) + 1 : ℝ) ≠ 0 := by positivity
            have hne2 : (2 * x + 2 * ((m + 1 : ℕ) : ℝ) + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hne1, hne2]
  have hlast : |poch 1 n / poch (1 + 2 * x) n| ≤ 1 := by
    rw [abs_of_pos (div_pos (poch_pos (by norm_num) n) (poch_pos (by positivity) n))]
    exact (div_le_one (poch_pos (by positivity) n)).mpr (poch_mono (by norm_num) (by linarith) n)
  calc ((2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1)) ^ 2 *
          |poch (1 / 2 - x) n / poch (3 / 2 + 3 * x) n| * |poch 1 n / poch (1 + 2 * x) n|
      ≤ ((2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1)) ^ 2 *
          ((2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1)) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hmid (sq_nonneg _)) hlast (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

private lemma tauB1_bound (k n : ℕ) :
    |tau n (2 + 2 * (k : ℝ)) (3 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1| ≤
      ((1 / 2 + (k : ℝ)) * (3 / 2 + (k : ℝ)) / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2))) *
        (1 / ((n : ℝ) + 1)) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  unfold tau
  have e1 : 1 + (2 + 2 * x) - (3 / 2 + x) = 3 / 2 + x := by ring
  have e2 : 1 + (2 + 2 * x) - (1 / 2 + x) = (1 / 2 + x) + 2 := by ring
  have e3 : 1 + (2 + 2 * x) - (1 / 2 - x) = 5 / 2 + 3 * x := by ring
  have e4 : 1 + (2 + 2 * x) - 1 = 2 + 2 * x := by ring
  rw [e1, e2, e3, e4]
  have hne : poch (3 / 2 + x) n ≠ 0 := (poch_pos (by positivity) n).ne'
  have hsplit :
      poch (3 / 2 + x) n * poch (1 / 2 + x) n * poch (1 / 2 - x) n * poch 1 n /
          (poch (3 / 2 + x) n * poch ((1 / 2 + x) + 2) n *
            poch (5 / 2 + 3 * x) n * poch (2 + 2 * x) n) =
        (poch (1 / 2 + x) n / poch ((1 / 2 + x) + 2) n) *
          (poch (1 / 2 - x) n / poch (5 / 2 + 3 * x) n) *
          (poch 1 n / poch (2 + 2 * x) n) := by
    have hfac :
        poch (3 / 2 + x) n * poch (1 / 2 + x) n * poch (1 / 2 - x) n * poch 1 n /
            (poch (3 / 2 + x) n * poch ((1 / 2 + x) + 2) n *
              poch (5 / 2 + 3 * x) n * poch (2 + 2 * x) n) =
          (poch (3 / 2 + x) n / poch (3 / 2 + x) n) *
            ((poch (1 / 2 + x) n / poch ((1 / 2 + x) + 2) n) *
              (poch (1 / 2 - x) n / poch (5 / 2 + 3 * x) n) *
              (poch 1 n / poch (2 + 2 * x) n)) := by
      symm
      rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
      congr 1 <;> ring
    rw [hfac, div_self hne, one_mul]
  rw [hsplit, abs_mul, abs_mul, poch_div_add_two (by positivity) n]
  have hc1 : |(1 / 2 + x) * (1 / 2 + x + 1) / ((1 / 2 + x + (n : ℝ)) * (1 / 2 + x + 1 + (n : ℝ)))| ≤
      (1 / 2 + x) * (3 / 2 + x) / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2)) := by
    rw [abs_of_pos (by positivity)]
    have hnum : (1 / 2 + x) * (1 / 2 + x + 1) = (1 / 2 + x) * (3 / 2 + x) := by ring
    rw [hnum]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  have hmid : |poch (1 / 2 - x) n / poch (5 / 2 + 3 * x) n| ≤ 1 :=
    abs_poch_div_le_one (by positivity) (fun j => by rw [abs_le]; constructor <;> linarith) n
  have hlast : |poch 1 n / poch (2 + 2 * x) n| ≤ 1 / ((n : ℝ) + 1) := by
    rw [abs_of_pos (div_pos (poch_pos (by norm_num) n) (poch_pos (by positivity) n))]
    refine (div_le_div_of_nonneg_left (poch_pos (by norm_num) n).le (poch_pos (by norm_num) n)
      (poch_mono (by norm_num) (by linarith : (2 : ℝ) ≤ 2 + 2 * x) n)).trans ?_
    have h2 : poch 1 n / poch (1 + 1 : ℝ) n = 1 / (1 + (n : ℝ)) := poch_div_add_one (by norm_num) n
    have h2' : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h2'] at h2; rw [h2]; ring_nf; rfl
  calc _ ≤ ((1 / 2 + x) * (3 / 2 + x) / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2))) * 1 * (1 / ((n : ℝ) + 1)) :=
        mul_le_mul (mul_le_mul hc1 hmid (abs_nonneg _) (by positivity)) hlast (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma tauB2_bound (k n : ℕ) :
    |tau n (3 + 2 * (k : ℝ)) (3 / 2 + (k : ℝ)) (3 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1| ≤
      ((3 / 2 + (k : ℝ)) / ((n : ℝ) + 3 / 2)) ^ 2 * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  unfold tau
  have e1 : 1 + (3 + 2 * x) - (3 / 2 + x) = (3 / 2 + x) + 1 := by ring
  have e2 : 1 + (3 + 2 * x) - (1 / 2 - x) = 7 / 2 + 3 * x := by ring
  have e3 : 1 + (3 + 2 * x) - 1 = 3 + 2 * x := by ring
  rw [e1, e2, e3]
  have hsplit :
      poch (3 / 2 + x) n * poch (3 / 2 + x) n * poch (1 / 2 - x) n * poch 1 n /
          (poch (3 / 2 + x + 1) n * poch (3 / 2 + x + 1) n *
            poch (7 / 2 + 3 * x) n * poch (3 + 2 * x) n) =
        (poch (3 / 2 + x) n / poch (3 / 2 + x + 1) n) ^ 2 *
          (poch (1 / 2 - x) n / poch (7 / 2 + 3 * x) n) *
          (poch 1 n / poch (3 + 2 * x) n) := by
    rw [div_pow, div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  rw [hsplit, abs_mul, abs_mul, abs_pow, poch_div_add_one (by positivity) n]
  have hc1 : |(3 / 2 + x) / (3 / 2 + x + (n : ℝ))| ≤ (3 / 2 + x) / ((n : ℝ) + 3 / 2) := by
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hmid : |poch (1 / 2 - x) n / poch (7 / 2 + 3 * x) n| ≤ 1 :=
    abs_poch_div_le_one (by positivity) (fun j => by rw [abs_le]; constructor <;> linarith) n
  have hlast : |poch 1 n / poch (3 + 2 * x) n| ≤ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [abs_of_pos (div_pos (poch_pos (by norm_num) n) (poch_pos (by positivity) n))]
    refine (div_le_div_of_nonneg_left (poch_pos (by norm_num) n).le (poch_pos (by norm_num) n)
      (poch_mono (by norm_num) (by linarith : (3 : ℝ) ≤ 3 + 2 * x) n)).trans ?_
    have h2 := poch_div_add_two (x := (1 : ℝ)) (by norm_num) n
    have h2' : (1 + 2 : ℝ) = 3 := by norm_num
    rw [h2'] at h2; rw [h2]; ring_nf; rfl
  have hsq : |(3 / 2 + x) / (3 / 2 + x + (n : ℝ))| ^ 2 ≤ ((3 / 2 + x) / ((n : ℝ) + 3 / 2)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hc1 2
  calc _ ≤ ((3 / 2 + x) / ((n : ℝ) + 3 / 2)) ^ 2 * 1 * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
        mul_le_mul (mul_le_mul hsq hmid (abs_nonneg _) (sq_nonneg _)) hlast (abs_nonneg _) (by positivity)
    _ = _ := by ring

private noncomputable def omegaB (k : ℕ) : ℝ :=
  Omega (1 + 2 * (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1

private noncomputable def CB (k : ℕ) : ℝ :=
  let x : ℝ := k
  (2 * x + 1) * (4 * x + 1) / (6 * x + 1) +
    ((2 * x + 1) / (3 * (2 * x + 3))) * (2 * (2 * x + 3) / 3) +
    ((2 * x + 1) / (3 * (2 * x + 3))) *
      ((2 * x + 1) ^ 3 / (2 * (x + 1) * (2 * x + 3) * (6 * x + 5))) *
      (-2 * (x + 1) * (2 * x + 3) ^ 2 / ((2 * x + 1) * (6 * x + 5)))

private lemma omegaB0_summable_and_H (k : ℕ) :
    Summable (fun n : ℕ => ((1 + 2 * (k : ℝ)) + 2 * (n : ℝ)) *
      tau n (1 + 2 * (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1) ∧
    Tendsto (fun n : ℕ =>
      (((1 + 2 * (k : ℝ)) - (1 / 2 + (k : ℝ)) + (n : ℝ)) *
        (1 + 2 * (1 + 2 * (k : ℝ)) - (1 / 2 + (k : ℝ)) - (1 / 2 - (k : ℝ)) - 1 + (n : ℝ)) /
        (1 + 2 * (1 + 2 * (k : ℝ)) - (1 / 2 + (k : ℝ)) - (1 / 2 + (k : ℝ)) - (1 / 2 - (k : ℝ)) - 1)) *
      tau n (1 + 2 * (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1)
      atTop (𝓝 0) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have h1 : ∀ n : ℕ, ‖((1 + 2 * x) + 2 * (n : ℝ)) *
      tau n (1 + 2 * x) (1 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1‖ ≤
      (2 * x + 1) ^ 3 * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (tauB0_bound k n) (by positivity)).trans ?_
    have hcancel :
        ((1 + 2 * x) + 2 * (n : ℝ)) *
          (((2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1)) ^ 2 *
            ((2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1))) =
        (2 * x + 1) ^ 3 / (2 * x + 2 * (n : ℝ) + 1) ^ 2 := by
      have hne : (2 * x + 2 * (n : ℝ) + 1 : ℝ) ≠ 0 := by positivity
      rw [div_pow, div_mul_div_comm, mul_div_assoc]
      field_simp [hne]; ring
    rw [hcancel, mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  refine ⟨Summable.of_norm_bounded (summable_inv_sq_succ.mul_left _) h1, ?_⟩
  have hH_le : ∀ n : ℕ, ‖(((1 + 2 * x) - (1 / 2 + x) + (n : ℝ)) *
        (1 + 2 * (1 + 2 * x) - (1 / 2 + x) - (1 / 2 - x) - 1 + (n : ℝ)) /
        (1 + 2 * (1 + 2 * x) - (1 / 2 + x) - (1 / 2 + x) - (1 / 2 - x) - 1)) *
      tau n (1 + 2 * x) (1 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1‖ ≤
      ((2 * x + 1) ^ 3 * (2 * x + 2) / (1 / 2 + 3 * x)) * (1 / ((n : ℝ) + 1)) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul]
    have hsimp : (1 + 2 * x) - (1 / 2 + x) + (n : ℝ) = (2 * x + 2 * (n : ℝ) + 1) / 2 := by ring
    have hsimp2 : 1 + 2 * (1 + 2 * x) - (1 / 2 + x) - (1 / 2 - x) - 1 + (n : ℝ) = 1 + 4 * x + (n : ℝ) := by ring
    have hsimp3 : 1 + 2 * (1 + 2 * x) - (1 / 2 + x) - (1 / 2 + x) - (1 / 2 - x) - 1 = 1 / 2 + 3 * x := by ring
    rw [hsimp, hsimp2, hsimp3, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (tauB0_bound k n) (by positivity)).trans ?_
    have hne : (2 * x + 2 * (n : ℝ) + 1 : ℝ) ≠ 0 := by positivity
    have hne2 : (1 / 2 + 3 * x : ℝ) ≠ 0 := by positivity
    have hrew :
        ((2 * x + 2 * (n : ℝ) + 1) / 2 * (1 + 4 * x + (n : ℝ)) / (1 / 2 + 3 * x)) *
          (((2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1)) ^ 2 * ((2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1))) =
        (2 * x + 1) ^ 3 * (1 + 4 * x + (n : ℝ)) / (2 * (1 / 2 + 3 * x) * (2 * x + 2 * (n : ℝ) + 1) ^ 2) := by
      rw [div_pow, div_mul_div_comm]
      field_simp [hne, hne2]
    rw [hrew, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have hbound : 1 + 4 * x + (n : ℝ) ≤ (2 * x + 2) * (2 * x + 2 * (n : ℝ) + 1) := by nlinarith
    have h2 : (1 / 2 + 3 * x) * ((n : ℝ) + 1) ≤ 2 * (1 / 2 + 3 * x) * (2 * x + 2 * (n : ℝ) + 1) := by nlinarith
    have h3 := mul_le_mul hbound h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * x + 1) 3)
    linarith
  have ht0 : Tendsto (fun n : ℕ => ((2 * x + 1) ^ 3 * (2 * x + 2) / (1 / 2 + 3 * x)) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((2 * x + 1) ^ 3 * (2 * x + 2) / (1 / 2 + 3 * x))
  exact squeeze_zero_norm hH_le ht0

private lemma omegaB1_summable_and_H (k : ℕ) :
    Summable (fun n : ℕ => ((2 + 2 * (k : ℝ)) + 2 * (n : ℝ)) *
      tau n (2 + 2 * (k : ℝ)) (3 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1) ∧
    Tendsto (fun n : ℕ =>
      (((2 + 2 * (k : ℝ)) - (1 / 2 + (k : ℝ)) + (n : ℝ)) *
        (1 + 2 * (2 + 2 * (k : ℝ)) - (3 / 2 + (k : ℝ)) - (1 / 2 - (k : ℝ)) - 1 + (n : ℝ)) /
        (1 + 2 * (2 + 2 * (k : ℝ)) - (1 / 2 + (k : ℝ)) - (3 / 2 + (k : ℝ)) - (1 / 2 - (k : ℝ)) - 1)) *
      tau n (2 + 2 * (k : ℝ)) (3 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1)
      atTop (𝓝 0) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have hterm : ∀ n : ℕ, ‖((2 + 2 * x) + 2 * (n : ℝ)) *
      tau n (2 + 2 * x) (3 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1‖ ≤
      (4 * (2 + 2 * x) * (1 / 2 + x) * (3 / 2 + x)) * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (tauB1_bound k n) (by positivity)).trans ?_
    have hden1 : (0 : ℝ) < ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) * ((n : ℝ) + 1) := by positivity
    have hden2 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have hlin : (2 + 2 * x + 2 * (n : ℝ)) ≤ (2 + 2 * x) * ((n : ℝ) + 1) := by nlinarith
    have h2 : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
    have h3 : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + 3 / 2 := by linarith
    have hmul : ((n : ℝ) + 1) ^ 2 / 4 ≤ ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) := by nlinarith
    calc (2 + 2 * x + 2 * (n : ℝ)) *
            (((1 / 2 + x) * (3 / 2 + x) / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2))) * (1 / ((n : ℝ) + 1)))
        ≤ ((2 + 2 * x) * ((n : ℝ) + 1)) *
            (((1 / 2 + x) * (3 / 2 + x) / (((n : ℝ) + 1) ^ 2 / 4)) * (1 / ((n : ℝ) + 1))) := by
          refine mul_le_mul hlin ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hmul) (by positivity)
      _ = 4 * (2 + 2 * x) * (1 / 2 + x) * (3 / 2 + x) * (1 / ((n : ℝ) + 1) ^ 2) := by
          have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hn]
  refine ⟨Summable.of_norm_bounded (summable_inv_sq_succ.mul_left _) hterm, ?_⟩
  have hH_le : ∀ n : ℕ, ‖(((2 + 2 * x) - (1 / 2 + x) + (n : ℝ)) *
        (1 + 2 * (2 + 2 * x) - (3 / 2 + x) - (1 / 2 - x) - 1 + (n : ℝ)) /
        (1 + 2 * (2 + 2 * x) - (1 / 2 + x) - (3 / 2 + x) - (1 / 2 - x) - 1)) *
      tau n (2 + 2 * x) (3 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1‖ ≤
      (4 * (3 / 2 + x) * (2 + 4 * x) * (1 / 2 + x) * (3 / 2 + x) / (3 / 2 + 3 * x)) *
        (1 / ((n : ℝ) + 1)) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul]
    have e1 : (2 + 2 * x) - (1 / 2 + x) + (n : ℝ) = 3 / 2 + x + (n : ℝ) := by ring
    have e2 : 1 + 2 * (2 + 2 * x) - (3 / 2 + x) - (1 / 2 - x) - 1 + (n : ℝ) = 2 + 4 * x + (n : ℝ) := by ring
    have e3 : 1 + 2 * (2 + 2 * x) - (1 / 2 + x) - (3 / 2 + x) - (1 / 2 - x) - 1 = 3 / 2 + 3 * x := by ring
    rw [e1, e2, e3, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (tauB1_bound k n) (by positivity)).trans ?_
    have hmul : ((n : ℝ) + 1) ^ 2 / 4 ≤ ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) := by nlinarith
    have ha : 3 / 2 + x + (n : ℝ) ≤ (3 / 2 + x) * ((n : ℝ) + 1) := by nlinarith
    have hb : 2 + 4 * x + (n : ℝ) ≤ (2 + 4 * x) * ((n : ℝ) + 1) := by nlinarith
    calc ((3 / 2 + x + (n : ℝ)) * (2 + 4 * x + (n : ℝ)) / (3 / 2 + 3 * x)) *
            (((1 / 2 + x) * (3 / 2 + x) / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2))) * (1 / ((n : ℝ) + 1)))
        ≤ (((3 / 2 + x) * ((n : ℝ) + 1)) * ((2 + 4 * x) * ((n : ℝ) + 1)) / (3 / 2 + 3 * x)) *
            (((1 / 2 + x) * (3 / 2 + x) / (((n : ℝ) + 1) ^ 2 / 4)) * (1 / ((n : ℝ) + 1))) := by
          refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul ha hb (by positivity) (by positivity)) (by positivity))
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hmul) (by positivity))
            (by positivity) (by positivity)
      _ = (4 * (3 / 2 + x) * (2 + 4 * x) * (1 / 2 + x) * (3 / 2 + x) / (3 / 2 + 3 * x)) *
            (1 / ((n : ℝ) + 1)) := by
          have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hs : (3 / 2 + 3 * x : ℝ) ≠ 0 := by positivity
          field_simp [hn, hs]
  exact squeeze_zero_norm hH_le (by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _)

private lemma omegaB2_summable_and_H (k : ℕ) :
    Summable (fun n : ℕ => ((3 + 2 * (k : ℝ)) + 2 * (n : ℝ)) *
      tau n (3 + 2 * (k : ℝ)) (3 / 2 + (k : ℝ)) (3 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1) ∧
    Tendsto (fun n : ℕ =>
      (((3 + 2 * (k : ℝ)) - (3 / 2 + (k : ℝ)) + (n : ℝ)) *
        ((3 + 2 * (k : ℝ)) - (3 / 2 + (k : ℝ)) + (n : ℝ)) *
        ((3 + 2 * (k : ℝ)) - 1 + (n : ℝ)) /
        ((1 + 2 * (3 + 2 * (k : ℝ)) - (1 / 2 - (k : ℝ)) - (3 / 2 + (k : ℝ)) - (3 / 2 + (k : ℝ)) - 1) *
          ((1 / 2 - (k : ℝ)) + (n : ℝ) - 1))) *
      tau n (3 + 2 * (k : ℝ)) (3 / 2 + (k : ℝ)) (3 / 2 + (k : ℝ)) (1 / 2 - (k : ℝ)) 1)
      atTop (𝓝 0) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have hterm : ∀ n : ℕ, ‖((3 + 2 * x) + 2 * (n : ℝ)) *
      tau n (3 + 2 * x) (3 / 2 + x) (3 / 2 + x) (1 / 2 - x) 1‖ ≤
      (2 * (3 + 2 * x) * (3 / 2 + x) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (tauB2_bound k n) (by positivity)).trans ?_
    have hlin : 3 + 2 * x + 2 * (n : ℝ) ≤ (3 + 2 * x) * ((n : ℝ) + 1) := by nlinarith
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 3 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
    calc (3 + 2 * x + 2 * (n : ℝ)) *
            (((3 / 2 + x) / ((n : ℝ) + 3 / 2)) ^ 2 * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))))
        ≤ ((3 + 2 * x) * ((n : ℝ) + 1)) *
            (((3 / 2 + x) ^ 2 / ((n : ℝ) + 1) ^ 2) * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 1)))) := by
          refine mul_le_mul hlin ?_ (by positivity) (by positivity)
          rw [div_pow]
          exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
            (div_le_div_of_nonneg_left (by positivity) (by positivity) h2) (by positivity) (by positivity)
      _ ≤ (2 * (3 + 2 * x) * (3 / 2 + x) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          rw [mul_one_div]
          have hrew :
              ((3 + 2 * x) * ((n : ℝ) + 1)) *
                (((3 / 2 + x) ^ 2 / ((n : ℝ) + 1) ^ 2) * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 1)))) =
              (2 * (3 + 2 * x) * (3 / 2 + x) ^ 2) / ((n : ℝ) + 1) ^ 3 := by
            field_simp [hn.ne']
          rw [hrew]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  refine ⟨Summable.of_norm_bounded (summable_inv_sq_succ.mul_left _) hterm, ?_⟩
  -- For H_D at B2: for n >= k + 2, (1/2 - k) + n - 1 >= 1/2, so |H_D(n)| <= C / (n + 1)!
  set C : ℝ := 4 * (3 / 2 + x) ^ 4 * (2 + 2 * x) / (5 / 2 + 3 * x)
  have hH_ev : ∀ᶠ n : ℕ in atTop,
      ‖(((3 + 2 * x) - (3 / 2 + x) + (n : ℝ)) *
        ((3 + 2 * x) - (3 / 2 + x) + (n : ℝ)) *
        ((3 + 2 * x) - 1 + (n : ℝ)) /
        ((1 + 2 * (3 + 2 * x) - (1 / 2 - x) - (3 / 2 + x) - (3 / 2 + x) - 1) *
          ((1 / 2 - x) + (n : ℝ) - 1))) *
      tau n (3 + 2 * x) (3 / 2 + x) (3 / 2 + x) (1 / 2 - x) 1‖ ≤ C * (1 / ((n : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop (k + 2)] with n hn
    have hnx : x + 2 ≤ (n : ℝ) := by
      simpa [x] using (show (k : ℝ) + 2 ≤ (n : ℝ) by exact_mod_cast hn)
    rw [Real.norm_eq_abs, abs_mul]
    have e1 : (3 + 2 * x) - (3 / 2 + x) + (n : ℝ) = 3 / 2 + x + (n : ℝ) := by ring
    have e2 : (3 + 2 * x) - 1 + (n : ℝ) = 2 + 2 * x + (n : ℝ) := by ring
    have e3 : 1 + 2 * (3 + 2 * x) - (1 / 2 - x) - (3 / 2 + x) - (3 / 2 + x) - 1 = 5 / 2 + 3 * x := by ring
    have hd_pos : (1 / 2 : ℝ) ≤ (1 / 2 - x) + (n : ℝ) - 1 := by linarith
    rw [e1, e2, e3, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (tauB2_bound k n) (by positivity)).trans ?_
    have ha : 3 / 2 + x + (n : ℝ) ≤ (3 / 2 + x) * ((n : ℝ) + 1) := by nlinarith
    have hb : 2 + 2 * x + (n : ℝ) ≤ (2 + 2 * x) * ((n : ℝ) + 1) := by nlinarith
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 3 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
    have hfrac :
        (3 / 2 + x + (n : ℝ)) * (3 / 2 + x + (n : ℝ)) * (2 + 2 * x + (n : ℝ)) /
          ((5 / 2 + 3 * x) * (1 / 2 - x + (n : ℝ) - 1)) ≤
        ((3 / 2 + x) * ((n : ℝ) + 1)) * ((3 / 2 + x) * ((n : ℝ) + 1)) * ((2 + 2 * x) * ((n : ℝ) + 1)) /
          ((5 / 2 + 3 * x) * (1 / 2)) := by
      refine div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul ha ha (by positivity) (by positivity)) hb (by positivity) (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_left hd_pos (by positivity))
    calc _ ≤ (((3 / 2 + x) * ((n : ℝ) + 1)) * ((3 / 2 + x) * ((n : ℝ) + 1)) *
              ((2 + 2 * x) * ((n : ℝ) + 1)) / ((5 / 2 + 3 * x) * (1 / 2))) *
            (((3 / 2 + x) ^ 2 / ((n : ℝ) + 1) ^ 2) * (2 / ((n : ℝ) + 1) ^ 2)) := by
          refine mul_le_mul hfrac ?_ (by positivity) (by positivity)
          rw [div_pow]
          exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
            (div_le_div_of_nonneg_left (by positivity) (by positivity) h2) (by positivity) (by positivity)
      _ = C * (1 / ((n : ℝ) + 1)) := by
          simp only [C]
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hs : (5 / 2 + 3 * x : ℝ) ≠ 0 := by positivity
          field_simp [hn1, hs]; ring
  exact squeeze_zero_norm' hH_ev (by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C)

private lemma omegaB_step (k : ℕ) :
    omegaB k = CB k + Mstep k * omegaB (k + 1) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have hs0 := omegaB0_summable_and_H k
  have hs1 := omegaB1_summable_and_H k
  have hs2 := omegaB2_summable_and_H k
  have hs3 := omegaB0_summable_and_H (k + 1)
  have hstep1 :
      Omega (1 + 2 * x) (1 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1 =
        (2 * x + 1) * (4 * x + 1) / (6 * x + 1) +
        ((2 * x + 1) / (3 * (2 * x + 3))) *
          Omega (2 + 2 * x) (3 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1 := by
    have h := shiftA_eq (a := 1 + 2 * x) (b := 1 / 2 + x) (c := 1 / 2 + x)
      (d := 1 / 2 - x) (e := 1)
      (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) hs0.1
      (by
        refine hs1.1.congr fun n => ?_
        have f1 : 1 + 2 * x + 1 = 2 + 2 * x := by ring
        have f2 : 1 / 2 + x + 1 = 3 / 2 + x := by ring
        rw [f1, f2])
      hs0.2
    have e1 : 1 + 2 * x + 1 = 2 + 2 * x := by ring
    have e2 : 1 / 2 + x + 1 = 3 / 2 + x := by ring
    rw [e1, e2] at h; rw [h]
    have hC : ((1 + 2 * x) - (1 / 2 + x)) *
        (1 + 2 * (1 + 2 * x) - (1 / 2 + x) - (1 / 2 - x) - 1) /
        (1 + 2 * (1 + 2 * x) - (1 / 2 + x) - (1 / 2 + x) - (1 / 2 - x) - 1) =
        (2 * x + 1) * (4 * x + 1) / (6 * x + 1) := by
      rw [show 1 + 2 * (1 + 2 * x) - (1 / 2 + x) - (1 / 2 + x) - (1 / 2 - x) - 1 = (6 * x + 1) / 2 by ring]
      have hd : (6 * x + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hd]; ring
    have hM : (1 / 2 + x) * (1 + (1 + 2 * x) - (1 / 2 + x) - (1 / 2 - x)) *
        (1 + (1 + 2 * x) - (1 / 2 + x) - 1) * (1 + (1 + 2 * x) - (1 / 2 - x) - 1) /
        ((1 + (1 + 2 * x) - (1 / 2 + x)) * (1 + (1 + 2 * x) - (1 / 2 - x)) *
          (1 + (1 + 2 * x) - 1) *
          (1 + 2 * (1 + 2 * x) - (1 / 2 + x) - (1 / 2 + x) - (1 / 2 - x) - 1)) =
        (2 * x + 1) / (3 * (2 * x + 3)) := by
      rw [show 1 + (1 + 2 * x) - (1 / 2 + x) = (2 * x + 3) / 2 by ring,
          show 1 + (1 + 2 * x) - (1 / 2 - x) = 3 * (2 * x + 1) / 2 by ring,
          show 1 + (1 + 2 * x) - 1 = 2 * x + 1 by ring,
          show 1 + 2 * (1 + 2 * x) - (1 / 2 + x) - (1 / 2 + x) - (1 / 2 - x) - 1 = (6 * x + 1) / 2 by ring]
      have d1 : (2 * x + 3 : ℝ) ≠ 0 := by positivity
      have d2 : (2 * x + 1 : ℝ) ≠ 0 := by positivity
      have d3 : (6 * x + 1 : ℝ) ≠ 0 := by positivity
      field_simp [d1, d2, d3]; ring
    rw [hC, hM]
  have hstep2 :
      Omega (2 + 2 * x) (3 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1 =
        2 * (2 * x + 3) / 3 +
        ((2 * x + 1) ^ 3 / (2 * (x + 1) * (2 * x + 3) * (6 * x + 5))) *
          Omega (3 + 2 * x) (3 / 2 + x) (3 / 2 + x) (1 / 2 - x) 1 := by
    rw [Omega_swap_bc (2 + 2 * x) (3 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1]
    have h := shiftA_eq (a := 2 + 2 * x) (b := 1 / 2 + x) (c := 3 / 2 + x)
      (d := 1 / 2 - x) (e := 1)
      (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
      (by refine hs1.1.congr fun n => ?_; simp only [tau]; ring)
      (by
        refine hs2.1.congr fun n => ?_
        have f1 : 2 + 2 * x + 1 = 3 + 2 * x := by ring
        have f2 : 1 / 2 + x + 1 = 3 / 2 + x := by ring
        rw [f1, f2])
      (by refine hs1.2.congr fun n => ?_; simp only [tau]; ring)
    have e1 : 2 + 2 * x + 1 = 3 + 2 * x := by ring
    have e2 : 1 / 2 + x + 1 = 3 / 2 + x := by ring
    rw [e1, e2] at h; rw [h]
    have hC : ((2 + 2 * x) - (1 / 2 + x)) *
        (1 + 2 * (2 + 2 * x) - (3 / 2 + x) - (1 / 2 - x) - 1) /
        (1 + 2 * (2 + 2 * x) - (1 / 2 + x) - (3 / 2 + x) - (1 / 2 - x) - 1) =
        2 * (2 * x + 3) / 3 := by
      rw [show 1 + 2 * (2 + 2 * x) - (1 / 2 + x) - (3 / 2 + x) - (1 / 2 - x) - 1 = 3 * (2 * x + 1) / 2 by ring]
      have d1 : (2 * x + 1 : ℝ) ≠ 0 := by positivity
      field_simp [d1]; ring
    have hM : (1 / 2 + x) * (1 + (2 + 2 * x) - (3 / 2 + x) - (1 / 2 - x)) *
        (1 + (2 + 2 * x) - (3 / 2 + x) - 1) * (1 + (2 + 2 * x) - (1 / 2 - x) - 1) /
        ((1 + (2 + 2 * x) - (3 / 2 + x)) * (1 + (2 + 2 * x) - (1 / 2 - x)) *
          (1 + (2 + 2 * x) - 1) *
          (1 + 2 * (2 + 2 * x) - (1 / 2 + x) - (3 / 2 + x) - (1 / 2 - x) - 1)) =
        (2 * x + 1) ^ 3 / (2 * (x + 1) * (2 * x + 3) * (6 * x + 5)) := by
      rw [show 1 + (2 + 2 * x) - (3 / 2 + x) = (2 * x + 3) / 2 by ring,
          show 1 + (2 + 2 * x) - (1 / 2 - x) = (6 * x + 5) / 2 by ring,
          show 1 + (2 + 2 * x) - 1 = 2 * (x + 1) by ring,
          show 1 + 2 * (2 + 2 * x) - (1 / 2 + x) - (3 / 2 + x) - (1 / 2 - x) - 1 = 3 * (2 * x + 1) / 2 by ring]
      have d1 : (2 * x + 3 : ℝ) ≠ 0 := by positivity
      have d2 : (6 * x + 5 : ℝ) ≠ 0 := by positivity
      have d3 : (x + 1 : ℝ) ≠ 0 := by positivity
      have d4 : (2 * x + 1 : ℝ) ≠ 0 := by positivity
      field_simp [d1, d2, d3, d4]; ring
    rw [hC, hM]
  have hstep3 :
      Omega (3 + 2 * x) (3 / 2 + x) (3 / 2 + x) (1 / 2 - x) 1 =
        (-2 * (x + 1) * (2 * x + 3) ^ 2 / ((2 * x + 1) * (6 * x + 5))) +
        (16 * (x + 1) ^ 2 / ((2 * x + 1) * (6 * x + 7))) *
          Omega (3 + 2 * x) (3 / 2 + x) (3 / 2 + x) (-1 / 2 - x) 1 := by
    rw [Omega_swap_bd (3 + 2 * x) (3 / 2 + x) (3 / 2 + x) (1 / 2 - x) 1,
        Omega_swap_bd (3 + 2 * x) (3 / 2 + x) (3 / 2 + x) (-1 / 2 - x) 1]
    have h := shiftD_eq (a := 3 + 2 * x) (b := 1 / 2 - x) (c := 3 / 2 + x)
      (d := 3 / 2 + x) (e := 1)
      (fun j => half_sub_nat_add_ne_zero k j)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by refine hs2.1.congr fun n => ?_; simp only [tau]; ring)
      (by
        refine hs3.1.congr fun n => ?_
        simp only [Nat.cast_add, Nat.cast_one]
        have f1 : 1 + 2 * (x + 1) = 3 + 2 * x := by ring
        have f2 : 1 / 2 + (x + 1) = 3 / 2 + x := by ring
        have f3 : 1 / 2 - (x + 1) = 1 / 2 - x - 1 := by ring
        rw [f1, f2, f3]
        simp only [tau]; ring)
      (by refine hs2.2.congr fun n => ?_; simp only [tau]; ring)
    have hC : ((3 + 2 * x) - (3 / 2 + x)) * ((3 + 2 * x) - (3 / 2 + x)) * ((3 + 2 * x) - 1) /
        ((1 + 2 * (3 + 2 * x) - (1 / 2 - x) - (3 / 2 + x) - (3 / 2 + x) - 1) * ((1 / 2 - x) - 1)) =
        -2 * (x + 1) * (2 * x + 3) ^ 2 / ((2 * x + 1) * (6 * x + 5)) := by
      rw [show 1 + 2 * (3 + 2 * x) - (1 / 2 - x) - (3 / 2 + x) - (3 / 2 + x) - 1 = (6 * x + 5) / 2 by ring,
          show (1 / 2 - x) - 1 = -(2 * x + 1) / 2 by ring]
      have d1 : (6 * x + 5 : ℝ) ≠ 0 := by positivity
      have d2 : (2 * x + 1 : ℝ) ≠ 0 := by positivity
      field_simp [d1, d2]; ring
    have hM : -(1 + (3 + 2 * x) - (1 / 2 - x) - (3 / 2 + x)) *
        (1 + (3 + 2 * x) - (1 / 2 - x) - (3 / 2 + x)) *
        (1 + (3 + 2 * x) - (1 / 2 - x) - 1) /
        (((1 / 2 - x) - 1) * (1 + (3 + 2 * x) - (1 / 2 - x)) *
          (1 + 2 * (3 + 2 * x) - (1 / 2 - x) - (3 / 2 + x) - (3 / 2 + x) - 1)) =
        16 * (x + 1) ^ 2 / ((2 * x + 1) * (6 * x + 7)) := by
      rw [show (1 / 2 - x) - 1 = -(2 * x + 1) / 2 by ring,
          show 1 + (3 + 2 * x) - (1 / 2 - x) = (6 * x + 7) / 2 by ring,
          show 1 + 2 * (3 + 2 * x) - (1 / 2 - x) - (3 / 2 + x) - (3 / 2 + x) - 1 = (6 * x + 5) / 2 by ring]
      have d1 : (2 * x + 1 : ℝ) ≠ 0 := by positivity
      have d2 : (6 * x + 7 : ℝ) ≠ 0 := by positivity
      have d3 : (6 * x + 5 : ℝ) ≠ 0 := by positivity
      field_simp [d1, d2, d3]; ring
    rw [hC, hM] at h
    have e1 : 1 / 2 - x - 1 = -1 / 2 - x := by ring
    rwa [e1] at h
  have hnext : omegaB (k + 1) = Omega (3 + 2 * x) (3 / 2 + x) (3 / 2 + x) (-1 / 2 - x) 1 := by
    unfold omegaB
    congr 1 <;> push_cast <;> ring
  change Omega (1 + 2 * x) (1 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1 = CB k + Mstep k * omegaB (k + 1)
  unfold CB Mstep
  rw [hstep1, hstep2, hstep3, ← hnext]
  have d1 : (0 : ℝ) < 3 * (2 * x + 3) := by positivity
  have d2 : (0 : ℝ) < 2 * (x + 1) * (2 * x + 3) * (6 * x + 5) := by positivity
  have d3 : (0 : ℝ) < (2 * x + 1) * (6 * x + 7) := by positivity
  have d4 : (0 : ℝ) < 3 * (2 * x + 3) ^ 2 * (6 * x + 5) * (6 * x + 7) := by positivity
  dsimp only
  have hMprod :
      ((2 * x + 1) / (3 * (2 * x + 3))) *
        ((2 * x + 1) ^ 3 / (2 * (x + 1) * (2 * x + 3) * (6 * x + 5))) *
        (16 * (x + 1) ^ 2 / ((2 * x + 1) * (6 * x + 7))) =
      8 * (x + 1) * (2 * x + 1) ^ 3 / (3 * (2 * x + 3) ^ 2 * (6 * x + 5) * (6 * x + 7)) := by
    field_simp [d1.ne', d2.ne', d3.ne', d4.ne']; ring
  linear_combination omegaB (k + 1) * hMprod

private lemma abs_omegaB_bound (k : ℕ) :
    |omegaB k| ≤ (2 * (k : ℝ) + 1) ^ 3 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) := by
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have hterm : ∀ n : ℕ, ‖((1 + 2 * x) + 2 * (n : ℝ)) *
      tau n (1 + 2 * x) (1 / 2 + x) (1 / 2 + x) (1 / 2 - x) 1‖ ≤
      (2 * x + 1) ^ 3 * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (tauB0_bound k n) (by positivity)).trans ?_
    have hcancel :
        ((1 + 2 * x) + 2 * (n : ℝ)) *
          (((2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1)) ^ 2 *
            ((2 * x + 1) / (2 * x + 2 * (n : ℝ) + 1))) =
        (2 * x + 1) ^ 3 / (2 * x + 2 * (n : ℝ) + 1) ^ 2 := by
      have hne : (2 * x + 2 * (n : ℝ) + 1 : ℝ) ≠ 0 := by positivity
      rw [div_pow, div_mul_div_comm, mul_div_assoc]
      field_simp [hne]; ring
    rw [hcancel, mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hs := Summable.of_norm_bounded (summable_inv_sq_succ.mul_left _) hterm
  have h1 := norm_tsum_le_tsum_norm hs.norm
  rw [Real.norm_eq_abs] at h1
  unfold omegaB Omega
  refine h1.trans ?_
  have h2 := Summable.tsum_le_tsum hterm hs.norm (summable_inv_sq_succ.mul_left _)
  simpa [tsum_mul_left] using h2

/-! ### Section 4: Cumulative multiplier `cumM`, binomial recurrence, and telescoping -/

private noncomputable def baseT (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) * (16 : ℝ) ^ k /
    ((Nat.choose (6 * k) (3 * k) : ℝ) * (Nat.choose (3 * k) k : ℝ))

private noncomputable def cumM (k : ℕ) : ℝ :=
  baseT k / ((2 * (k : ℝ) + 1) ^ 2 * (6 * (k : ℝ) + 1))

private lemma choose_2_succ (k : ℕ) :
    ((Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((Nat.choose (2 * k) k : ℕ) : ℝ) * (2 * (2 * (k : ℝ) + 1)) := by
  have hfac : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchoose : ∀ a b : ℕ, b ≤ a →
      (Nat.choose a b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
    intro a b hba
    have h := Nat.choose_mul_factorial_mul_factorial hba
    have hR : ((Nat.choose a b * b.factorial * (a - b).factorial : ℕ) : ℝ) = (a.factorial : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    field_simp [hfac b, hfac (a - b)]
    linarith
  rw [hchoose (2 * (k + 1)) (k + 1) (by omega), hchoose (2 * k) k (by omega)]
  have s1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
  have s2 : 2 * k - k = k := by omega
  have s3 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [s1, s2, s3]
  have f2 : ((2 * k + 2).factorial : ℝ) =
      ((2 * k).factorial : ℝ) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have f1 : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k : ℝ) + 1) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  rw [f2, f1]
  push_cast
  have hz1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac k, hz1]

private lemma choose_6_3_succ (k : ℕ) :
    ((Nat.choose (6 * (k + 1)) (3 * (k + 1)) : ℕ) : ℝ) *
        ((Nat.choose (3 * (k + 1)) (k + 1) : ℕ) : ℝ) *
        ((k + 1 : ℕ) : ℝ) ^ 2 =
      ((Nat.choose (6 * k) (3 * k) : ℕ) : ℝ) *
        ((Nat.choose (3 * k) k : ℕ) : ℝ) *
        (12 * (6 * (k : ℝ) + 1) * (6 * (k : ℝ) + 5)) := by
  have hfac : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchoose : ∀ a b : ℕ, b ≤ a →
      (Nat.choose a b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
    intro a b hba
    have h := Nat.choose_mul_factorial_mul_factorial hba
    have hR : ((Nat.choose a b * b.factorial * (a - b).factorial : ℕ) : ℝ) = (a.factorial : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    field_simp [hfac b, hfac (a - b)]
    linarith
  rw [hchoose (6 * (k + 1)) (3 * (k + 1)) (by omega),
      hchoose (3 * (k + 1)) (k + 1) (by omega),
      hchoose (6 * k) (3 * k) (by omega),
      hchoose (3 * k) k (by omega)]
  have s1 : 6 * (k + 1) - 3 * (k + 1) = 3 * k + 3 := by omega
  have s2 : 3 * (k + 1) - (k + 1) = 2 * k + 2 := by omega
  have s3 : 6 * k - 3 * k = 3 * k := by omega
  have s4 : 3 * k - k = 2 * k := by omega
  have s5 : 6 * (k + 1) = 6 * k + 6 := by omega
  have s6 : 3 * (k + 1) = 3 * k + 3 := by omega
  rw [s1, s2, s3, s4, s5, s6]
  have f6 : ((6 * k + 6).factorial : ℝ) =
      ((6 * k).factorial : ℝ) * (6 * (k : ℝ) + 1) * (6 * (k : ℝ) + 2) * (6 * (k : ℝ) + 3) *
        (6 * (k : ℝ) + 4) * (6 * (k : ℝ) + 5) * (6 * (k : ℝ) + 6) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have f3 : ((3 * k + 3).factorial : ℝ) =
      ((3 * k).factorial : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 3) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have f2 : ((2 * k + 2).factorial : ℝ) =
      ((2 * k).factorial : ℝ) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have f1 : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k : ℝ) + 1) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  rw [f6, f3, f2, f1]
  push_cast
  have hz1 : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hz2 : (3 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hz3 : (3 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hz4 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hz5 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hz6 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac (3 * k), hfac (2 * k), hfac k, hz1, hz2, hz3, hz4, hz5, hz6]
  ring

private lemma baseT_succ (k : ℕ) :
    baseT (k + 1) =
      baseT k * (8 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) /
        (3 * (6 * (k : ℝ) + 1) * (6 * (k : ℝ) + 5)) := by
  unfold baseT
  have hc2 := choose_2_succ k
  have hc6 := choose_6_3_succ k
  have hp1 : (0 : ℝ) < (Nat.choose (6 * k) (3 * k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp2 : (0 : ℝ) < (Nat.choose (3 * k) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk3 : (6 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hk4 : (6 * (k : ℝ) + 5) ≠ 0 := by positivity
  push_cast at hc2 hc6
  have h2_eq : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      (Nat.choose (2 * k) k : ℝ) * (2 * (2 * (k : ℝ) + 1)) / ((k : ℝ) + 1) := by
    rw [eq_div_iff hk1]; exact hc2
  have h6_eq : (Nat.choose (6 * (k + 1)) (3 * (k + 1)) : ℝ) * (Nat.choose (3 * (k + 1)) (k + 1) : ℝ) =
      (Nat.choose (6 * k) (3 * k) : ℝ) * (Nat.choose (3 * k) k : ℝ) *
        (12 * (6 * (k : ℝ) + 1) * (6 * (k : ℝ) + 5)) / ((k : ℝ) + 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hk1)]; exact hc6
  rw [h2_eq, h6_eq, pow_succ]
  field_simp [hp1.ne', hp2.ne', hk1, hk3, hk4]
  ring

private lemma cumM_zero : cumM 0 = 1 := by
  norm_num [cumM, baseT]

private lemma cumM_succ (k : ℕ) : cumM (k + 1) = cumM k * Mstep k := by
  unfold cumM Mstep
  rw [baseT_succ k]
  push_cast
  have d1 : (2 * (k : ℝ) + 1 : ℝ) ≠ 0 := by positivity
  have d2 : (2 * ((k : ℝ) + 1) + 1 : ℝ) ≠ 0 := by positivity
  have d3 : (2 * (k : ℝ) + 3 : ℝ) ≠ 0 := by positivity
  have d4 : (6 * (k : ℝ) + 1 : ℝ) ≠ 0 := by positivity
  have d5 : (6 * (k : ℝ) + 5 : ℝ) ≠ 0 := by positivity
  have d6 : (6 * (k : ℝ) + 7 : ℝ) ≠ 0 := by positivity
  have d7 : (6 * ((k : ℝ) + 1) + 1 : ℝ) ≠ 0 := by positivity
  field_simp [d1, d2, d3, d4, d5, d6, d7]
  ring

private lemma Mstep_nonneg (k : ℕ) : 0 ≤ Mstep k := by
  unfold Mstep; positivity

private lemma Mstep_le_one_fifth (k : ℕ) : Mstep k ≤ 1 / 5 := by
  unfold Mstep
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have hpoly : 1 * (3 * (2 * x + 3) ^ 2 * (6 * x + 5) * (6 * x + 7)) -
      8 * (x + 1) * (2 * x + 1) ^ 3 * 5 =
      112 * x ^ 4 + 1360 * x ^ 3 + 3264 * x ^ 2 + 2924 * x + 905 := by ring
  linarith [hpoly, pow_nonneg hx 4, pow_nonneg hx 3, pow_nonneg hx 2]

private lemma cumM_nonneg : ∀ k : ℕ, 0 ≤ cumM k
  | 0 => by rw [cumM_zero]; norm_num
  | k + 1 => by rw [cumM_succ]; exact mul_nonneg (cumM_nonneg k) (Mstep_nonneg k)

private lemma cumM_le_pow : ∀ k : ℕ, cumM k ≤ (1 / 5 : ℝ) ^ k
  | 0 => by rw [cumM_zero, pow_zero]
  | k + 1 => by
    rw [cumM_succ, pow_succ]
    exact mul_le_mul (cumM_le_pow k) (Mstep_le_one_fifth k) (Mstep_nonneg k) (by positivity)

private lemma summand_eq_cycle_diff (k : ℕ) :
    OMA.S_mo_506695.summand (k + 1) = 48 * cumM k * (CA k - CB k) := by
  unfold OMA.S_mo_506695.summand cumM CA CB
  have hb := baseT_succ k
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have hp3 : (0 : ℝ) < (Nat.choose (6 * (k + 1)) (3 * (k + 1)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp4 : (0 : ℝ) < (Nat.choose (3 * (k + 1)) (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hlhs :
      (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (16 : ℝ) ^ (k + 1) *
          (1656 * ((k + 1 : ℕ) : ℝ) ^ 4 - 2604 * ((k + 1 : ℕ) : ℝ) ^ 3 +
            1158 * ((k + 1 : ℕ) : ℝ) ^ 2 - 229 * ((k + 1 : ℕ) : ℝ) + 15) /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 *
            (6 * ((k + 1 : ℕ) : ℝ) - 1) * (6 * ((k + 1 : ℕ) : ℝ) - 5) *
            (Nat.choose (6 * (k + 1)) (3 * (k + 1)) : ℝ) * (Nat.choose (3 * (k + 1)) (k + 1) : ℝ)) =
        baseT (k + 1) *
          ((1656 * (x + 1) ^ 4 - 2604 * (x + 1) ^ 3 + 1158 * (x + 1) ^ 2 - 229 * (x + 1) + 15) /
            ((x + 1) ^ 2 * (2 * x + 1) ^ 2 * (6 * x + 5) * (6 * x + 1))) := by
    unfold baseT
    push_cast
    have d1 : (x + 1 : ℝ) ≠ 0 := by positivity
    have d2 : (2 * x + 1 : ℝ) ≠ 0 := by positivity
    have d3 : (6 * x + 5 : ℝ) ≠ 0 := by positivity
    have d4 : (6 * x + 1 : ℝ) ≠ 0 := by positivity
    have e1 : 2 * (x + 1) - 1 = 2 * x + 1 := by ring
    have e2 : 6 * (x + 1) - 1 = 6 * x + 5 := by ring
    have e3 : 6 * (x + 1) - 5 = 6 * x + 1 := by ring
    rw [e1, e2, e3]
    dsimp only [x]
    field_simp [hp3.ne', hp4.ne', d1, d2, d3, d4]
  dsimp only
  rw [hlhs, hb]
  have d1 : (x + 1 : ℝ) ≠ 0 := by positivity
  have d2 : (2 * x + 1 : ℝ) ≠ 0 := by positivity
  have d3 : (2 * x + 3 : ℝ) ≠ 0 := by positivity
  have d4 : (6 * x + 1 : ℝ) ≠ 0 := by positivity
  have d5 : (6 * x + 5 : ℝ) ≠ 0 := by positivity
  field_simp [d1, d2, d3, d4, d5]
  ring

private lemma partial_sum_eq (N : ℕ) :
    ∑ j ∈ Finset.range N, OMA.S_mo_506695.summand (j + 1) =
      48 * (omegaA 0 - omegaB 0) + 48 * cumM N * (omegaB N - omegaA N) := by
  induction N with
  | zero => simp [cumM_zero]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, summand_eq_cycle_diff N]
    have hA := omegaA_step N
    have hB := omegaB_step N
    have hM := cumM_succ N
    rw [hM]
    have hdiff : CA N - CB N = (omegaA N - omegaB N) - Mstep N * (omegaA (N + 1) - omegaB (N + 1)) := by
      linarith
    rw [hdiff]
    ring

/-! ### Section 5: Proving `omegaA 0 = omegaB 0` via elementary calculus -/

private lemma omegaB_zero_eq : omegaB 0 = ∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ 2 := by
  unfold omegaB Omega tau
  congr 1; ext n
  have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  rw [h0]
  have e1 : 1 + 2 * (0 : ℝ) = 1 := by ring
  have e2 : 1 / 2 + (0 : ℝ) = 1 / 2 := by ring
  have e3 : 1 / 2 - (0 : ℝ) = 1 / 2 := by ring
  have e4 : 1 + (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) + 1 := by ring
  have e5 : 1 + (1 : ℝ) - 1 = 1 := by ring
  rw [e1, e2, e3, e4, e5]
  have h1 : poch (1 / 2 : ℝ) n / poch ((1 / 2 : ℝ) + 1) n = 1 / (2 * (n : ℝ) + 1) := by
    rw [poch_div_add_one (by norm_num) n]
    have hne : (1 / 2 + (n : ℝ)) ≠ 0 := by positivity
    have hne2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne, hne2]; ring
  have hp1 : poch (1 : ℝ) n ≠ 0 := (poch_pos (by norm_num) n).ne'
  have h2 :
      (1 + 2 * (n : ℝ)) * (poch (1 / 2 : ℝ) n * poch (1 / 2 : ℝ) n * poch (1 / 2 : ℝ) n * poch 1 n /
        (poch ((1 / 2 : ℝ) + 1) n * poch ((1 / 2 : ℝ) + 1) n * poch ((1 / 2 : ℝ) + 1) n * poch 1 n)) =
      (2 * (n : ℝ) + 1) * (poch (1 / 2 : ℝ) n / poch ((1 / 2 : ℝ) + 1) n) ^ 3 := by
    field_simp [hp1]; ring
  rw [h2, h1]
  have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

private noncomputable def aSeq (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * poch 1 n / poch (3 / 2 : ℝ) n

private lemma aSeq_zero : aSeq 0 = 1 := by simp [aSeq, poch]

private lemma aSeq_succ (n : ℕ) :
    aSeq (n + 1) = -((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 3)) * aSeq n := by
  unfold aSeq
  rw [pow_succ, poch_succ, poch_succ]
  have h1 : (3 / 2 + (n : ℝ)) ≠ 0 := by positivity
  have h2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp [h1, h2]; ring

private lemma abs_aSeq_le (n : ℕ) : |aSeq n| ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
  unfold aSeq
  rw [mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_poch_one_div_three_halves_le n

private lemma omegaA_zero_eq :
    omegaA 0 = (∑' n : ℕ, aSeq n / (2 * (n : ℝ) + 1)) +
      (∑' n : ℕ, aSeq n / (2 * (n : ℝ) + 2)) := by
  have hterm : ∀ n : ℕ,
      (3 / 2 + 3 * ((0 : ℕ) : ℝ) + 2 * (n : ℝ)) *
        tauInf n (3 / 2 + 3 * ((0 : ℕ) : ℝ)) (1 + 2 * ((0 : ℕ) : ℝ)) (1 / 2 + ((0 : ℕ) : ℝ)) 1 =
      aSeq n / (2 * (n : ℝ) + 1) + aSeq n / (2 * (n : ℝ) + 2) := by
    intro n
    unfold tauInf aSeq
    have e0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    rw [e0]
    have e1 : 3 / 2 + 3 * (0 : ℝ) = 3 / 2 := by ring
    have e2 : 1 + 2 * (0 : ℝ) = 1 := by ring
    have e3 : 1 / 2 + (0 : ℝ) = 1 / 2 := by ring
    have e4 : 1 + (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) + 1 := by ring
    have e5 : 1 + (3 / 2 : ℝ) - 1 / 2 = (1 : ℝ) + 1 := by ring
    rw [e1, e2, e3, e4, e5]
    have hp1 : poch (1 / 2 : ℝ) n / poch ((1 / 2 : ℝ) + 1) n = 1 / (2 * (n : ℝ) + 1) := by
      rw [poch_div_add_one (by norm_num) n]
      have h1 : (1 / 2 + (n : ℝ)) ≠ 0 := by positivity
      have h2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    have hp2 : poch (1 : ℝ) n / poch ((1 : ℝ) + 1) n = 1 / ((n : ℝ) + 1) := by
      rw [poch_div_add_one (by norm_num) n]; ring
    have hsplit :
        (-1 : ℝ) ^ n * poch 1 n * poch (1 / 2 : ℝ) n * poch 1 n /
            (poch ((1 / 2 : ℝ) + 1) n * poch ((1 : ℝ) + 1) n * poch ((1 / 2 : ℝ) + 1) n) =
          ((-1 : ℝ) ^ n * poch 1 n / poch (3 / 2 : ℝ) n) *
            (poch (1 / 2 : ℝ) n / poch ((1 / 2 : ℝ) + 1) n) *
            (poch 1 n / poch ((1 : ℝ) + 1) n) := by
      have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
      rw [h32, div_mul_div_comm, div_mul_div_comm]
      congr 1; ring
    rw [hsplit, hp1, hp2]
    have hn1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hn3 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1, hn2, hn3]; ring
  have hs1 : Summable (fun n : ℕ => aSeq n / (2 * (n : ℝ) + 1)) := by
    refine Summable.of_norm_bounded summable_rpow_neg_three_halves (fun n => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
    refine (div_le_div_of_nonneg_right (abs_aSeq_le n) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)).trans ?_
    rw [div_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        rpow_three_halves_eq (by positivity), one_div]
    exact inv_anti₀ (by positivity) (by
      rw [mul_comm (Real.sqrt _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hs2 : Summable (fun n : ℕ => aSeq n / (2 * (n : ℝ) + 2)) := by
    refine Summable.of_norm_bounded summable_rpow_neg_three_halves (fun n => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)]
    refine (div_le_div_of_nonneg_right (abs_aSeq_le n) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 2)).trans ?_
    rw [div_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        rpow_three_halves_eq (by positivity), one_div]
    exact inv_anti₀ (by positivity) (by
      rw [mul_comm (Real.sqrt _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  unfold omegaA OmegaInf
  simp_rw [hterm]
  exact hs1.tsum_add hs2

/-- `hFn t = log (t + √(1 + t²)) / √(1 + t²)`. -/
private noncomputable def hFn (t : ℝ) : ℝ :=
  Real.log (t + Real.sqrt (1 + t ^ 2)) / Real.sqrt (1 + t ^ 2)

/-- `sPart N t = ∑ n < N, aSeq n * t^(2*n + 1)`. -/
private noncomputable def sPart (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, aSeq n * t ^ (2 * n + 1)

private lemma add_sqrt_one_add_sq_pos (t : ℝ) : 0 < t + Real.sqrt (1 + t ^ 2) := by
  have h1 : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  linarith [neg_abs_le t]

private lemma hasDerivAt_log_arsinh (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.log (u + Real.sqrt (1 + u ^ 2)))
      (1 / Real.sqrt (1 + t ^ 2)) t := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add
      ((hasDerivAt_pow 2 t).congr_deriv (show ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t by norm_num))
  have h2 : HasDerivAt (fun u : ℝ => Real.sqrt (1 + u ^ 2))
      (2 * t / (2 * Real.sqrt (1 + t ^ 2))) t :=
    h1.sqrt (by positivity)
  have h3 : HasDerivAt (fun u : ℝ => u + Real.sqrt (1 + u ^ 2))
      (1 + 2 * t / (2 * Real.sqrt (1 + t ^ 2))) t :=
    (hasDerivAt_id' t).fun_add h2
  have h4 := h3.log (add_sqrt_one_add_sq_pos t).ne'
  refine h4.congr_deriv ?_
  have hs : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have ha : t + Real.sqrt (1 + t ^ 2) ≠ 0 := (add_sqrt_one_add_sq_pos t).ne'
  field_simp [hs, ha]; ring

private lemma hasDerivAt_sqrt_mul_diff (N : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sqrt (1 + u ^ 2) * (hFn u - sPart (N + 1) u))
      (-(2 * ((N : ℝ) + 1) * aSeq N) * t ^ (2 * N + 2) / Real.sqrt (1 + t ^ 2)) t := by
  have h1 : ∀ u : ℝ, Real.sqrt (1 + u ^ 2) * (hFn u - sPart (N + 1) u) =
      Real.log (u + Real.sqrt (1 + u ^ 2)) - Real.sqrt (1 + u ^ 2) * sPart (N + 1) u := by
    intro u
    unfold hFn
    have hs : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs]
  simp_rw [h1]
  have hlog := hasDerivAt_log_arsinh t
  have hsq : HasDerivAt (fun u : ℝ => Real.sqrt (1 + u ^ 2))
      (t / Real.sqrt (1 + t ^ 2)) t := by
    have ha : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add
        ((hasDerivAt_pow 2 t).congr_deriv (show ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t by norm_num))
    refine (ha.sqrt (by positivity)).congr_deriv ?_
    have hs : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs]
  have hsp : HasDerivAt (sPart (N + 1))
      (∑ n ∈ Finset.range (N + 1), aSeq n * ((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n)) t := by
    unfold sPart
    have hd := HasDerivAt.fun_sum (u := Finset.range (N + 1))
      (A := fun n u => aSeq n * u ^ (2 * n + 1))
      (A' := fun n => aSeq n * ((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n))
      (fun n _ => by
        have hpow := (hasDerivAt_pow (2 * n + 1) t).const_mul (aSeq n)
        exact hpow.congr_deriv (by simp [mul_assoc]))
    exact hd
  have hmul := hsq.mul hsp
  refine (hlog.sub hmul).congr_deriv ?_
  have hs : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hsum_id :
      (1 + t ^ 2) * (∑ n ∈ Finset.range (N + 1), aSeq n * ((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n)) +
        t * sPart (N + 1) t =
      1 + 2 * ((N : ℝ) + 1) * aSeq N * t ^ (2 * N + 2) := by
    clear h1 hlog hsq hsp hmul hs hsq2
    induction N with
    | zero =>
      simp [sPart, aSeq_zero]; ring
    | succ M ih =>
      have hsp_s : sPart (M + 2) t = sPart (M + 1) t + aSeq (M + 1) * t ^ (2 * (M + 1) + 1) := by
        simp [sPart, Finset.sum_range_succ]
      rw [Finset.sum_range_succ, mul_add, hsp_s]
      have hrec : (2 * ((M : ℝ) + 1) + 1) * aSeq (M + 1) = -(2 * ((M : ℝ) + 1)) * aSeq M := by
        rw [aSeq_succ M]
        have hne : (2 * (M : ℝ) + 3) ≠ 0 := by positivity
        field_simp [hne]; ring
      have hpow1 : t ^ (2 * (M + 1)) = t ^ (2 * M + 2) := by ring_nf
      have hpow2 : t * (aSeq (M + 1) * t ^ (2 * (M + 1) + 1)) = aSeq (M + 1) * t ^ (2 * M + 4) := by ring
      have hpow3 : t ^ (2 * (M + 1) + 2) = t ^ (2 * M + 4) := by ring_nf
      have hpow4 : t ^ 2 * t ^ (2 * M + 2) = t ^ (2 * M + 4) := by ring
      push_cast at ih hrec ⊢
      calc (1 + t ^ 2) * (∑ n ∈ Finset.range (M + 1), aSeq n * (2 * (n : ℝ) + 1) * t ^ (2 * n)) +
            (1 + t ^ 2) * (aSeq (M + 1) * (2 * ((M : ℝ) + 1) + 1) * t ^ (2 * (M + 1))) +
            t * (sPart (M + 1) t + aSeq (M + 1) * t ^ (2 * (M + 1) + 1))
          = ((1 + t ^ 2) * (∑ n ∈ Finset.range (M + 1), aSeq n * (2 * (n : ℝ) + 1) * t ^ (2 * n)) +
              t * sPart (M + 1) t) +
            (1 + t ^ 2) * (aSeq (M + 1) * (2 * ((M : ℝ) + 1) + 1) * t ^ (2 * M + 2)) +
            aSeq (M + 1) * t ^ (2 * M + 4) := by rw [mul_add t, hpow1, hpow2]; ring
        _ = (1 + 2 * ((M : ℝ) + 1) * aSeq M * t ^ (2 * M + 2)) +
            (1 + t ^ 2) * (aSeq (M + 1) * (2 * ((M : ℝ) + 1) + 1) * t ^ (2 * M + 2)) +
            aSeq (M + 1) * t ^ (2 * M + 4) := by rw [ih]
        _ = 1 + (2 * ((M : ℝ) + 1) * aSeq M + (2 * ((M : ℝ) + 1) + 1) * aSeq (M + 1)) * t ^ (2 * M + 2) +
            (2 * ((M : ℝ) + 1) + 2) * aSeq (M + 1) * (t ^ 2 * t ^ (2 * M + 2)) := by
            rw [hpow4]; ring
        _ = 1 + 2 * ((M : ℝ) + 1 + 1) * aSeq (M + 1) * t ^ (2 * (M + 1) + 2) := by
            rw [hrec, hpow4, hpow3]; ring
  field_simp [hs]
  rw [hsq2]
  linarith [hsum_id]

private lemma diff_bound_on_Icc (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    |hFn t - sPart (N + 1) t| ≤ |aSeq N| * t ^ (2 * N + 3) := by
  have hcont : Continuous (fun u : ℝ => -(2 * ((N : ℝ) + 1) * aSeq N) * u ^ (2 * N + 2) /
      Real.sqrt (1 + u ^ 2)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_sqrt_mul_diff N u) (hcont.intervalIntegrable 0 t)
  have h0 : Real.sqrt (1 + (0 : ℝ) ^ 2) * (hFn 0 - sPart (N + 1) 0) = 0 := by
    simp [hFn, sPart]
  rw [h0, sub_zero] at hftc
  have h1 : Real.sqrt (1 + t ^ 2) ≥ 1 := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hnorm : |Real.sqrt (1 + t ^ 2) * (hFn t - sPart (N + 1) t)| ≤
      (2 * ((N : ℝ) + 1) * |aSeq N|) * (t ^ (2 * N + 3) / (2 * N + 3 : ℝ)) := by
    rw [← hftc]
    have hle : ∀ u ∈ Set.Icc (0 : ℝ) t,
        ‖-(2 * ((N : ℝ) + 1) * aSeq N) * u ^ (2 * N + 2) / Real.sqrt (1 + u ^ 2)‖ ≤
          (2 * ((N : ℝ) + 1) * |aSeq N|) * u ^ (2 * N + 2) := by
      intro u hu
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * ((N : ℝ) + 1)),
          abs_pow, abs_of_nonneg hu.1, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      have hsu : 1 ≤ Real.sqrt (1 + u ^ 2) := by
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt (1 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      exact div_le_self
        (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (pow_nonneg hu.1 _)) hsu
    have hmono := intervalIntegral.norm_integral_le_of_norm_le ht0
      (ae_of_all _ fun u hu => hle u ⟨hu.1.le, hu.2⟩)
      ((by fun_prop : Continuous (fun u : ℝ => (2 * ((N : ℝ) + 1) * |aSeq N|) * u ^ (2 * N + 2))).intervalIntegrable (μ := volume) 0 t)
    rw [Real.norm_eq_abs] at hmono
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    push_cast
    have h2 : 2 * (N : ℝ) + 2 + 1 = 2 * (N : ℝ) + 3 := by ring
    rw [h2]
  rw [abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt (1 + t ^ 2))] at hnorm
  have hratio : 2 * ((N : ℝ) + 1) / (2 * (N : ℝ) + 3) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  calc |hFn t - sPart (N + 1) t|
      ≤ Real.sqrt (1 + t ^ 2) * |hFn t - sPart (N + 1) t| := le_mul_of_one_le_left (abs_nonneg _) h1
    _ ≤ (2 * ((N : ℝ) + 1) * |aSeq N|) * (t ^ (2 * N + 3) / (2 * (N : ℝ) + 3)) := hnorm
    _ = (2 * ((N : ℝ) + 1) / (2 * (N : ℝ) + 3)) * (|aSeq N| * t ^ (2 * N + 3)) := by ring
    _ ≤ 1 * (|aSeq N| * t ^ (2 * N + 3)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = |aSeq N| * t ^ (2 * N + 3) := one_mul _

private lemma tsum_aSeq_div_even :
    ∑' n : ℕ, aSeq n / (2 * (n : ℝ) + 2) = (Real.log (1 + Real.sqrt 2)) ^ 2 / 2 := by
  have hint_h : ∫ t in (0 : ℝ)..1, hFn t = (Real.log (1 + Real.sqrt 2)) ^ 2 / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (Real.log (u + Real.sqrt (1 + u ^ 2))) ^ 2 / 2) (hFn t) t := by
      intro t _
      have h1 := ((hasDerivAt_log_arsinh t).pow 2).div_const 2
      refine h1.congr_deriv ?_
      unfold hFn; ring
    have hc : Continuous hFn :=
      Continuous.div (Continuous.log (by fun_prop) (fun t => (add_sqrt_one_add_sq_pos t).ne'))
        (by fun_prop) (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
    norm_num
  have hint_s : ∀ N : ℕ, ∫ t in (0 : ℝ)..1, sPart N t =
      ∑ n ∈ Finset.range N, aSeq n / (2 * (n : ℝ) + 2) := by
    intro N
    unfold sPart
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega), sub_zero]
      push_cast; ring
    · intro n _; exact (by fun_prop : Continuous (fun t : ℝ => aSeq n * t ^ (2 * n + 1))).intervalIntegrable 0 1
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), aSeq n / (2 * (n : ℝ) + 2))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, hFn t)) := by
    have hc : Continuous hFn :=
      Continuous.div (Continuous.log (by fun_prop) (fun t => (add_sqrt_one_add_sq_pos t).ne'))
        (by fun_prop) (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsqrt : Tendsto (fun N : ℕ => 1 / Real.sqrt ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsqrt) ε hε
    refine ⟨M, fun N hN => ?_⟩
    rw [Real.dist_eq, ← hint_s (N + 1), ← intervalIntegral.integral_sub
      ((by unfold sPart; fun_prop : Continuous (sPart (N + 1))).intervalIntegrable (μ := volume) 0 1)
      (hc.intervalIntegrable (μ := volume) 0 1)]
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖sPart (N + 1) t - hFn t‖ ≤ |aSeq N| := by
      intro t ht
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (diff_bound_on_Icc N ht.1.le ht.2).trans
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2))
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := |aSeq N|) (fun t ht => hle t (by simpa [Set.uIoc_of_le (zero_le_one' ℝ)] using ht))
    rw [Real.norm_eq_abs] at hbd
    have hM' := hM N hN
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hM'
    calc |∫ t in (0 : ℝ)..1, (sPart (N + 1) t - hFn t)|
        ≤ |aSeq N| * |1 - 0| := hbd
      _ = |aSeq N| := by simp
      _ ≤ 1 / Real.sqrt ((N : ℝ) + 1) := abs_aSeq_le N
      _ < ε := hM'
  have hs : Summable (fun n : ℕ => aSeq n / (2 * (n : ℝ) + 2)) := by
    refine Summable.of_norm_bounded summable_rpow_neg_three_halves (fun n => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)]
    refine (div_le_div_of_nonneg_right (abs_aSeq_le n) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 2)).trans ?_
    rw [div_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        rpow_three_halves_eq (by positivity), one_div]
    exact inv_anti₀ (by positivity) (by
      rw [mul_comm (Real.sqrt _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  rw [← hint_h]
  exact tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hlim

/-- Continuous extension of `hFn t / t` to `t = 0` (value `1` at `0`). -/
private noncomputable def hDiv (t : ℝ) : ℝ :=
  if t = 0 then 1 else hFn t / t

private lemma continuousOn_hDiv : ContinuousOn hDiv (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  by_cases h0 : t = 0
  · subst h0
    rw [ContinuousWithinAt, hDiv, if_pos rfl]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 ε, lt_min one_pos hε, fun u hu hdu => ?_⟩
    rw [Real.dist_eq, sub_zero] at hdu
    by_cases hu0 : u = 0
    · subst hu0; simp [hDiv, hε]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hdiff := diff_bound_on_Icc 0 hu.1 hu.2
      have hs0 : sPart 1 u = u := by simp [sPart, aSeq_zero]
      rw [hs0, aSeq_zero, abs_one, one_mul] at hdiff
      rw [hDiv, if_neg hu0, Real.dist_eq]
      have hdiv : hFn u / u - 1 = (hFn u - u) / u := by field_simp [hu0]
      rw [hdiv, abs_div, abs_of_pos hu_pos]
      have h1 : |hFn u - u| / u ≤ u ^ 2 := by
        rw [div_le_iff₀ hu_pos]
        simpa [pow_succ] using hdiff
      have hu_lt : u < min 1 ε := by rwa [abs_of_pos hu_pos] at hdu
      have hu1 : u ≤ 1 := le_of_lt (lt_of_lt_of_le hu_lt (min_le_left _ _))
      have huε : u < ε := lt_of_lt_of_le hu_lt (min_le_right _ _)
      calc |hFn u - u| / u ≤ u ^ 2 := h1
        _ ≤ u := by nlinarith
        _ < ε := huε
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
    have hcont : ContinuousAt (fun u : ℝ => hFn u / u) t := by
      refine ContinuousAt.div ?_ continuousAt_id h0
      exact (Continuous.div (Continuous.log (by fun_prop) (fun u => (add_sqrt_one_add_sq_pos u).ne'))
        (by fun_prop) (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')).continuousAt
    refine (hcont.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp [hDiv, h0])
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with u hu
    simp [hDiv, hu]

private lemma tsum_aSeq_div_odd :
    ∑' n : ℕ, aSeq n / (2 * (n : ℝ) + 1) = ∫ t in (0 : ℝ)..1, hDiv t := by
  have hint_s : ∀ N : ℕ, ∫ t in (0 : ℝ)..1, (∑ n ∈ Finset.range N, aSeq n * t ^ (2 * n)) =
      ∑ n ∈ Finset.range N, aSeq n / (2 * (n : ℝ) + 1) := by
    intro N
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega), sub_zero]
      push_cast; ring
    · intro n _; exact (by fun_prop : Continuous (fun t : ℝ => aSeq n * t ^ (2 * n))).intervalIntegrable 0 1
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), aSeq n / (2 * (n : ℝ) + 1))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, hDiv t)) := by
    have hint_h : IntervalIntegrable hDiv volume 0 1 :=
      continuousOn_hDiv.intervalIntegrable_of_Icc (zero_le_one' ℝ)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsqrt : Tendsto (fun N : ℕ => 1 / Real.sqrt ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsqrt) ε hε
    refine ⟨M, fun N hN => ?_⟩
    rw [Real.dist_eq, ← hint_s (N + 1), ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun t : ℝ => ∑ n ∈ Finset.range (N + 1), aSeq n * t ^ (2 * n))).intervalIntegrable 0 1)
      hint_h]
    have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(∑ n ∈ Finset.range (N + 1), aSeq n * t ^ (2 * n)) - hDiv t‖ ≤ |aSeq N| := by
      intro t ht
      rw [Set.uIoc_of_le (zero_le_one' ℝ)] at ht
      have ht_pos : 0 < t := ht.1
      rw [hDiv, if_neg ht_pos.ne', Real.norm_eq_abs, abs_sub_comm]
      have hmul : (∑ n ∈ Finset.range (N + 1), aSeq n * t ^ (2 * n)) = sPart (N + 1) t / t := by
        unfold sPart
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [pow_succ]; field_simp [ht_pos.ne']
      rw [hmul, ← sub_div, abs_div, abs_of_pos ht_pos]
      have hdiff := diff_bound_on_Icc N ht_pos.le ht.2
      calc |hFn t - sPart (N + 1) t| / t
          ≤ (|aSeq N| * t ^ (2 * N + 3)) / t := div_le_div_of_nonneg_right hdiff ht_pos.le
        _ = |aSeq N| * t ^ (2 * N + 2) := by rw [pow_succ]; field_simp [ht_pos.ne']
        _ ≤ |aSeq N| := mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht_pos.le ht.2)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := |aSeq N|) hle
    rw [Real.norm_eq_abs] at hbd
    have hM' := hM N hN
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hM'
    calc |∫ t in (0 : ℝ)..1, ((∑ n ∈ Finset.range (N + 1), aSeq n * t ^ (2 * n)) - hDiv t)|
        ≤ |aSeq N| * |1 - 0| := hbd
      _ = |aSeq N| := by simp
      _ ≤ 1 / Real.sqrt ((N : ℝ) + 1) := abs_aSeq_le N
      _ < ε := hM'
  have hs : Summable (fun n : ℕ => aSeq n / (2 * (n : ℝ) + 1)) := by
    refine Summable.of_norm_bounded summable_rpow_neg_three_halves (fun n => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
    refine (div_le_div_of_nonneg_right (abs_aSeq_le n) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)).trans ?_
    rw [div_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        rpow_three_halves_eq (by positivity), one_div]
    exact inv_anti₀ (by positivity) (by
      rw [mul_comm (Real.sqrt _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  exact tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hlim

/-- Continuous extension of `-log x / (1 - x²)` on `(0, 1]` (value `1/2` at `1`). -/
private noncomputable def qFn (x : ℝ) : ℝ :=
  if x = 1 then 1 / 2 else -Real.log x / (1 - x ^ 2)

private lemma continuousOn_qFn_clean {a : ℝ} (ha : 0 < a) :
    ContinuousOn qFn (Set.Icc a 1) := by
  intro x hx
  by_cases h1 : x = 1
  · subst h1
    rw [ContinuousWithinAt, qFn, if_pos rfl]
    have hd : HasDerivAt Real.log 1 (1 : ℝ) := by simpa using Real.hasDerivAt_log one_ne_zero
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    rw [Metric.tendsto_nhdsWithin_nhds] at hsl ⊢
    intro ε hε
    have hlim : Tendsto (fun u : ℝ => (Real.log u / (u - 1)) * (1 / (1 + u)))
        (𝓝[≠] (1 : ℝ)) (𝓝 (1 * (1 / (1 + 1)))) := by
      refine Tendsto.mul ?_ ?_
      · exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun u => by simp [slope_def_field, Real.log_one]
      · exact ((continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).tendsto).mono_left nhdsWithin_le_nhds
    rw [show (1 : ℝ) * (1 / (1 + 1)) = 1 / 2 by norm_num] at hlim
    obtain ⟨δ, hδ, hδp⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun u hu hdu => ?_⟩
    by_cases hu1 : u = 1
    · subst hu1; simp [qFn, hε]
    · have h := hδp hu1 hdu
      rw [qFn, if_neg hu1]
      have heq : -Real.log u / (1 - u ^ 2) = (Real.log u / (u - 1)) * (1 / (1 + u)) := by
        have hne1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
        have hne2 : 1 + u ≠ 0 := by linarith [hu.1]
        have hne3 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2, lt_of_le_of_ne hu.2 hu1]
        field_simp [hne1, hne2, hne3]; ring
      rwa [heq]
  · have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hx_ne : 1 - x ^ 2 ≠ 0 := by
      have : x < 1 := lt_of_le_of_ne hx.2 h1
      nlinarith
    have hcont : ContinuousAt (fun u : ℝ => -Real.log u / (1 - u ^ 2)) x :=
      (Real.continuousAt_log hx_pos.ne').neg.div (by fun_prop) hx_ne
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [qFn, h1])
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1)] with u hu
    simp [qFn, hu]

private lemma integral_hDiv_eq_two_integral_qFn :
    ∫ t in (0 : ℝ)..1, hDiv t = 2 * ∫ x in (Real.sqrt 2 - 1 : ℝ)..1, qFn x := by
  set c : ℝ := Real.sqrt 2 - 1
  have hc_pos : 0 < c := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hc_lt1 : c < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  -- Substitution φ(x) = (1 - x²) / (2x) maps [c, 1] decreasingly onto [0, 1]
  let φ : ℝ → ℝ := fun x => (1 - x ^ 2) / (2 * x)
  let φ' : ℝ → ℝ := fun x => -(1 + x ^ 2) / (2 * x ^ 2)
  have hφc : φ c = 1 := by
    simp only [φ, c]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 - 1 ≠ 0 := by linarith
    field_simp [hne]; nlinarith
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hφ_deriv : ∀ x ∈ Set.uIcc c 1, HasDerivAt φ (φ' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hc_lt1.le] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hc_pos hx.1
    have hnum : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 x).congr_deriv (show ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x by norm_num))
    have hden : HasDerivAt (fun u : ℝ => 2 * u) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    simp only [φ']
    field_simp [hx_pos.ne']; ring
  have hφ_maps : Set.MapsTo φ (Set.uIcc c 1) (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le hc_lt1.le] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hc_pos hx.1
    constructor
    · exact div_nonneg (by nlinarith [hx.2]) (by positivity)
    · rw [div_le_one (by positivity)]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hc_eq : c ^ 2 + 2 * c = 1 := by simp only [c]; nlinarith
      nlinarith [hx.1, hx.2]
  have hφ'_cont : ContinuousOn φ' (Set.uIcc c 1) := by
    rw [Set.uIcc_of_le hc_lt1.le]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => ?_)
    have : 0 < x := lt_of_lt_of_le hc_pos hx.1
    positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv' (f := φ) (f' := φ') (g := hDiv)
    (a := c) (b := 1) hφ_deriv hφ'_cont
    (continuousOn_hDiv.mono (Set.image_subset_iff.mpr hφ_maps))
  rw [hφc, hφ1, intervalIntegral.integral_symm 0 1] at hsub
  simp only [Function.comp_def] at hsub
  have hpoint : ∀ x ∈ Set.Icc c 1, hDiv (φ x) * φ' x = -2 * qFn x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hc_pos hx.1
    by_cases hx1 : x = 1
    · subst hx1
      simp [φ, φ', hDiv, qFn]
    · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hφ_pos : 0 < φ x := div_pos (by nlinarith) (by positivity)
      rw [hDiv, if_neg hφ_pos.ne', qFn, if_neg hx1]
      unfold hFn
      have hsq_id : 1 + (φ x) ^ 2 = ((1 + x ^ 2) / (2 * x)) ^ 2 := by
        simp only [φ]; field_simp [hx_pos.ne']; ring
      have hsqrt : Real.sqrt (1 + (φ x) ^ 2) = (1 + x ^ 2) / (2 * x) := by
        rw [hsq_id, Real.sqrt_sq (by positivity)]
      have harg : φ x + Real.sqrt (1 + (φ x) ^ 2) = x⁻¹ := by
        rw [hsqrt]; simp only [φ]; field_simp [hx_pos.ne']; ring
      rw [harg, hsqrt, Real.log_inv]
      simp only [φ, φ']
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
      have h1px2 : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hx_pos.ne', h1x2, h1px2]
  have hcongr : ∫ x in c..1, hDiv (φ x) * φ' x = ∫ x in c..1, (-2 * qFn x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hc_lt1.le] at hx
    exact hpoint x hx
  rw [hcongr, intervalIntegral.integral_const_mul] at hsub
  linarith

private lemma mobius_compact_identity {ε : ℝ} (hε : 0 < ε) (hεc : ε < Real.sqrt 2 - 1) :
    ∫ x in ε..((1 - ε) / (1 + ε)), qFn x =
      2 * (∫ x in (Real.sqrt 2 - 1 : ℝ)..((1 - ε) / (1 + ε)), qFn x) +
        (Real.log (Real.sqrt 2 - 1)) ^ 2 / 2 -
        Real.log ((1 - ε) / (1 + ε)) * Real.log ε / 2 := by
  set c : ℝ := Real.sqrt 2 - 1
  set η : ℝ := (1 - ε) / (1 + ε)
  have hc_pos : 0 < c := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hc_sq : c ^ 2 + 2 * c = 1 := by
    simp only [c]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hc_fix : (1 - c) / (1 + c) = c := by
    have h1 : 1 + c ≠ 0 := by linarith
    field_simp [h1]; linarith
  have hc_ltη : c < η := by
    simp only [η]
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hη_lt1 : η < 1 := by
    simp only [η]
    rw [div_lt_one (by linarith)]
    linarith
  have hη_inv : (1 - η) / (1 + η) = ε := by
    simp only [η]
    have h1 : (1 + ε : ℝ) ≠ 0 := by linarith
    have h2 : (1 + (1 - ε) / (1 + ε) : ℝ) ≠ 0 := by
      rw [show 1 + (1 - ε) / (1 + ε) = 2 / (1 + ε) by field_simp [h1]; ring]
      positivity
    field_simp [h1, h2]; ring
  -- Split ∫_ε^η = ∫_ε^c + ∫_c^η
  have hq_int1 : IntervalIntegrable qFn volume ε c :=
    (continuousOn_qFn_clean hε).mono (Set.Icc_subset_Icc_right (hc_ltη.trans hη_lt1).le)
      |>.intervalIntegrable_of_Icc hεc.le
  have hq_int2 : IntervalIntegrable qFn volume c η :=
    (continuousOn_qFn_clean hc_pos).mono (Set.Icc_subset_Icc_right hη_lt1.le)
      |>.intervalIntegrable_of_Icc hc_ltη.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hq_int1 hq_int2]
  -- Change of variables x = ψ(y) = (1 - y) / (1 + y) on [c, η], mapping [c, η] onto [ε, c]
  let ψ : ℝ → ℝ := fun y => (1 - y) / (1 + y)
  let ψ' : ℝ → ℝ := fun y => -2 / (1 + y) ^ 2
  have hψ_deriv : ∀ y ∈ Set.uIcc c η, HasDerivAt ψ (ψ' y) y := by
    intro y hy
    rw [Set.uIcc_of_le hc_ltη.le] at hy
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
    have h2 : HasDerivAt (fun u : ℝ => 1 + u) 1 y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id' y)
    have hpos : 0 < 1 + y := by linarith [hy.1]
    refine (h1.div h2 hpos.ne').congr_deriv ?_
    simp only [ψ']; field_simp [hpos.ne']; ring
  have hψ'_cont : ContinuousOn ψ' (Set.uIcc c η) := by
    rw [Set.uIcc_of_le hc_ltη.le]
    refine ContinuousOn.div continuousOn_const (by fun_prop) (fun y hy => ?_)
    have : 0 < 1 + y := by linarith [hy.1]
    positivity
  have hψ_maps : Set.MapsTo ψ (Set.uIcc c η) (Set.Icc ε 1) := by
    intro y hy
    rw [Set.uIcc_of_le hc_ltη.le] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hc_pos hy.1
    constructor
    · simp only [ψ]
      rw [le_div_iff₀ (by linarith)]
      have h2 := hy.2
      simp only [η] at h2
      rw [le_div_iff₀ (by linarith)] at h2
      nlinarith
    · simp only [ψ]
      rw [div_le_one (by linarith)]
      linarith
  have hsub := intervalIntegral.integral_comp_mul_deriv' (f := ψ) (f' := ψ') (g := qFn)
    (a := c) (b := η) hψ_deriv hψ'_cont
    ((continuousOn_qFn_clean hε).mono (Set.image_subset_iff.mpr hψ_maps))
  rw [show ψ c = c from hc_fix, show ψ η = ε from hη_inv, intervalIntegral.integral_symm ε c] at hsub
  simp only [Function.comp_def] at hsub
  -- On [c, η], qFn (ψ y) * ψ' y = Real.log (ψ y) / (2 * y)
  have hpt1 : ∀ y ∈ Set.uIcc c η, qFn (ψ y) * ψ' y = Real.log (ψ y) / (2 * y) := by
    intro y hy
    rw [Set.uIcc_of_le hc_ltη.le] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hc_pos hy.1
    have hψ_lt1 : ψ y < 1 := by
      simp only [ψ]; rw [div_lt_one (by linarith)]; linarith
    rw [qFn, if_neg hψ_lt1.ne]
    simp only [ψ, ψ']
    have h1 : 1 + y ≠ 0 := by linarith
    have h2 : 1 - ((1 - y) / (1 + y)) ^ 2 = 4 * y / (1 + y) ^ 2 := by
      field_simp [h1]; ring
    rw [h2]
    field_simp [h1, hy_pos.ne']; ring
  rw [intervalIntegral.integral_congr hpt1] at hsub
  -- Integration by parts on [c, η]:
  -- d/dy [ -(1/2) * log y * log ((1 - y)/(1 + y)) ] = -log((1-y)/(1+y)) / (2y) + log y / (1 - y^2)
  -- Wait: d/dy [ log ((1 - y)/(1 + y)) ] = -2 / (1 - y^2)!
  -- So d/dy [ (1/2) * log y * log ((1-y)/(1+y)) ] = log((1-y)/(1+y)) / (2y) - log y / (1 - y^2)
  --                                                = log(ψ y) / (2y) + qFn y !!
  have hibp_deriv : ∀ y ∈ Set.uIcc c η,
      HasDerivAt (fun u : ℝ => Real.log u * Real.log (ψ u) / 2)
        (Real.log (ψ y) / (2 * y) + qFn y) y := by
    intro y hy
    rw [Set.uIcc_of_le hc_ltη.le] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hc_pos hy.1
    have hy_lt1 : y < 1 := lt_of_le_of_lt hy.2 hη_lt1
    have hψ_pos : 0 < ψ y := div_pos (by linarith) (by linarith)
    have hd1 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy_pos.ne'
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (ψ u)) (ψ' y / ψ y) y :=
      (hψ_deriv y (by rw [Set.uIcc_of_le hc_ltη.le]; exact hy)).log hψ_pos.ne'
    refine ((hd1.mul hd2).div_const 2).congr_deriv ?_
    rw [qFn, if_neg hy_lt1.ne]
    simp only [ψ, ψ']
    have h1 : 1 + y ≠ 0 := by linarith
    have h2 : 1 - y ≠ 0 := by linarith
    have h3 : 1 - y ^ 2 ≠ 0 := by nlinarith
    field_simp [hy_pos.ne', h1, h2, h3]; ring
  have hlog_cont : ContinuousOn (fun y : ℝ => Real.log (ψ y) / (2 * y)) (Set.Icc c η) := by
    refine ContinuousOn.div ?_ (by fun_prop) (fun y hy => by linarith [lt_of_lt_of_le hc_pos hy.1])
    refine ContinuousOn.log ?_ (fun y hy => ?_)
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun y hy => by linarith [lt_of_lt_of_le hc_pos hy.1])
    · exact (div_pos (by linarith [lt_of_le_of_lt hy.2 hη_lt1]) (by linarith [lt_of_lt_of_le hc_pos hy.1])).ne'
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hibp_deriv
    ((hlog_cont.intervalIntegrable_of_Icc hc_ltη.le).add hq_int2)
  rw [intervalIntegral.integral_add (hlog_cont.intervalIntegrable_of_Icc hc_ltη.le) hq_int2,
      show ψ η = ε from hη_inv, show ψ c = c from hc_fix] at hibp
  have hsq_c : Real.log c * Real.log c / 2 = (Real.log c) ^ 2 / 2 := by ring
  linarith

private lemma integral_neg_log_mul_pow (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (-Real.log x) * x ^ (2 * n) =
      (b ^ (2 * n + 1) * (1 - (2 * (n : ℝ) + 1) * Real.log b) -
        a ^ (2 * n + 1) * (1 - (2 * (n : ℝ) + 1) * Real.log a)) / (2 * (n : ℝ) + 1) ^ 2 := by
  let F : ℝ → ℝ := fun x =>
    x ^ (2 * n + 1) * (1 - (2 * (n : ℝ) + 1) * Real.log x) / (2 * (n : ℝ) + 1) ^ 2
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt F ((-Real.log x) * x ^ (2 * n)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun u : ℝ => u ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n)) x := by
      simpa using hasDerivAt_pow (2 * n + 1) x
    have h2 : HasDerivAt (fun u : ℝ => 1 - (2 * (n : ℝ) + 1) * Real.log u)
        (-((2 * (n : ℝ) + 1) * x⁻¹)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((Real.hasDerivAt_log hx_pos.ne').const_mul (2 * (n : ℝ) + 1))
    refine ((h1.mul h2).div_const ((2 * (n : ℝ) + 1) ^ 2)).congr_deriv ?_
    push_cast
    have hm : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hm, hx_pos.ne']; ring
  have hc : ContinuousOn (fun x : ℝ => (-Real.log x) * x ^ (2 * n)) (Set.Icc a b) :=
    ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.log continuousOn_id
      (fun x hx => (lt_of_lt_of_le ha hx.1).ne'))) (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hab)]
  simp only [F]
  ring

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbd : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ‖ε * Real.log ε‖ ≤ 2 * Real.sqrt ε := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
    have hlog_neg : Real.log ε ≤ 0 := Real.log_nonpos hε.1.le hε.2.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε.1, abs_of_nonpos hlog_neg]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
    rw [Real.log_inv, Real.log_sqrt hε.1.le] at hinv
    have h1 : -Real.log ε ≤ 2 * (Real.sqrt ε)⁻¹ := by linarith
    calc ε * (-Real.log ε) ≤ ε * (2 * (Real.sqrt ε)⁻¹) := mul_le_mul_of_nonneg_left h1 hε.1.le
      _ = 2 * Real.sqrt ε := by
          have hsq2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.1.le
          field_simp [hsq_pos.ne']
          linarith
  have hsqrt0 : Tendsto (fun ε : ℝ => 2 * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ => 2 * Real.sqrt ε) (0 : ℝ) :=
      continuousAt_const.mul (Real.continuous_sqrt.continuousAt)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbd hsqrt0

private lemma tendsto_integral_qFn_to_odd_zeta :
    Tendsto (fun ε : ℝ => ∫ x in ε..((1 - ε) / (1 + ε)), qFn x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ 2)) := by
  -- Use uniform geometric series expansion of qFn on [ε, η] for each ε in (0, 1/4)!
  -- First, for any ε in (0, 1/4), η = (1 - ε)/(1 + ε) ∈ (ε, 1):
  --   ∫_ε^η qFn x = ∑' n, ∫_ε^η (-log x) * x^(2n)
  -- And each term is ≤ 1 / (2n + 1)^2, and tends to 1 / (2n + 1)^2 as ε → 0+!
  have hs_odd : Summable (fun n : ℕ => 1 / (2 * (n : ℝ) + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_inv_sq_succ
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hterm_le : ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 → ∀ n : ℕ,
      ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n) ≤ 1 / (2 * (n : ℝ) + 1) ^ 2 := by
    intro ε hε hε4 n
    set η : ℝ := (1 - ε) / (1 + ε)
    have hη_lt1 : η < 1 := by simp only [η]; rw [div_lt_one (by linarith)]; linarith
    have hεη : ε ≤ η := by simp only [η]; rw [le_div_iff₀ (by linarith)]; nlinarith
    rw [integral_neg_log_mul_pow n hε hεη]
    have hη_pos : 0 < η := lt_of_lt_of_le hε hεη
    -- f(u) = u^(2n+1) * (1 - (2n+1) log u) is strictly increasing on (0, 1] with f(0+) = 0, f(1) = 1!
    have hf_a : 0 ≤ ε ^ (2 * n + 1) * (1 - (2 * (n : ℝ) + 1) * Real.log ε) := by
      have hlog : Real.log ε ≤ 0 := Real.log_nonpos hε.le (by linarith)
      exact mul_nonneg (pow_nonneg hε.le _) (by nlinarith)
    have hf_b : η ^ (2 * n + 1) * (1 - (2 * (n : ℝ) + 1) * Real.log η) ≤ 1 := by
      -- Since log(1/η) <= 1/η - 1, wait: for u = η^(2n+1) in (0, 1): u * (1 - log u) <= 1!
      -- Because log u = -log(1/u) >= 1 - 1/u => 1 - log u <= 1/u => u * (1 - log u) <= 1!
      set u : ℝ := η ^ (2 * n + 1)
      have hu_pos : 0 < u := pow_pos hη_pos _
      have hlu : Real.log u = (2 * (n : ℝ) + 1) * Real.log η := by
        simp only [u, Real.log_pow]; push_cast; ring
      rw [← hlu]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at hinv
      have h1 : 1 - Real.log u ≤ u⁻¹ := by linarith
      calc u * (1 - Real.log u) ≤ u * u⁻¹ := mul_le_mul_of_nonneg_left h1 hu_pos.le
        _ = 1 := mul_inv_cancel₀ hu_pos.ne'
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hterm_nonneg : ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 → ∀ n : ℕ,
      0 ≤ ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n) := by
    intro ε hε hε4 n
    set η : ℝ := (1 - ε) / (1 + ε)
    have hη_lt1 : η < 1 := by simp only [η]; rw [div_lt_one (by linarith)]; linarith
    have hεη : ε ≤ η := by simp only [η]; rw [le_div_iff₀ (by linarith)]; nlinarith
    refine intervalIntegral.integral_nonneg hεη fun x hx => ?_
    have hlog : Real.log x ≤ 0 := Real.log_nonpos (lt_of_lt_of_le hε hx.1).le (hx.2.trans hη_lt1.le)
    exact mul_nonneg (by linarith) (pow_nonneg (lt_of_lt_of_le hε hx.1).le _)
  -- For any fixed ε ∈ (0, 1/4), ∫_ε^η qFn x = ∑' n, ∫_ε^η (-log x) * x^(2n)
  have hseries : ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∫ x in ε..((1 - ε) / (1 + ε)), qFn x =
        ∑' n : ℕ, ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n) := by
    intro ε hε hε4
    set η : ℝ := (1 - ε) / (1 + ε)
    have hη_lt1 : η < 1 := by simp only [η]; rw [div_lt_one (by linarith)]; linarith
    have hεη : ε ≤ η := by simp only [η]; rw [le_div_iff₀ (by linarith)]; nlinarith
    have hhs : Summable (fun n : ℕ => ∫ x in ε..η, (-Real.log x) * x ^ (2 * n)) :=
      Summable.of_nonneg_of_le (hterm_nonneg ε hε hε4) (hterm_le ε hε hε4) hs_odd
    have hpart : ∀ N : ℕ,
        (∫ x in ε..η, qFn x) - ∑ n ∈ Finset.range N, ∫ x in ε..η, (-Real.log x) * x ^ (2 * n) =
        ∫ x in ε..η, qFn x * x ^ (2 * N) := by
      intro N
      rw [← intervalIntegral.integral_finsetSum]
      · rw [← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hεη] at hx
          have hx_lt1 : x < 1 := lt_of_le_of_lt hx.2 hη_lt1
          rw [qFn, if_neg hx_lt1.ne]
          have hgeom : ∑ n ∈ Finset.range N, (x ^ 2) ^ n = (1 - (x ^ 2) ^ N) / (1 - x ^ 2) := by
            have hx2_ne : x ^ 2 ≠ 1 := ne_of_lt (by nlinarith [lt_of_lt_of_le hε hx.1, hx_lt1])
            rw [geom_sum_eq hx2_ne N]
            have h1 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hx2_ne
            have h2 : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hx2_ne.symm
            field_simp [h1, h2]; ring
          have hsum : ∑ n ∈ Finset.range N, (-Real.log x) * x ^ (2 * n) =
              (-Real.log x) * ∑ n ∈ Finset.range N, (x ^ 2) ^ n := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by rw [pow_mul]
          rw [hsum, hgeom, ← pow_mul]
          have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [lt_of_lt_of_le hε hx.1]
          field_simp [hne]; ring
        · exact ((continuousOn_qFn_clean hε).mono (Set.Icc_subset_Icc_right hη_lt1.le)).intervalIntegrable_of_Icc hεη
        · refine ContinuousOn.intervalIntegrable_of_Icc hεη ?_
          refine continuousOn_finsetSum _ fun n _ => ?_
          exact ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.log continuousOn_id
            (fun x hx => (lt_of_lt_of_le hε hx.1).ne'))) (by fun_prop)
      · intro n _
        exact (ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.log continuousOn_id
          (fun x hx => (lt_of_lt_of_le hε hx.1).ne'))) (by fun_prop)).intervalIntegrable_of_Icc hεη
    -- As N → ∞, ∫_ε^η qFn x * x^(2N) ≤ (∫_ε^η qFn x) * η^(2N) → 0
    have hrem : Tendsto (fun N : ℕ => ∫ x in ε..η, qFn x * x ^ (2 * N)) atTop (𝓝 0) := by
      have hq_nonneg : ∀ x ∈ Set.Icc ε η, 0 ≤ qFn x := by
        intro x hx
        have hx_lt1 : x < 1 := lt_of_le_of_lt hx.2 hη_lt1
        rw [qFn, if_neg hx_lt1.ne]
        have hlog : Real.log x ≤ 0 := Real.log_nonpos (lt_of_lt_of_le hε hx.1).le hx_lt1.le
        exact div_nonneg (by linarith) (by nlinarith [lt_of_lt_of_le hε hx.1])
      have hq_int : IntervalIntegrable qFn volume ε η :=
        ((continuousOn_qFn_clean hε).mono (Set.Icc_subset_Icc_right hη_lt1.le)).intervalIntegrable_of_Icc hεη
      have hbd : ∀ N : ℕ, ‖∫ x in ε..η, qFn x * x ^ (2 * N)‖ ≤ (∫ x in ε..η, qFn x) * η ^ (2 * N) := by
        intro N
        have hnn : 0 ≤ ∫ x in ε..η, qFn x * x ^ (2 * N) :=
          intervalIntegral.integral_nonneg hεη fun x hx =>
            mul_nonneg (hq_nonneg x hx) (pow_nonneg (lt_of_lt_of_le hε hx.1).le _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on hεη
          (hq_int.mul_continuousOn (by fun_prop))
          (hq_int.mul_const _)
          (fun x hx => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (lt_of_lt_of_le hε hx.1).le hx.2 _) (hq_nonneg x hx))
      have hpow0 : Tendsto (fun N : ℕ => (∫ x in ε..η, qFn x) * (η ^ 2) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg η)
          (by nlinarith [lt_of_lt_of_le hε hεη, hη_lt1])).const_mul (∫ x in ε..η, qFn x)
      exact squeeze_zero_norm (fun N => by simpa [pow_mul] using hbd N) hpow0
    have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ∫ x in ε..η, (-Real.log x) * x ^ (2 * n))
        atTop (𝓝 (∫ x in ε..η, qFn x)) := by
      have h1 : Tendsto (fun N : ℕ => (∫ x in ε..η, qFn x) - ∫ x in ε..η, qFn x * x ^ (2 * N))
          atTop (𝓝 (∫ x in ε..η, qFn x)) := by
        simpa using tendsto_const_nhds.sub hrem
      refine h1.congr fun N => ?_
      linarith [hpart N]
    exact tendsto_nhds_unique hlim hhs.hasSum.tendsto_sum_nat
  -- Now pass ε → 0+ using epsilon-N tail splitting!
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  -- Pick K so that ∑_{n >= K} 1/(2n+1)^2 < δ / 2
  have htail : Tendsto (fun K : ℕ => (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ 2) -
      ∑ n ∈ Finset.range K, 1 / (2 * (n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ 2)).sub hs_odd.hasSum.tendsto_sum_nat
    rwa [sub_self] at h
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail) (δ / 2) (by linarith)
  have hK' : (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ 2) -
      ∑ n ∈ Finset.range K, 1 / (2 * (n : ℝ) + 1) ^ 2 < δ / 2 := by
    have h := hK K le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  -- For each n < K, the n-th integral tends to 1/(2n+1)^2 as ε → 0+!
  have hfin_lim : Tendsto (fun ε : ℝ =>
      ∑ n ∈ Finset.range K, (1 / (2 * (n : ℝ) + 1) ^ 2 -
        ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hterm_lim : ∀ n : ℕ,
        Tendsto (fun ε : ℝ => 1 / (2 * (n : ℝ) + 1) ^ 2 -
          ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro n
      have hcongr : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          1 / (2 * (n : ℝ) + 1) ^ 2 -
            ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n) =
          (1 - (((1 - ε) / (1 + ε)) ^ (2 * n + 1) *
            (1 - (2 * (n : ℝ) + 1) * Real.log ((1 - ε) / (1 + ε))) -
            ε ^ (2 * n + 1) * (1 - (2 * (n : ℝ) + 1) * Real.log ε))) /
            (2 * (n : ℝ) + 1) ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε
        have hεη : ε ≤ (1 - ε) / (1 + ε) := by
          rw [le_div_iff₀ (by linarith [hε.1])]; nlinarith [hε.1, hε.2]
        rw [integral_neg_log_mul_pow n hε.1 hεη, ← sub_div]
      rw [tendsto_congr' hcongr]
      have hη_lim : Tendsto (fun ε : ℝ => (1 - ε) / (1 + ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : ContinuousAt (fun ε : ℝ => (1 - ε) / (1 + ε)) (0 : ℝ) :=
          (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id) (by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hlogη : Tendsto (fun ε : ℝ => Real.log ((1 - ε) / (1 + ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hη_lim
      have h1 : Tendsto (fun ε : ℝ => ((1 - ε) / (1 + ε)) ^ (2 * n + 1) *
          (1 - (2 * (n : ℝ) + 1) * Real.log ((1 - ε) / (1 + ε)))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (hη_lim.pow (2 * n + 1)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlogη.const_mul (2 * (n : ℝ) + 1)))
      have hmul_log : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_mul_log_nhdsGT_zero
      have h2 : Tendsto (fun ε : ℝ => ε ^ (2 * n + 1) * (1 - (2 * (n : ℝ) + 1) * Real.log ε))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hrew : ∀ ε : ℝ, ε ^ (2 * n + 1) * (1 - (2 * (n : ℝ) + 1) * Real.log ε) =
            ε ^ (2 * n + 1) - (2 * (n : ℝ) + 1) * ε ^ (2 * n) * (ε * Real.log ε) := by
          intro ε; rw [pow_succ]; ring
        simp_rw [hrew]
        have hp1 : Tendsto (fun ε : ℝ => ε ^ (2 * n + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [zero_pow (Nat.succ_ne_zero _)] using
            ((continuous_pow (2 * n + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        have hp2 : Tendsto (fun ε : ℝ => (2 * (n : ℝ) + 1) * ε ^ (2 * n)) (𝓝[>] (0 : ℝ))
            (𝓝 ((2 * (n : ℝ) + 1) * (0 : ℝ) ^ (2 * n))) :=
          (((continuous_pow (2 * n)).const_mul (2 * (n : ℝ) + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using hp1.sub (hp2.mul hmul_log)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.sub h2)).div_const ((2 * (n : ℝ) + 1) ^ 2))
    simpa using tendsto_finsetSum (Finset.range K) (fun n _ => hterm_lim n)
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hfin_lim (δ / 2) (by linarith)
  refine ⟨min (1 / 4) r, lt_min (by norm_num) hr_pos, fun ε hε hεd => ?_⟩
  have hε0 : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hεd
  have hε4 : ε < 1 / 4 := lt_of_lt_of_le hεd (min_le_left _ _)
  have hεr : ε < r := lt_of_lt_of_le hεd (min_le_right _ _)
  rw [Real.dist_eq, hseries ε hε0 hε4]
  have hs_eps : Summable (fun n : ℕ => ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n)) :=
    Summable.of_nonneg_of_le (hterm_nonneg ε hε0 hε4) (hterm_le ε hε0 hε4) hs_odd
  have hle_sum : ∑' n : ℕ, ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n) ≤
      ∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ 2 :=
    Summable.tsum_le_tsum (hterm_le ε hε0 hε4) hs_eps hs_odd
  rw [abs_of_nonpos (sub_nonpos.mpr hle_sum), neg_sub]
  have hpart_le : ∑ n ∈ Finset.range K, ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n) ≤
      ∑' n : ℕ, ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n) :=
    hs_eps.sum_le_tsum (Finset.range K) (fun n _ => hterm_nonneg ε hε0 hε4 n)
  have hfin_lt : ∑ n ∈ Finset.range K, (1 / (2 * (n : ℝ) + 1) ^ 2 -
      ∫ x in ε..((1 - ε) / (1 + ε)), (-Real.log x) * x ^ (2 * n)) < δ / 2 := by
    have h := hr hε0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεr)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  rw [Finset.sum_sub_distrib] at hfin_lt
  linarith

private lemma omegaA_zero_eq_omegaB_zero : omegaA 0 = omegaB 0 := by
  rw [omegaA_zero_eq, omegaB_zero_eq, tsum_aSeq_div_even, tsum_aSeq_div_odd,
      integral_hDiv_eq_two_integral_qFn]
  set c : ℝ := Real.sqrt 2 - 1
  have hc_pos : 0 < c := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hc_lt1 : c < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlog_sq : (Real.log (1 + Real.sqrt 2)) ^ 2 = (Real.log c) ^ 2 := by
    have hinv : 1 + Real.sqrt 2 = c⁻¹ := by
      simp only [c]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 - 1 ≠ 0 := hc_pos.ne'
      field_simp [hne]; nlinarith
    rw [hinv, Real.log_inv, neg_sq]
  rw [hlog_sq]
  -- Pass ε → 0+ in mobius_compact_identity!
  have hrhs_lim :
      Tendsto (fun ε : ℝ =>
          2 * (∫ x in c..((1 - ε) / (1 + ε)), qFn x) + (Real.log c) ^ 2 / 2 -
            Real.log ((1 - ε) / (1 + ε)) * Real.log ε / 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 (2 * (∫ x in c..1, qFn x) + (Real.log c) ^ 2 / 2)) := by
    have hη_lim : Tendsto (fun ε : ℝ => (1 - ε) / (1 + ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ => (1 - ε) / (1 + ε)) (0 : ℝ) :=
        (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hint_lim : Tendsto (fun ε : ℝ => ∫ x in c..((1 - ε) / (1 + ε)), qFn x)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in c..1, qFn x)) := by
      have hq_cont := continuousOn_qFn_clean hc_pos
      -- Bound |∫_c^η qFn - ∫_c^1 qFn| = |∫_η^1 qFn| <= M * |1 - η| → 0
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
      have hM0 : 0 ≤ M := by
        have := hM c ⟨le_rfl, hc_lt1.le⟩
        exact (norm_nonneg _).trans this
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      have h1 : Tendsto (fun ε : ℝ => M * (1 - (1 - ε) / (1 + ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hη_lim).const_mul M
      obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp h1 δ hδ
      refine ⟨min c r, lt_min hc_pos hr_pos, fun ε hε hεd => ?_⟩
      have hε0 : 0 < ε := hε
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hεd
      have hεc : ε < c := lt_of_lt_of_le hεd (min_le_left _ _)
      have hεr : ε < r := lt_of_lt_of_le hεd (min_le_right _ _)
      set η : ℝ := (1 - ε) / (1 + ε)
      have hc_ltη : c < η := by
        simp only [η]; rw [lt_div_iff₀ (by linarith)]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hc_eq : c ^ 2 + 2 * c = 1 := by simp only [c]; nlinarith
        nlinarith
      have hη_lt1 : η < 1 := by simp only [η]; rw [div_lt_one (by linarith)]; linarith
      have hi1 : IntervalIntegrable qFn volume c η :=
        (hq_cont.mono (Set.Icc_subset_Icc_right hη_lt1.le)).intervalIntegrable_of_Icc hc_ltη.le
      have hi2 : IntervalIntegrable qFn volume η 1 :=
        (hq_cont.mono (Set.Icc_subset_Icc_left hc_ltη.le)).intervalIntegrable_of_Icc hη_lt1.le
      rw [Real.dist_eq, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      rw [show (∫ x in c..η, qFn x) - ((∫ x in c..η, qFn x) + ∫ x in η..1, qFn x) =
          -(∫ x in η..1, qFn x) by ring, abs_neg]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := 1) (C := M)
        (fun x hx => by
          rw [Set.uIoc_of_le hη_lt1.le] at hx
          exact hM x ⟨hc_ltη.le.trans hx.1.le, hx.2⟩)
      rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - η)] at hbd
      have hr' := hr hε0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεr)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM0 (by linarith))] at hr'
      exact hbd.trans_lt hr'
    -- And log((1-ε)/(1+ε)) * log ε → 0 as ε → 0+ since log((1-ε)/(1+ε)) / ε → -2 and ε * log ε → 0!
    have hlog_prod : Tendsto (fun ε : ℝ => Real.log ((1 - ε) / (1 + ε)) * Real.log ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hd : HasDerivAt (fun ε : ℝ => Real.log ((1 - ε) / (1 + ε))) (-2) (0 : ℝ) := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) (0 : ℝ) := by
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
        have h2 : HasDerivAt (fun u : ℝ => 1 + u) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id' (0 : ℝ))
        have h3 := (h1.div h2 (by norm_num)).log (by norm_num)
        refine h3.congr_deriv ?_; norm_num
      have hslope : Tendsto (fun ε : ℝ => Real.log ((1 - ε) / (1 + ε)) / ε) (𝓝[>] (0 : ℝ)) (𝓝 (-2)) := by
        have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simp [slope_def_field, Real.log_one]
      have hmul := hslope.mul tendsto_mul_log_nhdsGT_zero
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ε ≠ 0 := ne_of_gt hε
      field_simp [hne]
    simpa using ((hint_lim.const_mul 2).add tendsto_const_nhds).sub (hlog_prod.div_const 2)
  have hlhs_eq :
      (fun ε : ℝ => ∫ x in ε..((1 - ε) / (1 + ε)), qFn x) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => 2 * (∫ x in c..((1 - ε) / (1 + ε)), qFn x) + (Real.log c) ^ 2 / 2 -
        Real.log ((1 - ε) / (1 + ε)) * Real.log ε / 2) := by
    filter_upwards [Ioo_mem_nhdsGT hc_pos] with ε hε
    exact mobius_compact_identity hε.1 hε.2
  have hlhs_lim := tendsto_integral_qFn_to_odd_zeta.congr' hlhs_eq
  exact (tendsto_nhds_unique hlhs_lim hrhs_lim).symm

/-! ### Section 6: Final convergence proof -/

theorem main :
    Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, OMA.S_mo_506695.summand (j + 1))
      Filter.atTop (nhds (0 : ℝ)) := by
  have hpart : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, OMA.S_mo_506695.summand (j + 1) =
        48 * cumM N * (omegaB N - omegaA N) := by
    intro N
    rw [partial_sum_eq N, omegaA_zero_eq_omegaB_zero]
    ring
  simp_rw [hpart]
  set Z : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2
  have hZ : 0 ≤ Z := tsum_nonneg fun n => by positivity
  -- Bound |48 * cumM N * (omegaB N - omegaA N)| <= 48 * (1/5)^N * ((2N+1)^3 + 12*(3N+4)) * Z → 0
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖48 * cumM N * (omegaB N - omegaA N)‖ ≤
        48 * Z * (((2 * (N : ℝ) + 1) ^ 3 + 12 * (3 * (N : ℝ) + 4)) * (1 / 5 : ℝ) ^ N) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48),
        abs_of_nonneg (cumM_nonneg N)]
    have hdiff : |omegaB N - omegaA N| ≤
        ((2 * (N : ℝ) + 1) ^ 3 + 12 * (3 * (N : ℝ) + 4)) * Z := by
      calc |omegaB N - omegaA N| ≤ |omegaB N| + |omegaA N| := abs_sub _ _
        _ ≤ (2 * (N : ℝ) + 1) ^ 3 * Z + 12 * (3 * (N : ℝ) + 4) * Z :=
            add_le_add (abs_omegaB_bound N) (abs_omegaA_bound N hN)
        _ = ((2 * (N : ℝ) + 1) ^ 3 + 12 * (3 * (N : ℝ) + 4)) * Z := by ring
    calc 48 * cumM N * |omegaB N - omegaA N|
        ≤ 48 * (1 / 5 : ℝ) ^ N * (((2 * (N : ℝ) + 1) ^ 3 + 12 * (3 * (N : ℝ) + 4)) * Z) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (cumM_le_pow N) (by norm_num))
            hdiff (abs_nonneg _) (by positivity)
      _ = 48 * Z * (((2 * (N : ℝ) + 1) ^ 3 + 12 * (3 * (N : ℝ) + 4)) * (1 / 5 : ℝ) ^ N) := by ring
  -- Poly * (1/5)^N → 0
  have hpoly_lim : Tendsto (fun N : ℕ =>
      ((2 * (N : ℝ) + 1) ^ 3 + 12 * (3 * (N : ℝ) + 4)) * (1 / 5 : ℝ) ^ N) atTop (𝓝 0) := by
    have hpow : ∀ m : ℕ, Tendsto (fun N : ℕ => ((N : ℝ) ^ m) * (1 / 5 : ℝ) ^ N) atTop (𝓝 0) := by
      intro m
      simpa [one_div, inv_pow, div_eq_mul_inv] using
        tendsto_pow_const_div_const_pow_of_one_lt m (show (1 : ℝ) < 5 by norm_num)
    have hexp : ∀ N : ℕ,
        ((2 * (N : ℝ) + 1) ^ 3 + 12 * (3 * (N : ℝ) + 4)) * (1 / 5 : ℝ) ^ N =
          8 * ((N : ℝ) ^ 3 * (1 / 5 : ℝ) ^ N) +
          12 * ((N : ℝ) ^ 2 * (1 / 5 : ℝ) ^ N) +
          42 * ((N : ℝ) ^ 1 * (1 / 5 : ℝ) ^ N) +
          49 * ((N : ℝ) ^ 0 * (1 / 5 : ℝ) ^ N) := by
      intro N; ring
    simp_rw [hexp]
    simpa using ((((hpow 3).const_mul 8).add ((hpow 2).const_mul 12)).add
      ((hpow 1).const_mul 42)).add ((hpow 0).const_mul 49)
  exact squeeze_zero_norm' hbound (by simpa using hpoly_lim.const_mul (48 * Z))

end MO506695

theorem OMA.solution : type_of% @OMA.S_mo_506695.main := MO506695.main

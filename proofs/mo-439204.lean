import OMAStatements.S_mo_439204
import Mathlib

/-!
Proof of OMA.S_mo_439204.main: integrability and strict monotonicity on (0, 1)
of the parameter-dependent integral from MathOverflow 439204.

Acknowledgements: the spectral / Mittag-Leffler strategy f(x) = (pi / a) * F'(x)
with F(x) = E_x(-a * 2^x) follows Mainardi's spectral representation and the
teamwork note by @FelixGraeber on lefttosolve.com/p/mo-439204.
-/

namespace OMA.Proof_mo_439204

open MeasureTheory Set Filter Topology Real
open scoped BigOperators
open OMA.S_mo_439204

/-! ### Section 1: Denominator bounds, integrability, and differentiation under the integral sign -/

lemma a_pos : (0 : ℝ) < a := by norm_num [a]

lemma a_eq : a = 1 / 10 := rfl

lemma den_eq_sq_add_sq (x s : ℝ) :
    den x s = (s ^ x + a * Real.cos (Real.pi * x)) ^ 2 + (a * Real.sin (Real.pi * x)) ^ 2 := by
  unfold den
  have hsc : Real.cos (Real.pi * x) ^ 2 + Real.sin (Real.pi * x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Real.pi * x)
  nlinarith

lemma den_pos {x s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < den x s := by
  rw [den_eq_sq_add_sq]
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have h2 : 0 < (a * Real.sin (Real.pi * x)) ^ 2 := sq_pos_of_pos (mul_pos a_pos hsin)
  linarith [sq_nonneg (s ^ x + a * Real.cos (Real.pi * x))]

lemma den_ge_one_sub_abs_cos {x s : ℝ} (hs : 0 < s) :
    (1 - |Real.cos (Real.pi * x)|) * ((s ^ x) ^ 2 + a ^ 2) ≤ den x s := by
  unfold den
  have h1 : 0 ≤ s ^ x := le_of_lt (Real.rpow_pos_of_pos hs x)
  have h2 : 0 ≤ a := le_of_lt a_pos
  have h3 : 2 * a * s ^ x ≤ (s ^ x) ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (s ^ x - a)]
  have h4 : -|Real.cos (Real.pi * x)| ≤ Real.cos (Real.pi * x) := neg_abs_le _
  have h5 : -|Real.cos (Real.pi * x)| * (2 * a * s ^ x) ≤
      Real.cos (Real.pi * x) * (2 * a * s ^ x) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  have h6 : |Real.cos (Real.pi * x)| * (2 * a * s ^ x) ≤
      |Real.cos (Real.pi * x)| * ((s ^ x) ^ 2 + a ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  nlinarith

lemma abs_cos_pi_lt_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : |Real.cos (Real.pi * x)| < 1 := by
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hsq : Real.cos (Real.pi * x) ^ 2 < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi * x), sq_pos_of_pos hsin]
  have hlt : |Real.cos (Real.pi * x)| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (Real.cos (Real.pi * x))]

/-- Kernel before taking x-derivative, parameterized by t >= 0. -/
noncomputable def H (x t s : ℝ) : ℝ :=
  Real.exp (-t * s) * (s ^ (x - 1) * Real.sin (Real.pi * x) / den x s)

noncomputable def G (x t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), H x t s

lemma hasDerivAt_const_rpow_aux {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun y : ℝ => s ^ y) (s ^ x * Real.log s) x := by
  have heq : (fun y : ℝ => s ^ y) = (fun y : ℝ => Real.exp (Real.log s * y)) := by
    ext y; exact Real.rpow_def_of_pos hs y
  rw [heq]
  have h1 : HasDerivAt (fun y : ℝ => Real.log s * y) (Real.log s) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.log s)
  have h2 := h1.exp
  rw [← Real.rpow_def_of_pos hs x] at h2
  exact h2

lemma hasDerivAt_H_two {x s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) :
    HasDerivAt (fun y => H y 2 s) (integrand x s) x := by
  have hden : den x s ≠ 0 := (den_pos hx).ne'
  have hsx : HasDerivAt (fun y : ℝ => s ^ y) (s ^ x * Real.log s) x :=
    hasDerivAt_const_rpow_aux hs x
  have hsxm1 : HasDerivAt (fun y : ℝ => s ^ (y - 1)) (s ^ (x - 1) * Real.log s) x := by
    have heq : (fun y : ℝ => s ^ (y - 1)) = (fun y : ℝ => Real.exp (Real.log s * (y - 1))) := by
      ext y; exact Real.rpow_def_of_pos hs (y - 1)
    rw [heq]
    have h1 : HasDerivAt (fun y : ℝ => Real.log s * (y - 1)) (Real.log s) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      simpa [mul_one] using hsub.const_mul (Real.log s)
    have h2 := h1.exp
    rw [← Real.rpow_def_of_pos hs (x - 1)] at h2
    exact h2
  have hpi : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y))
      (Real.cos (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_sin (Real.pi * x)).comp x hpi
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_cos (Real.pi * x)).comp x hpi
  have hnum : HasDerivAt (fun y : ℝ => s ^ (y - 1) * Real.sin (Real.pi * y))
      (s ^ (x - 1) * Real.log s * Real.sin (Real.pi * x) +
        s ^ (x - 1) * (Real.cos (Real.pi * x) * Real.pi)) x :=
    hsxm1.mul hsin
  have hden_d : HasDerivAt (fun y : ℝ => den y s)
      (2 * s ^ x * (s ^ x * Real.log s) +
        (2 * a * (s ^ x * Real.log s) * Real.cos (Real.pi * x) +
          2 * a * s ^ x * (-Real.sin (Real.pi * x) * Real.pi))) x := by
    have hsq : HasDerivAt (fun y : ℝ => (s ^ y) ^ 2) (2 * s ^ x * (s ^ x * Real.log s)) x := by
      have hm := hsx.mul hsx
      have heq : (fun y : ℝ => (s ^ y) ^ 2) = (fun y : ℝ => s ^ y * s ^ y) := by
        ext y; exact sq (s ^ y)
      rw [heq]
      have hval : s ^ x * Real.log s * s ^ x + s ^ x * (s ^ x * Real.log s) =
          2 * s ^ x * (s ^ x * Real.log s) := by ring
      rwa [hval] at hm
    have h2 : HasDerivAt (fun y : ℝ => 2 * a * s ^ y * Real.cos (Real.pi * y))
        (2 * a * (s ^ x * Real.log s) * Real.cos (Real.pi * x) +
          2 * a * s ^ x * (-Real.sin (Real.pi * x) * Real.pi)) x :=
      (hsx.const_mul (2 * a)).mul hcos
    have hsum := (hsq.add h2).add_const (a ^ 2)
    simpa [den] using hsum
  have hq : HasDerivAt (fun y : ℝ => H y 2 s)
      (Real.exp (-2 * s) *
        ((s ^ (x - 1) * Real.log s * Real.sin (Real.pi * x) +
            s ^ (x - 1) * (Real.cos (Real.pi * x) * Real.pi)) * den x s -
          s ^ (x - 1) * Real.sin (Real.pi * x) *
            (2 * s ^ x * (s ^ x * Real.log s) +
              (2 * a * (s ^ x * Real.log s) * Real.cos (Real.pi * x) +
                2 * a * s ^ x * (-Real.sin (Real.pi * x) * Real.pi)))) / den x s ^ 2) x := by
    have := (hnum.div hden_d hden).const_mul (Real.exp (-2 * s))
    simpa [H, mul_div_assoc] using this
  have hval :
      Real.exp (-2 * s) *
        ((s ^ (x - 1) * Real.log s * Real.sin (Real.pi * x) +
            s ^ (x - 1) * (Real.cos (Real.pi * x) * Real.pi)) * den x s -
          s ^ (x - 1) * Real.sin (Real.pi * x) *
            (2 * s ^ x * (s ^ x * Real.log s) +
              (2 * a * (s ^ x * Real.log s) * Real.cos (Real.pi * x) +
                2 * a * s ^ x * (-Real.sin (Real.pi * x) * Real.pi)))) / den x s ^ 2 =
      integrand x s := by
    unfold integrand den
    have hsc : Real.cos (Real.pi * x) ^ 2 + Real.sin (Real.pi * x) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (Real.pi * x)
    congr 1
    linear_combination 2 * Real.pi * a * s ^ x * s ^ (x - 1) * Real.exp (-2 * s) * hsc
  rwa [hval] at hq

lemma log_le_rpow_inv {s ε : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    |Real.log s| ≤ (1 / ε) * s ^ (-ε) := by
  have hlog_nonpos : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1
  rw [abs_of_nonpos hlog_nonpos]
  have h1 : 0 < s ^ (-ε) := Real.rpow_pos_of_pos hs0 (-ε)
  have h2 : Real.log (s ^ (-ε)) ≤ s ^ (-ε) :=
    (Real.log_le_sub_one_of_pos h1).trans (by linarith)
  rw [Real.log_rpow hs0] at h2
  have h3 : ε * (-Real.log s) ≤ s ^ (-ε) := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hε]
  linarith

lemma integrableOn_rpow_Ioc {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun s : ℝ => s ^ p) (Ioc (0 : ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact intervalIntegral.intervalIntegrable_rpow' hp

lemma integrableOn_exp_neg_Ioi :
    IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi (1 : ℝ)) := by
  have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) (1 : ℝ)
  simpa using h

lemma integrableOn_dom_Ioi {p : ℝ} (hp : -1 < p) (C : ℝ) :
    IntegrableOn (fun s : ℝ => if s ≤ 1 then C * s ^ p else C * Real.exp (-s)) (Ioi (0 : ℝ)) := by
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hs; by_cases h : s ≤ 1 <;> [left; right] <;> [exact ⟨hs, h⟩; linarith]
    · rintro (⟨hs, _⟩ | hs) <;> linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · exact IntegrableOn.congr_fun ((integrableOn_rpow_Ioc hp).const_mul C)
      (fun s hs => by simp [hs.2]) measurableSet_Ioc
  · exact IntegrableOn.congr_fun (integrableOn_exp_neg_Ioi.const_mul C)
      (fun s hs => by simp [not_le.mpr (mem_Ioi.mp hs)]) measurableSet_Ioi

lemma exp_neg_mul_le_exp_neg {s : ℝ} (hs : 1 < s) :
    s ^ 3 * Real.exp (-2 * s) ≤ 6 * Real.exp (-s) := by
  have h0 : 0 ≤ s := by linarith
  have hpow : s ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp s :=
    Real.pow_div_factorial_le_exp s h0 3
  have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfact] at hpow
  have h1 : s ^ 3 ≤ 6 * Real.exp s := by linarith
  have h2 : Real.exp (-2 * s) = Real.exp (-s) * (Real.exp s)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [h2]
  have he : 0 < Real.exp s := Real.exp_pos s
  calc
    s ^ 3 * (Real.exp (-s) * (Real.exp s)⁻¹)
        = (s ^ 3 * (Real.exp s)⁻¹) * Real.exp (-s) := by ring
    _ ≤ (6 * Real.exp s * (Real.exp s)⁻¹) * Real.exp (-s) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr he.le)) (Real.exp_pos _).le
    _ = 6 * Real.exp (-s) := by field_simp [he.ne']

lemma den_lb_on_compact {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ < 1) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ y ∈ Icc x₁ x₂, ∀ s : ℝ, 0 < s → c0 * a ^ 2 ≤ den y s := by
  set c0 := min (1 - |Real.cos (Real.pi * x₁)|) (1 - |Real.cos (Real.pi * x₂)|) with hc0_def
  have hcos_pos : 0 < c0 := by
    refine lt_min ?_ ?_
    · linarith [abs_cos_pi_lt_one ⟨hx₁, hx₁₂.trans_lt hx₂⟩]
    · linarith [abs_cos_pi_lt_one ⟨hx₁.trans_le hx₁₂, hx₂⟩]
  refine ⟨c0, hcos_pos, fun y hy s hs => ?_⟩
  have h1 : Real.cos (Real.pi * x₂) ≤ Real.cos (Real.pi * y) := by
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨by nlinarith [Real.pi_pos, hx₁, hy.1], by nlinarith [Real.pi_pos, hx₂, hy.2]⟩
    · exact ⟨by nlinarith [Real.pi_pos, hx₁, hx₁₂], by nlinarith [Real.pi_pos, hx₂]⟩
    · nlinarith [Real.pi_pos, hy.2]
  have h2 : Real.cos (Real.pi * y) ≤ Real.cos (Real.pi * x₁) := by
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨by nlinarith [Real.pi_pos, hx₁], by nlinarith [Real.pi_pos, hx₁₂, hx₂]⟩
    · exact ⟨by nlinarith [Real.pi_pos, hx₁, hy.1], by nlinarith [Real.pi_pos, hx₂, hy.2]⟩
    · nlinarith [Real.pi_pos, hy.1]
  have hc0_le : c0 ≤ 1 - |Real.cos (Real.pi * y)| := by
    have hle1 : c0 ≤ 1 - |Real.cos (Real.pi * x₁)| := min_le_left _ _
    have hle2 : c0 ≤ 1 - |Real.cos (Real.pi * x₂)| := min_le_right _ _
    have habs : |Real.cos (Real.pi * y)| ≤ max |Real.cos (Real.pi * x₁)| |Real.cos (Real.pi * x₂)| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.cos (Real.pi * x₂)),
          le_max_right |Real.cos (Real.pi * x₁)| |Real.cos (Real.pi * x₂)|]
      · linarith [le_abs_self (Real.cos (Real.pi * x₁)),
          le_max_left |Real.cos (Real.pi * x₁)| |Real.cos (Real.pi * x₂)|]
    rcases max_choice |Real.cos (Real.pi * x₁)| |Real.cos (Real.pi * x₂)| with hm | hm <;> linarith
  have hden := den_ge_one_sub_abs_cos (x := y) (s := s) hs
  have hsq_pos : 0 ≤ (s ^ y) ^ 2 + a ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmul : c0 * ((s ^ y) ^ 2 + a ^ 2) ≤ (1 - |Real.cos (Real.pi * y)|) * ((s ^ y) ^ 2 + a ^ 2) :=
    mul_le_mul_of_nonneg_right hc0_le hsq_pos
  have hdrop : c0 * a ^ 2 ≤ c0 * ((s ^ y) ^ 2 + a ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hcos_pos.le
  linarith

lemma abs_integrand_mid_le (y s : ℝ) (hs : 0 < s) :
    |Real.pi * Real.cos (Real.pi * y) * ((s ^ y) ^ 2 + a ^ 2)
      - Real.sin (Real.pi * y) * Real.log s * ((s ^ y) ^ 2 - a ^ 2)
      + 2 * Real.pi * a * s ^ y| ≤
    Real.pi * ((s ^ y) ^ 2 + a ^ 2) + |Real.log s| * ((s ^ y) ^ 2 + a ^ 2) +
      2 * Real.pi * a * s ^ y := by
  have hsy_pos : 0 < s ^ y := Real.rpow_pos_of_pos hs y
  have hsq_pos : 0 < (s ^ y) ^ 2 + a ^ 2 := add_pos (sq_pos_of_pos hsy_pos) (sq_pos_of_pos a_pos)
  have h1 : |Real.pi * Real.cos (Real.pi * y) * ((s ^ y) ^ 2 + a ^ 2)| ≤
      Real.pi * ((s ^ y) ^ 2 + a ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hsq_pos]
    have hc : |Real.cos (Real.pi * y)| ≤ 1 := Real.abs_cos_le_one _
    have hm := mul_le_mul_of_nonneg_left hc Real.pi_pos.le
    rw [mul_one] at hm
    exact mul_le_mul_of_nonneg_right hm hsq_pos.le
  have h2 : |Real.sin (Real.pi * y) * Real.log s * ((s ^ y) ^ 2 - a ^ 2)| ≤
      |Real.log s| * ((s ^ y) ^ 2 + a ^ 2) := by
    rw [abs_mul, abs_mul]
    have hsub : |(s ^ y) ^ 2 - a ^ 2| ≤ (s ^ y) ^ 2 + a ^ 2 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg (s ^ y), sq_nonneg a]
    have hsl : |Real.sin (Real.pi * y)| * |Real.log s| ≤ |Real.log s| := by
      have := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (Real.pi * y)) (abs_nonneg (Real.log s))
      simpa using this
    exact (mul_le_mul_of_nonneg_right hsl (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsub (abs_nonneg _))
  have h3 : |2 * Real.pi * a * s ^ y| = 2 * Real.pi * a * s ^ y :=
    abs_of_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) a_pos) hsy_pos)
  have htri1 := abs_add_le
    (Real.pi * Real.cos (Real.pi * y) * ((s ^ y) ^ 2 + a ^ 2)
      - Real.sin (Real.pi * y) * Real.log s * ((s ^ y) ^ 2 - a ^ 2))
    (2 * Real.pi * a * s ^ y)
  have htri2 := abs_sub
    (Real.pi * Real.cos (Real.pi * y) * ((s ^ y) ^ 2 + a ^ 2))
    (Real.sin (Real.pi * y) * Real.log s * ((s ^ y) ^ 2 - a ^ 2))
  linarith

lemma norm_integrand_le_on_compact {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc x₁ x₂, ∀ s ∈ Ioi (0 : ℝ),
      ‖integrand y s‖ ≤ if s ≤ 1 then C * s ^ (x₁ / 2 - 1) else C * Real.exp (-s) := by
  obtain ⟨c0, hcos_pos, hden_lb⟩ := den_lb_on_compact hx₁ hx₁₂ hx₂
  set D := (c0 * a ^ 2) ^ 2 with hD_def
  have hD_pos : 0 < D := sq_pos_of_pos (mul_pos hcos_pos (sq_pos_of_pos a_pos))
  set A1 := Real.pi * (1 + a ^ 2) + (2 / x₁) * (1 + a ^ 2) + 2 * Real.pi * a with hA1_def
  set A2 := 6 * (Real.pi * (1 + a ^ 2) + (1 + a ^ 2) + 2 * Real.pi * a) with hA2_def
  have hA1_nn : 0 ≤ A1 := by
    rw [hA1_def]
    have h1a : 0 ≤ 1 + a ^ 2 := add_nonneg zero_le_one (sq_nonneg a)
    have h2x : 0 ≤ 2 / x₁ := div_nonneg (by norm_num) hx₁.le
    exact add_nonneg (add_nonneg (mul_nonneg Real.pi_pos.le h1a) (mul_nonneg h2x h1a))
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) a_pos.le)
  have hA2_nn : 0 ≤ A2 := by
    rw [hA2_def]
    have h1a : 0 ≤ 1 + a ^ 2 := add_nonneg zero_le_one (sq_nonneg a)
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (mul_nonneg Real.pi_pos.le h1a) h1a)
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) a_pos.le))
  set C := (A1 + A2) / D with hC_def
  refine ⟨C, div_nonneg (add_nonneg hA1_nn hA2_nn) hD_pos.le, fun y hy s hs => ?_⟩
  have hs0 : 0 < s := hs
  have hden_ge : c0 * a ^ 2 ≤ den y s := hden_lb y hy s hs0
  have hca_pos : 0 < c0 * a ^ 2 := mul_pos hcos_pos (sq_pos_of_pos a_pos)
  have hden_pos : 0 < den y s := lt_of_lt_of_le hca_pos hden_ge
  have hden_sq : D ≤ den y s ^ 2 := by
    rw [hD_def]; exact pow_le_pow_left₀ hca_pos.le hden_ge 2
  rw [Real.norm_eq_abs, integrand, abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
  set N := |s ^ (y - 1) * Real.exp (-2 * s) *
      (Real.pi * Real.cos (Real.pi * y) * ((s ^ y) ^ 2 + a ^ 2)
        - Real.sin (Real.pi * y) * Real.log s * ((s ^ y) ^ 2 - a ^ 2)
        + 2 * Real.pi * a * s ^ y)| with hN_def
  have hnum_div : N / den y s ^ 2 ≤ N / D :=
    div_le_div_of_nonneg_left (abs_nonneg _) hD_pos hden_sq
  refine hnum_div.trans ?_
  have hpre : N ≤
      s ^ (y - 1) * Real.exp (-2 * s) *
      (Real.pi * ((s ^ y) ^ 2 + a ^ 2) + |Real.log s| * ((s ^ y) ^ 2 + a ^ 2) +
        2 * Real.pi * a * s ^ y) := by
    rw [hN_def, abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_left (abs_integrand_mid_le y s hs0)
      (mul_nonneg (Real.rpow_pos_of_pos hs0 _).le (Real.exp_pos _).le)
  have hsy_pos : 0 < s ^ y := Real.rpow_pos_of_pos hs0 y
  split_ifs with hs1
  · have hsy1 : s ^ y ≤ 1 := Real.rpow_le_one hs0.le hs1 (hx₁.le.trans hy.1)
    have hsy_sq : (s ^ y) ^ 2 ≤ 1 := by nlinarith
    have hexp1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlog' : |Real.log s| ≤ (2 / x₁) * s ^ (-(x₁ / 2)) := by
      have h := log_le_rpow_inv hs0 hs1 (half_pos hx₁)
      have hdiv : 1 / (x₁ / 2) = 2 / x₁ := by field_simp
      rwa [hdiv] at h
    have h1_le_sneg : 1 ≤ s ^ (-(x₁ / 2)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs1 (by linarith)
    have hsy_m1 : s ^ (y - 1) ≤ s ^ (x₁ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith [hy.1])
    have hprod : s ^ (x₁ - 1) * s ^ (-(x₁ / 2)) = s ^ (x₁ / 2 - 1) := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    have h1a_pos : 0 < 1 + a ^ 2 := by positivity
    have hA : Real.pi * ((s ^ y) ^ 2 + a ^ 2) ≤ Real.pi * (1 + a ^ 2) * s ^ (-(x₁ / 2)) := by
      have h1 : Real.pi * ((s ^ y) ^ 2 + a ^ 2) ≤ Real.pi * (1 + a ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      have h2 : Real.pi * (1 + a ^ 2) ≤ Real.pi * (1 + a ^ 2) * s ^ (-(x₁ / 2)) :=
        le_mul_of_one_le_right (mul_nonneg Real.pi_pos.le h1a_pos.le) h1_le_sneg
      exact h1.trans h2
    have hB : |Real.log s| * ((s ^ y) ^ 2 + a ^ 2) ≤ (2 / x₁) * (1 + a ^ 2) * s ^ (-(x₁ / 2)) := by
      calc |Real.log s| * ((s ^ y) ^ 2 + a ^ 2)
          ≤ ((2 / x₁) * s ^ (-(x₁ / 2))) * (1 + a ^ 2) :=
            mul_le_mul hlog' (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
              (mul_nonneg (div_nonneg (by norm_num) hx₁.le) (Real.rpow_pos_of_pos hs0 _).le)
        _ = (2 / x₁) * (1 + a ^ 2) * s ^ (-(x₁ / 2)) := by ring
    have hC' : 2 * Real.pi * a * s ^ y ≤ 2 * Real.pi * a * s ^ (-(x₁ / 2)) :=
      mul_le_mul_of_nonneg_left (hsy1.trans h1_le_sneg)
        (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) a_pos.le)
    have hmid : Real.pi * ((s ^ y) ^ 2 + a ^ 2) + |Real.log s| * ((s ^ y) ^ 2 + a ^ 2) +
        2 * Real.pi * a * s ^ y ≤ A1 * s ^ (-(x₁ / 2)) := by
      rw [hA1_def]; linarith
    have h2 : s ^ (y - 1) * Real.exp (-2 * s) ≤ s ^ (x₁ - 1) := by
      calc s ^ (y - 1) * Real.exp (-2 * s) ≤ s ^ (y - 1) * 1 :=
            mul_le_mul_of_nonneg_left hexp1 (Real.rpow_pos_of_pos hs0 _).le
        _ = s ^ (y - 1) := mul_one _
        _ ≤ s ^ (x₁ - 1) := hsy_m1
    have h3 : |s ^ (y - 1) * Real.exp (-2 * s) *
        (Real.pi * Real.cos (Real.pi * y) * ((s ^ y) ^ 2 + a ^ 2)
          - Real.sin (Real.pi * y) * Real.log s * ((s ^ y) ^ 2 - a ^ 2)
          + 2 * Real.pi * a * s ^ y)| ≤ A1 * s ^ (x₁ / 2 - 1) := by
      calc _ ≤ s ^ (y - 1) * Real.exp (-2 * s) * (A1 * s ^ (-(x₁ / 2))) :=
            hpre.trans (mul_le_mul_of_nonneg_left hmid
              (mul_nonneg (Real.rpow_pos_of_pos hs0 _).le (Real.exp_pos _).le))
        _ ≤ s ^ (x₁ - 1) * (A1 * s ^ (-(x₁ / 2))) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg hA1_nn (Real.rpow_pos_of_pos hs0 _).le)
        _ = A1 * (s ^ (x₁ - 1) * s ^ (-(x₁ / 2))) := by ring
        _ = A1 * s ^ (x₁ / 2 - 1) := by rw [hprod]
    rw [hC_def, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (h3.trans ?_) hD_pos.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA2_nn) (Real.rpow_pos_of_pos hs0 _).le
  · push Not at hs1
    have hsy_le : s ^ y ≤ s := by
      simpa using Real.rpow_le_rpow_of_exponent_le hs1.le (hy.2.trans hx₂.le)
    have hsy_m1 : s ^ (y - 1) ≤ 1 := by
      have : s ^ (y - 1) ≤ s ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith [hy.2, hx₂])
      simpa using this
    have hlog_le : |Real.log s| ≤ s := by
      rw [abs_of_pos (Real.log_pos hs1)]
      exact (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    have hs3 : s ^ 2 ≤ s ^ 3 := by nlinarith
    have hsq : (s ^ y) ^ 2 + a ^ 2 ≤ (1 + a ^ 2) * s ^ 2 := by
      have : (s ^ y) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hsy_pos.le hsy_le 2
      have : a ^ 2 ≤ a ^ 2 * s ^ 2 := le_mul_of_one_le_right (sq_nonneg a) hs2
      linarith
    have hA : Real.pi * ((s ^ y) ^ 2 + a ^ 2) ≤ Real.pi * (1 + a ^ 2) * s ^ 3 := by
      have h1 : Real.pi * ((s ^ y) ^ 2 + a ^ 2) ≤ Real.pi * ((1 + a ^ 2) * s ^ 2) :=
        mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
      have h2 : Real.pi * (1 + a ^ 2) * s ^ 2 ≤ Real.pi * (1 + a ^ 2) * s ^ 3 :=
        mul_le_mul_of_nonneg_left hs3 (mul_nonneg Real.pi_pos.le (add_nonneg zero_le_one (sq_nonneg a)))
      linarith
    have hB : |Real.log s| * ((s ^ y) ^ 2 + a ^ 2) ≤ (1 + a ^ 2) * s ^ 3 := by
      calc |Real.log s| * ((s ^ y) ^ 2 + a ^ 2)
          ≤ s * ((1 + a ^ 2) * s ^ 2) :=
            mul_le_mul hlog_le hsq (add_nonneg (sq_nonneg _) (sq_nonneg _)) hs0.le
        _ = (1 + a ^ 2) * s ^ 3 := by ring
    have hC' : 2 * Real.pi * a * s ^ y ≤ 2 * Real.pi * a * s ^ 3 := by
      have h1 : s ≤ s ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_left (hsy_le.trans h1)
        (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) a_pos.le)
    set B := Real.pi * (1 + a ^ 2) + (1 + a ^ 2) + 2 * Real.pi * a with hB_def
    have hB_nn : 0 ≤ B := by
      rw [hB_def]
      have h1a : 0 ≤ 1 + a ^ 2 := add_nonneg zero_le_one (sq_nonneg a)
      exact add_nonneg (add_nonneg (mul_nonneg Real.pi_pos.le h1a) h1a)
        (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) a_pos.le)
    have hmid : Real.pi * ((s ^ y) ^ 2 + a ^ 2) + |Real.log s| * ((s ^ y) ^ 2 + a ^ 2) +
        2 * Real.pi * a * s ^ y ≤ B * s ^ 3 := by
      rw [hB_def]; linarith
    have hexp3 := exp_neg_mul_le_exp_neg hs1
    have h3 : |s ^ (y - 1) * Real.exp (-2 * s) *
        (Real.pi * Real.cos (Real.pi * y) * ((s ^ y) ^ 2 + a ^ 2)
          - Real.sin (Real.pi * y) * Real.log s * ((s ^ y) ^ 2 - a ^ 2)
          + 2 * Real.pi * a * s ^ y)| ≤ A2 * Real.exp (-s) := by
      calc _ ≤ s ^ (y - 1) * Real.exp (-2 * s) * (B * s ^ 3) :=
            hpre.trans (mul_le_mul_of_nonneg_left hmid
              (mul_nonneg (Real.rpow_pos_of_pos hs0 _).le (Real.exp_pos _).le))
        _ ≤ 1 * Real.exp (-2 * s) * (B * s ^ 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsy_m1 (Real.exp_pos _).le)
              (mul_nonneg hB_nn (pow_nonneg hs0.le 3))
        _ = B * (s ^ 3 * Real.exp (-2 * s)) := by ring
        _ ≤ B * (6 * Real.exp (-s)) := mul_le_mul_of_nonneg_left hexp3 hB_nn
        _ = A2 * Real.exp (-s) := by rw [hA2_def, hB_def]; ring
    rw [hC_def, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (h3.trans ?_) hD_pos.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA1_nn) (Real.exp_pos _).le

lemma continuousOn_den (x : ℝ) : ContinuousOn (fun s => den x s) (Ioi (0 : ℝ)) := by
  unfold den
  fun_prop (disch := intro s hs; exact ne_of_gt hs)

lemma continuousOn_H (x t : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun s => H x t s) (Ioi (0 : ℝ)) := by
  unfold H
  refine ContinuousOn.mul (by fun_prop) ?_
  refine ContinuousOn.div ?_ (continuousOn_den x) (fun s _ => (den_pos hx).ne')
  refine ContinuousOn.mul ?_ continuousOn_const
  exact ContinuousOn.rpow_const continuousOn_id (fun s hs => Or.inl (ne_of_gt hs))

lemma continuousOn_integrand (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun s => integrand x s) (Ioi (0 : ℝ)) := by
  unfold integrand
  refine ContinuousOn.div ?_ ((continuousOn_den x).pow 2) (fun s _ => pow_ne_zero 2 (den_pos hx).ne')
  refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) ?_
  · exact ContinuousOn.rpow_const continuousOn_id (fun s hs => Or.inl (ne_of_gt hs))
  · have hsy : ContinuousOn (fun s : ℝ => s ^ x) (Ioi (0 : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id (fun s hs => Or.inl (ne_of_gt hs))
    have hlog : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
      Real.continuousOn_log.mono (fun s hs => ne_of_gt hs)
    exact (((continuousOn_const.mul (hsy.pow 2 |>.add continuousOn_const)).sub
      ((continuousOn_const.mul hlog).mul (hsy.pow 2 |>.sub continuousOn_const))).add
      (continuousOn_const.mul hsy))

lemma integrableOn_integrand {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (integrand x) (Ioi (0 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := norm_integrand_le_on_compact hx.1 le_rfl hx.2
  have hdom : IntegrableOn (fun s : ℝ => if s ≤ 1 then C * s ^ (x / 2 - 1) else C * Real.exp (-s))
      (Ioi (0 : ℝ)) := integrableOn_dom_Ioi (by linarith [hx.1]) C
  refine hdom.mono' ((continuousOn_integrand x hx).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact hC x ⟨le_rfl, le_rfl⟩ s hs

lemma H_nonneg {x t s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) : 0 ≤ H x t s := by
  unfold H
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  exact mul_nonneg (Real.exp_pos _).le
    (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs _).le hsin.le) (den_pos hx).le)

lemma integrableOn_H {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    IntegrableOn (fun s => H x t s) (Ioi (0 : ℝ)) := by
  have hc0 : 0 < 1 - |Real.cos (Real.pi * x)| := by linarith [abs_cos_pi_lt_one hx]
  set c := 1 - |Real.cos (Real.pi * x)|
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hsin1 : Real.sin (Real.pi * x) ≤ 1 := Real.sin_le_one _
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hs; by_cases h : s ≤ 1 <;> [left; right] <;> [exact ⟨hs, h⟩; linarith]
    · rintro (⟨hs, _⟩ | hs) <;> linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hdom := (integrableOn_rpow_Ioc (p := x - 1) (by linarith [hx.1])).const_mul (1 / (c * a ^ 2))
    refine hdom.mono' (((continuousOn_H x t hx).mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hca : 0 < c * a ^ 2 := mul_pos hc0 (sq_pos_of_pos a_pos)
    have hden : c * a ^ 2 ≤ den x s := by
      have h1 := den_ge_one_sub_abs_cos (x := x) (s := s) hs.1
      nlinarith [sq_nonneg (s ^ x)]
    rw [Real.norm_eq_abs, abs_of_nonneg (H_nonneg hx hs.1)]
    unfold H
    have hexp : Real.exp (-t * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have hsxm : 0 ≤ s ^ (x - 1) := (Real.rpow_pos_of_pos hs.1 _).le
    have hfrac : s ^ (x - 1) * Real.sin (Real.pi * x) / den x s ≤ s ^ (x - 1) / (c * a ^ 2) := by
      have h1 : s ^ (x - 1) * Real.sin (Real.pi * x) ≤ s ^ (x - 1) := by
        simpa using mul_le_mul_of_nonneg_left hsin1 hsxm
      exact (div_le_div_of_nonneg_right h1 (den_pos hx).le).trans
        (div_le_div_of_nonneg_left hsxm hca hden)
    calc Real.exp (-t * s) * (s ^ (x - 1) * Real.sin (Real.pi * x) / den x s)
        ≤ 1 * (s ^ (x - 1) / (c * a ^ 2)) :=
          mul_le_mul hexp hfrac (div_nonneg (mul_nonneg hsxm hsin_pos.le) (den_pos hx).le) zero_le_one
      _ = 1 / (c * a ^ 2) * s ^ (x - 1) := by ring
  · have hdom := (integrableOn_Ioi_rpow_of_lt (a := -x - 1) (by linarith [hx.1])
        (by norm_num : (0 : ℝ) < 1)).const_mul (1 / c)
    refine hdom.mono' (((continuousOn_H x t hx).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hcs : 0 < c * (s ^ x) ^ 2 := mul_pos hc0 (sq_pos_of_pos (Real.rpow_pos_of_pos hs0 x))
    have hden : c * (s ^ x) ^ 2 ≤ den x s := by
      have h1 := den_ge_one_sub_abs_cos (x := x) (s := s) hs0
      nlinarith [sq_nonneg a]
    rw [Real.norm_eq_abs, abs_of_nonneg (H_nonneg hx hs0)]
    unfold H
    have hexp : Real.exp (-t * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs0])
    have hsxm : 0 ≤ s ^ (x - 1) := (Real.rpow_pos_of_pos hs0 _).le
    have hfrac : s ^ (x - 1) * Real.sin (Real.pi * x) / den x s ≤ s ^ (x - 1) / (c * (s ^ x) ^ 2) := by
      have h1 : s ^ (x - 1) * Real.sin (Real.pi * x) ≤ s ^ (x - 1) := by
        simpa using mul_le_mul_of_nonneg_left hsin1 hsxm
      exact (div_le_div_of_nonneg_right h1 (den_pos hx).le).trans
        (div_le_div_of_nonneg_left hsxm hcs hden)
    have hdiv_rpow : s ^ (x - 1) / (s ^ x) ^ 2 = s ^ (-x - 1) := by
      rw [sq, ← Real.rpow_add hs0, ← Real.rpow_sub hs0]; congr 1; ring
    calc Real.exp (-t * s) * (s ^ (x - 1) * Real.sin (Real.pi * x) / den x s)
        ≤ 1 * (s ^ (x - 1) / (c * (s ^ x) ^ 2)) :=
          mul_le_mul hexp hfrac (div_nonneg (mul_nonneg hsxm hsin_pos.le) (den_pos hx).le) zero_le_one
      _ = 1 / c * (s ^ (x - 1) / (s ^ x) ^ 2) := by ring
      _ = 1 / c * s ^ (-x - 1) := by rw [hdiv_rpow]

lemma hasDerivAt_G_two {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => G y 2) (f x) x := by
  set ε := min (x / 2) ((1 - x) / 2) with hε_def
  have hε : 0 < ε := lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2))
  have hx₁ : 0 < x - ε := by linarith [min_le_left (x / 2) ((1 - x) / 2)]
  have hx₂ : x + ε < 1 := by linarith [min_le_right (x / 2) ((1 - x) / 2)]
  obtain ⟨C, _, hC⟩ := norm_integrand_le_on_compact hx₁ (by linarith) hx₂
  have hmem : Ioo (x - ε) (x + ε) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hsub : Ioo (x - ε) (x + ε) ⊆ Ioo (0 : ℝ) 1 :=
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub_cc : Ioo (x - ε) (x + ε) ⊆ Icc (x - ε) (x + ε) := Ioo_subset_Icc_self
  have hdom : IntegrableOn
      (fun s : ℝ => if s ≤ 1 then C * s ^ ((x - ε) / 2 - 1) else C * Real.exp (-s))
      (Ioi (0 : ℝ)) := integrableOn_dom_Ioi (by linarith) C
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y s => H y 2 s) (F' := integrand)
    (bound := fun s => if s ≤ 1 then C * s ^ ((x - ε) / 2 - 1) else C * Real.exp (-s))
    hmem
    (by
      filter_upwards [hmem] with y hy
      exact (continuousOn_H y 2 (hsub hy)).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_H hx (by norm_num))
    ((continuousOn_integrand x hx).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs y hy
      exact hC y (hsub_cc hy) s hs)
    hdom
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs y hy
      exact hasDerivAt_H_two (hsub hy) hs)
  exact hres.2

/-! ### Section 2: Stieltjes transform integral via Cauchy-Goursat rectangle -/

private lemma one_sub_cexp_ne_zero {z : ℂ} (hz0 : z ≠ 0) (him : |z.im| ≤ Real.pi) :
    (1 : ℂ) - Complex.exp z ≠ 0 := by
  intro h
  have heq : Complex.exp z = 1 := sub_eq_zero.mp h |>.symm
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have hre : z.re = 0 := by rw [hn]; simp
  have him_eq : z.im = (n : ℝ) * (2 * Real.pi) := by
    rw [hn]; simp [mul_comm, mul_left_comm]
  have hn0 : n = 0 := by
    rw [him_eq, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at him
    have hlt : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hlt1 : ((|n| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hlt
    have hlt' : |n| < 1 := by exact_mod_cast hlt1
    rcases abs_lt.mp hlt' with ⟨h1, h2⟩
    omega
  apply hz0
  rw [hn, hn0]; simp

private lemma cexp_mul_add_pos_ne_zero {x α : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hα : 0 < α)
    {z : ℂ} (him : |z.im| ≤ Real.pi) :
    Complex.exp ((x : ℂ) * z) + (α : ℂ) ≠ 0 := by
  intro h
  have heq : Complex.exp ((x : ℂ) * z) = -(α : ℂ) := eq_neg_of_add_eq_zero_left h
  have hre : (Complex.exp ((x : ℂ) * z)).re = -α := by
    simpa using congr_arg Complex.re heq
  have him0 : (Complex.exp ((x : ℂ) * z)).im = 0 := by
    simpa using congr_arg Complex.im heq
  rw [Complex.exp_re] at hre
  rw [Complex.exp_im] at him0
  have hmul_im : ((x : ℂ) * z).im = x * z.im := by simp
  rw [hmul_im] at hre him0
  have hsin0 : Real.sin (x * z.im) = 0 :=
    (mul_eq_zero.mp him0).resolve_left (Real.exp_pos _).ne'
  have hbound : |x * z.im| < Real.pi := by
    rw [abs_mul, abs_of_pos hx.1]
    exact (mul_le_mul_of_nonneg_left him hx.1.le).trans_lt (by nlinarith [hx.2, Real.pi_pos])
  have harg : x * z.im = 0 := by
    rcases abs_lt.mp hbound with ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : Real.sin (-(x * z.im)) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg, hsin0, neg_zero] at this
      exact lt_irrefl 0 this
    · have : Real.sin (x * z.im) > 0 := Real.sin_pos_of_pos_of_lt_pi hpos hhi
      linarith
  rw [harg, Real.cos_zero, mul_one] at hre
  linarith [Real.exp_pos ((x : ℂ) * z).re]

private noncomputable def K_aux (x α : ℝ) (z : ℂ) : ℂ :=
  ((1 : ℂ) - Complex.exp z)⁻¹ * (Complex.exp ((x : ℂ) * z) + (α : ℂ))⁻¹

private noncomputable def g_aux (x α : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then
    (1 : ℂ) / (2 * (1 + (α : ℂ))) + (x : ℂ) / ((1 + (α : ℂ)) ^ 2)
  else
    K_aux x α z + ((1 + (α : ℂ)) * z)⁻¹

private lemma tendsto_cexp_sub_one_div :
    Tendsto (fun z : ℂ => (Complex.exp z - 1) / z) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
  simpa [Complex.exp_zero, div_eq_inv_mul] using h

private lemma tendsto_cexp_sub_one_sub_div_sq :
    Tendsto (fun z : ℂ => (Complex.exp z - 1 - z) / z ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hbound : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖(Complex.exp z - 1 - z) / z ^ 2 - 1 / 2‖ ≤ ‖z‖ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with z hz hz0
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hser := Complex.exp_bound hz.le (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hser
    have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfact3] at hser
    have hz0' : z ≠ 0 := hz0
    have hrew : Complex.exp z - (1 + z + z ^ 2 / 2) =
        z ^ 2 * ((Complex.exp z - 1 - z) / z ^ 2 - 1 / 2) := by
      field_simp [hz0']
      ring
    rw [hrew, norm_mul, norm_pow] at hser
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0'
    have hz2_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
    have hconst : ((Nat.succ 3 : ℕ) : ℝ) / ((6 : ℝ) * (3 : ℝ)) ≤ 1 := by norm_num
    have hser' : ‖z‖ ^ 2 * ‖(Complex.exp z - 1 - z) / z ^ 2 - 1 / 2‖ ≤
        ‖z‖ ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) / (6 * 3)) := by
      simpa [div_eq_mul_inv] using hser
    have hle : ‖z‖ ^ 2 * ‖(Complex.exp z - 1 - z) / z ^ 2 - 1 / 2‖ ≤ ‖z‖ ^ 2 * ‖z‖ := by
      calc ‖z‖ ^ 2 * ‖(Complex.exp z - 1 - z) / z ^ 2 - 1 / 2‖
          ≤ ‖z‖ ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) / (6 * 3)) := hser'
        _ ≤ ‖z‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hconst (pow_nonneg hz_pos.le 3)
        _ = ‖z‖ ^ 2 * ‖z‖ := by ring
    exact le_of_mul_le_mul_left hle hz2_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbound, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hε)] with z hz1 hz2
  rw [Metric.mem_ball, dist_zero_right] at hz2
  rw [Complex.dist_eq]
  exact lt_of_le_of_lt hz1 hz2

private lemma continuousAt_g_aux_zero {x α : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hα : 0 < α) :
    ContinuousAt (g_aux x α) 0 := by
  rw [continuousAt_iff_punctured_nhds]
  have h1a_ne : (1 : ℂ) + (α : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hlim_exp : Tendsto (fun z : ℂ => (Complex.exp z - 1) / z) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_cexp_sub_one_div
  have hlim_1sub : Tendsto (fun z : ℂ => (1 - Complex.exp z) / z) (𝓝[≠] 0) (𝓝 (-1)) := by
    have := hlim_exp.neg
    have heq : (fun z : ℂ => -((Complex.exp z - 1) / z)) = (fun z : ℂ => (1 - Complex.exp z) / z) := by
      ext z; ring
    rwa [heq] at this
  have hlim_xexp : Tendsto (fun z : ℂ => (Complex.exp ((x : ℂ) * z) - 1) / z) (𝓝[≠] 0) (𝓝 (x : ℂ)) := by
    have hd : HasDerivAt (fun z : ℂ => Complex.exp ((x : ℂ) * z)) (x : ℂ) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => (x : ℂ) * z) (x : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (x : ℂ)
      simpa [mul_zero, Complex.exp_zero] using h1.cexp
    simpa [mul_zero, Complex.exp_zero, div_eq_inv_mul] using hd.tendsto_slope_zero
  have hlim_sq : Tendsto (fun z : ℂ => (z + 1 - Complex.exp z) / z ^ 2) (𝓝[≠] 0) (𝓝 (-(1 / 2))) := by
    have := tendsto_cexp_sub_one_sub_div_sq.neg
    have heq : (fun z : ℂ => -((Complex.exp z - 1 - z) / z ^ 2)) =
        (fun z : ℂ => (z + 1 - Complex.exp z) / z ^ 2) := by
      ext z; ring
    rwa [heq] at this
  have hlim_ea : Tendsto (fun z : ℂ => Complex.exp ((x : ℂ) * z) + (α : ℂ)) (𝓝[≠] 0)
      (𝓝 (1 + (α : ℂ))) := by
    have hc : ContinuousAt (fun z : ℂ => Complex.exp ((x : ℂ) * z) + (α : ℂ)) 0 :=
      (by fun_prop : Continuous (fun z : ℂ => Complex.exp ((x : ℂ) * z) + (α : ℂ))).continuousAt
    simpa [mul_zero, Complex.exp_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnum_lim : Tendsto
      (fun z : ℂ => (1 + (α : ℂ)) * ((z + 1 - Complex.exp z) / z ^ 2) +
        ((1 - Complex.exp z) / z) * ((Complex.exp ((x : ℂ) * z) - 1) / z))
      (𝓝[≠] 0) (𝓝 ((1 + (α : ℂ)) * (-(1 / 2)) + (-1) * (x : ℂ))) :=
    (hlim_sq.const_mul (1 + (α : ℂ))).add (hlim_1sub.mul hlim_xexp)
  have hden_lim : Tendsto
      (fun z : ℂ => (1 + (α : ℂ)) * ((1 - Complex.exp z) / z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ)))
      (𝓝[≠] 0) (𝓝 ((1 + (α : ℂ)) * (-1) * (1 + (α : ℂ)))) :=
    ((hlim_1sub.const_mul (1 + (α : ℂ))).mul hlim_ea)
  have hden_ne : (1 + (α : ℂ)) * (-1) * (1 + (α : ℂ)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero h1a_ne (by norm_num)) h1a_ne
  have hq := hnum_lim.div hden_lim hden_ne
  have hval : ((1 + (α : ℂ)) * (-(1 / 2)) + (-1) * (x : ℂ)) /
      ((1 + (α : ℂ)) * (-1) * (1 + (α : ℂ))) = g_aux x α 0 := by
    simp only [g_aux, ↓reduceIte]
    field_simp [h1a_ne]
    ring
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos),
    self_mem_nhdsWithin] with z hz hz0
  have hz0' : z ≠ 0 := hz0
  rw [Metric.mem_ball, dist_zero_right] at hz
  have him : |z.im| ≤ Real.pi := (Complex.abs_im_le_norm z).trans hz.le
  have h1e : (1 : ℂ) - Complex.exp z ≠ 0 := one_sub_cexp_ne_zero hz0' him
  have hea : Complex.exp ((x : ℂ) * z) + (α : ℂ) ≠ 0 := cexp_mul_add_pos_ne_zero hx hα him
  dsimp only [Pi.div_apply]
  rw [g_aux, if_neg hz0']
  unfold K_aux
  have hden1 : (1 + (α : ℂ)) * ((1 - Complex.exp z) / z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1a_ne (div_ne_zero h1e hz0')) hea
  have hden2 : (1 - Complex.exp z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ)) ≠ 0 := mul_ne_zero h1e hea
  have hden3 : (1 + (α : ℂ)) * z ≠ 0 := mul_ne_zero h1a_ne hz0'
  rw [div_eq_iff hden1]
  have hmul : (((1 - Complex.exp z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ)))⁻¹ + ((1 + (α : ℂ)) * z)⁻¹) *
      ((1 + (α : ℂ)) * ((1 - Complex.exp z) / z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ))) =
      ((1 + (α : ℂ)) / z) + ((1 - Complex.exp z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ))) / z ^ 2 := by
    have hA : ((1 - Complex.exp z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ)))⁻¹ *
        ((1 + (α : ℂ)) * ((1 - Complex.exp z) / z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ))) =
        (1 + (α : ℂ)) / z := by
      have : (1 + (α : ℂ)) * ((1 - Complex.exp z) / z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ)) =
          ((1 - Complex.exp z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ))) * ((1 + (α : ℂ)) / z) := by ring
      rw [this, inv_mul_cancel_left₀ hden2]
    have hB : ((1 + (α : ℂ)) * z)⁻¹ *
        ((1 + (α : ℂ)) * ((1 - Complex.exp z) / z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ))) =
        ((1 - Complex.exp z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ))) / z ^ 2 := by
      have : (1 + (α : ℂ)) * ((1 - Complex.exp z) / z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ)) =
          ((1 + (α : ℂ)) * z) * (((1 - Complex.exp z) * (Complex.exp ((x : ℂ) * z) + (α : ℂ))) / z ^ 2) := by
        field_simp [hz0']
      rw [this, inv_mul_cancel_left₀ hden3]
    rw [add_mul, hA, hB]
  rw [← mul_inv, hmul]
  field_simp [hz0']
  ring

private lemma K_aux_diff_on_horiz {x α : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hα : 0 < α) (t : ℝ) :
    K_aux x α ((t : ℂ) + (-Real.pi : ℝ) * Complex.I) -
      K_aux x α ((t : ℂ) + (Real.pi : ℝ) * Complex.I) =
    (2 * Complex.I) *
      (((Real.exp (x * t) * Real.sin (Real.pi * x)) /
        ((1 + Real.exp t) * ((Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2)) : ℝ) : ℂ) := by
  have hexp_neg : Complex.exp ((t : ℂ) + (-Real.pi : ℝ) * Complex.I) = -(Real.exp t : ℂ) := by
    rw [Complex.exp_add, Complex.ofReal_exp]
    have h1 : Complex.exp ((-Real.pi : ℝ) * Complex.I) = -1 := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [h1]; ring
  have hexp_pos : Complex.exp ((t : ℂ) + (Real.pi : ℝ) * Complex.I) = -(Real.exp t : ℂ) := by
    rw [Complex.exp_add, Complex.ofReal_exp, Complex.exp_pi_mul_I]; ring
  have h1t_ne : ((1 + Real.exp t : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos zero_lt_one (Real.exp_pos t)).ne'
  have hexp_xm : Complex.exp ((x : ℂ) * ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)) =
      (Real.exp (x * t) : ℂ) * ((Real.cos (Real.pi * x) : ℂ) - (Real.sin (Real.pi * x) : ℂ) * Complex.I) := by
    have hmul : (x : ℂ) * ((t : ℂ) + (-Real.pi : ℝ) * Complex.I) =
        ((x * t : ℝ) : ℂ) + ((-(Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_xp : Complex.exp ((x : ℂ) * ((t : ℂ) + (Real.pi : ℝ) * Complex.I)) =
      (Real.exp (x * t) : ℂ) * ((Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * Complex.I) := by
    have hmul : (x : ℂ) * ((t : ℂ) + (Real.pi : ℝ) * Complex.I) =
        ((x * t : ℝ) : ℂ) + ((Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold K_aux
  rw [hexp_neg, hexp_pos, hexp_xm, hexp_xp]
  set E : ℂ := (Real.exp (x * t) : ℂ)
  set C : ℂ := (Real.cos (Real.pi * x) : ℂ)
  set S : ℂ := (Real.sin (Real.pi * x) : ℂ)
  set A : ℂ := (α : ℂ)
  have hsc : C ^ 2 + S ^ 2 = 1 := by
    have h := Real.cos_sq_add_sin_sq (Real.pi * x)
    simp only [C, S]; exact_mod_cast h
  have hprod : (E * (C - S * Complex.I) + A) * (E * (C + S * Complex.I) + A) =
      E ^ 2 + 2 * A * E * C + A ^ 2 := by
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (E * (C - S * Complex.I) + A) * (E * (C + S * Complex.I) + A)
        = E ^ 2 * (C ^ 2 - S ^ 2 * Complex.I ^ 2) + 2 * A * E * C + A ^ 2 := by ring
      _ = E ^ 2 * (C ^ 2 + S ^ 2) + 2 * A * E * C + A ^ 2 := by rw [hi]; ring
      _ = E ^ 2 + 2 * A * E * C + A ^ 2 := by rw [hsc, mul_one]
  have hquad_pos : 0 < (Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2 := by
    have hscR := Real.cos_sq_add_sin_sq (Real.pi * x)
    have hsin : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
    nlinarith [sq_nonneg (Real.exp (x * t) + α * Real.cos (Real.pi * x)), sq_pos_of_pos (mul_pos hα hsin)]
  have h0 : E ^ 2 + 2 * A * E * C + A ^ 2 ≠ 0 := by
    have hne : ((Real.exp (x * t) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hquad_pos.ne'
    simpa [E, C, A] using hne
  have hL : E * (C - S * Complex.I) + A ≠ 0 := by
    intro h; apply h0; rw [← hprod, h, zero_mul]
  have hR : E * (C + S * Complex.I) + A ≠ 0 := by
    intro h; apply h0; rw [← hprod, h, mul_zero]
  have h1e : (1 : ℂ) - -(Real.exp t : ℂ) ≠ 0 := by
    have : (1 : ℂ) - -(Real.exp t : ℂ) = ((1 + Real.exp t : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact h1t_ne
  have h1e_eq : (1 : ℂ) - -(Real.exp t : ℂ) = (1 : ℂ) + (Real.exp t : ℂ) := by ring
  rw [h1e_eq]
  have h1t_ne' : (1 : ℂ) + (Real.exp t : ℂ) ≠ 0 := by simpa using h1t_ne
  have hLHS : ((1 : ℂ) + (Real.exp t : ℂ))⁻¹ * (E * (C - S * Complex.I) + A)⁻¹ -
      ((1 : ℂ) + (Real.exp t : ℂ))⁻¹ * (E * (C + S * Complex.I) + A)⁻¹ =
      (2 * Complex.I * (E * S)) / (((1 : ℂ) + (Real.exp t : ℂ)) * (E ^ 2 + 2 * A * E * C + A ^ 2)) := by
    rw [← hprod]
    field_simp [h1t_ne', hL, hR]
    ring
  rw [hLHS]
  dsimp [E, C, S, A]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

private lemma stieltjes_exp_integral {x α : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hα : 0 < α) :
    ∫ t : ℝ, (Real.exp (x * t) * Real.sin (Real.pi * x)) /
      ((1 + Real.exp t) * ((Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2)) =
    Real.pi / (α * (1 + α)) := by
  set φ : ℝ → ℝ := fun t =>
    (Real.exp (x * t) * Real.sin (Real.pi * x)) /
      ((1 + Real.exp t) * ((Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2))
  have h1a_ne : (1 : ℂ) + (α : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hα_ne : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  -- Integrability of φ on ℝ
  have hφ_int : Integrable φ := by
    have hc : 0 < 1 - |Real.cos (Real.pi * x)| := by linarith [abs_cos_pi_lt_one hx]
    set c := 1 - |Real.cos (Real.pi * x)|
    have hq_lb : ∀ t : ℝ, c * ((Real.exp (x * t)) ^ 2 + α ^ 2) ≤
        (Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2 := by
      intro t
      have h1 : 0 ≤ Real.exp (x * t) := (Real.exp_pos _).le
      have h3 : 2 * α * Real.exp (x * t) ≤ (Real.exp (x * t)) ^ 2 + α ^ 2 := by
        nlinarith [sq_nonneg (Real.exp (x * t) - α)]
      have h4 : -|Real.cos (Real.pi * x)| * (2 * α * Real.exp (x * t)) ≤
          Real.cos (Real.pi * x) * (2 * α * Real.exp (x * t)) :=
        mul_le_mul_of_nonneg_right (neg_abs_le _) (by positivity)
      have h5 : |Real.cos (Real.pi * x)| * (2 * α * Real.exp (x * t)) ≤
          |Real.cos (Real.pi * x)| * ((Real.exp (x * t)) ^ 2 + α ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      nlinarith
    have hq_pos : ∀ t : ℝ, 0 < (Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2 := by
      intro t
      have := hq_lb t
      have : 0 < c * ((Real.exp (x * t)) ^ 2 + α ^ 2) := mul_pos hc (by positivity)
      linarith
    have hcont : Continuous φ := by
      unfold φ
      refine Continuous.div (by fun_prop) (by fun_prop) (fun t => ?_)
      exact mul_ne_zero (add_pos zero_lt_one (Real.exp_pos t)).ne' (hq_pos t).ne'
    have hdom_neg : IntegrableOn (fun t : ℝ => (1 / (c * α ^ 2)) * Real.exp (x * t)) (Iic 0) :=
      (integrableOn_exp_mul_Iic hx.1 (0 : ℝ)).const_mul (1 / (c * α ^ 2))
    have hdom_pos : IntegrableOn (fun t : ℝ => (1 / c) * Real.exp (-x * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -x) (by linarith [hx.1]) (0 : ℝ)).const_mul (1 / c)
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine hdom_neg.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t _
      have hsin_pos : 0 < Real.sin (Real.pi * x) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
      have hφ_nn : 0 ≤ φ t := by
        unfold φ
        exact div_nonneg (mul_nonneg (Real.exp_pos _).le hsin_pos.le)
          (mul_nonneg (add_pos zero_lt_one (Real.exp_pos t)).le (hq_pos t).le)
      rw [Real.norm_eq_abs, abs_of_nonneg hφ_nn]
      unfold φ
      have hden_ge : c * α ^ 2 ≤ (1 + Real.exp t) *
          ((Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2) := by
        have h1 : c * α ^ 2 ≤ (Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2 := by
          have := hq_lb t; nlinarith [sq_nonneg (Real.exp (x * t))]
        have h2 : 1 ≤ 1 + Real.exp t := by linarith [Real.exp_pos t]
        calc c * α ^ 2 = 1 * (c * α ^ 2) := (one_mul _).symm
          _ ≤ (1 + Real.exp t) * _ := mul_le_mul h2 h1 (mul_nonneg hc.le (sq_nonneg α)) (by linarith)
      have hnum_le : Real.exp (x * t) * Real.sin (Real.pi * x) ≤ Real.exp (x * t) := by
        simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one (Real.pi * x)) (Real.exp_pos _).le
      calc Real.exp (x * t) * Real.sin (Real.pi * x) / _
          ≤ Real.exp (x * t) / (c * α ^ 2) :=
            (div_le_div_of_nonneg_right hnum_le (mul_nonneg (add_pos zero_lt_one (Real.exp_pos t)).le (hq_pos t).le)).trans
              (div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hc (sq_pos_of_pos hα)) hden_ge)
        _ = 1 / (c * α ^ 2) * Real.exp (x * t) := by ring
    · refine hdom_pos.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hsin_pos : 0 < Real.sin (Real.pi * x) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
      have hφ_nn : 0 ≤ φ t := by
        unfold φ
        exact div_nonneg (mul_nonneg (Real.exp_pos _).le hsin_pos.le)
          (mul_nonneg (add_pos zero_lt_one (Real.exp_pos t)).le (hq_pos t).le)
      rw [Real.norm_eq_abs, abs_of_nonneg hφ_nn]
      unfold φ
      have hden_ge : c * (Real.exp (x * t)) ^ 2 ≤ (1 + Real.exp t) *
          ((Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2) := by
        have h1 : c * (Real.exp (x * t)) ^ 2 ≤ (Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2 := by
          have := hq_lb t; nlinarith [sq_nonneg α]
        have h2 : 1 ≤ 1 + Real.exp t := by linarith [Real.exp_pos t]
        calc c * (Real.exp (x * t)) ^ 2 = 1 * (c * (Real.exp (x * t)) ^ 2) := (one_mul _).symm
          _ ≤ (1 + Real.exp t) * _ := mul_le_mul h2 h1 (mul_nonneg hc.le (sq_nonneg _)) (by linarith)
      have hnum_le : Real.exp (x * t) * Real.sin (Real.pi * x) ≤ Real.exp (x * t) := by
        simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one (Real.pi * x)) (Real.exp_pos _).le
      have hexp_eq : Real.exp (x * t) / (c * (Real.exp (x * t)) ^ 2) = 1 / c * Real.exp (-x * t) := by
        have he : Real.exp (x * t) ≠ 0 := (Real.exp_pos _).ne'
        rw [show -x * t = -(x * t) by ring, Real.exp_neg]
        field_simp [hc.ne', he]
      calc Real.exp (x * t) * Real.sin (Real.pi * x) / _
          ≤ Real.exp (x * t) / (c * (Real.exp (x * t)) ^ 2) :=
            (div_le_div_of_nonneg_right hnum_le (mul_nonneg (add_pos zero_lt_one (Real.exp_pos t)).le (hq_pos t).le)).trans
              (div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hc (sq_pos_of_pos (Real.exp_pos _))) hden_ge)
        _ = 1 / c * Real.exp (-x * t) := hexp_eq
  -- For every R > 0, apply Cauchy-Goursat to g_aux on [-R, R] × [-π, π]
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ t : ℝ in (-R)..R, K_aux x α (t + (-Real.pi : ℝ) * Complex.I) -
        K_aux x α (t + (Real.pi : ℝ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α (R + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α ((-R : ℝ) + y * Complex.I)) +
      ((1 + (α : ℂ))⁻¹ *
        ((∫ t : ℝ in (-R)..R, ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹ -
            ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹) +
         Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, ((R : ℂ) + y * Complex.I)⁻¹) -
         Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, ((-R : ℝ) + y * Complex.I)⁻¹))) = 0 := by
    intro R hR
    set z₀ : ℂ := (-R : ℝ) + (-Real.pi : ℝ) * Complex.I
    set w₀ : ℂ := (R : ℝ) + (Real.pi : ℝ) * Complex.I
    have hzre : z₀.re = -R := by simp [z₀]
    have hzim : z₀.im = -Real.pi := by simp [z₀]
    have hwre : w₀.re = R := by simp [w₀]
    have hwim : w₀.im = Real.pi := by simp [w₀]
    have hdiff_off : ∀ z : ℂ, z ≠ 0 → |z.im| ≤ Real.pi → DifferentiableAt ℂ (g_aux x α) z := by
      intro z hz0 him
      have h1e : (1 : ℂ) - Complex.exp z ≠ 0 := one_sub_cexp_ne_zero hz0 him
      have hea : Complex.exp ((x : ℂ) * z) + (α : ℂ) ≠ 0 := cexp_mul_add_pos_ne_zero hx hα him
      have hd : DifferentiableAt ℂ (fun u : ℂ => K_aux x α u + ((1 + (α : ℂ)) * u)⁻¹) z := by
        unfold K_aux
        refine DifferentiableAt.add ?_ ?_
        · refine DifferentiableAt.mul ?_ ?_
          · exact ((differentiableAt_const _).sub Complex.differentiableAt_exp).inv h1e
          · exact ((((differentiableAt_const _).mul differentiableAt_id).cexp).add
              (differentiableAt_const _)).inv hea
        · exact ((differentiableAt_const _).mul differentiableAt_id).inv (mul_ne_zero h1a_ne hz0)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with u hu
      simp [g_aux, hu]
    have hcont_rect : ContinuousOn (g_aux x α) (uIcc z₀.re w₀.re ×ℂ uIcc z₀.im w₀.im) := by
      intro z hz
      by_cases hz0 : z = 0
      · rw [hz0]; exact (continuousAt_g_aux_zero hx hα).continuousWithinAt
      · have him : |z.im| ≤ Real.pi := by
          have hz2 := hz.2
          rw [hzim, hwim, uIcc_of_le (by linarith [Real.pi_pos])] at hz2
          exact abs_le.mpr hz2
        exact (hdiff_off z hz0 him).continuousAt.continuousWithinAt
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (g_aux x α) z₀ w₀ {(0 : ℂ)} (Set.countable_singleton 0) hcont_rect (fun z hz => by
        have hz0 : z ≠ 0 := by intro h; exact hz.2 (Set.mem_singleton_iff.mpr h)
        have him : |z.im| ≤ Real.pi := by
          have hz2 := hz.1.2
          rw [hzim, hwim, min_eq_left (by linarith [Real.pi_pos]),
            max_eq_right (by linarith [Real.pi_pos])] at hz2
          exact abs_le.mpr ⟨hz2.1.le, hz2.2.le⟩
        exact hdiff_off z hz0 him)
    rw [hzre, hzim, hwre, hwim] at hcg
    -- On every boundary side, z ≠ 0, so g_aux = K_aux + (1+α)⁻¹ * z⁻¹
    have hbot : (∫ t : ℝ in (-R)..R, g_aux x α (t + (-Real.pi : ℝ) * Complex.I)) =
        (∫ t : ℝ in (-R)..R, K_aux x α (t + (-Real.pi : ℝ) * Complex.I)) +
        (1 + (α : ℂ))⁻¹ * (∫ t : ℝ in (-R)..R, ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹) := by
      have hne : ∀ t : ℝ, (t : ℂ) + (-Real.pi : ℝ) * Complex.I ≠ 0 := fun t h => by
        have := congr_arg Complex.im h; simp [Real.pi_pos.ne'] at this
      have hK_int : IntervalIntegrable (fun t : ℝ => K_aux x α (t + (-Real.pi : ℝ) * Complex.I)) volume (-R) R := by
        apply ContinuousOn.intervalIntegrable
        intro t _
        have h1e := one_sub_cexp_ne_zero (hne t) (by simp [abs_of_pos Real.pi_pos])
        have hea := cexp_mul_add_pos_ne_zero hx hα (z := (t : ℂ) + (-Real.pi : ℝ) * Complex.I)
          (by simp [abs_of_pos Real.pi_pos])
        unfold K_aux
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul
          (((continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp (by fun_prop))).inv₀ h1e))
          (((Complex.continuous_exp.continuousAt.comp (by fun_prop)).add continuousAt_const).inv₀ hea)
      have hI_int : IntervalIntegrable (fun t : ℝ => (1 + (α : ℂ))⁻¹ * ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹) volume (-R) R := by
        apply ContinuousOn.intervalIntegrable
        intro t _
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul continuousAt_const
          ((by fun_prop : ContinuousAt (fun t : ℝ => (t : ℂ) + (-Real.pi : ℝ) * Complex.I) t).inv₀ (hne t))
      have hcongr : ∀ t : ℝ, g_aux x α (t + (-Real.pi : ℝ) * Complex.I) =
          K_aux x α (t + (-Real.pi : ℝ) * Complex.I) +
          (1 + (α : ℂ))⁻¹ * ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹ := by
        intro t; rw [g_aux, if_neg (hne t), mul_inv]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_add hK_int hI_int, intervalIntegral.integral_const_mul]
    have htop : (∫ t : ℝ in (-R)..R, g_aux x α (t + (Real.pi : ℝ) * Complex.I)) =
        (∫ t : ℝ in (-R)..R, K_aux x α (t + (Real.pi : ℝ) * Complex.I)) +
        (1 + (α : ℂ))⁻¹ * (∫ t : ℝ in (-R)..R, ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹) := by
      have hne : ∀ t : ℝ, (t : ℂ) + (Real.pi : ℝ) * Complex.I ≠ 0 := fun t h => by
        have := congr_arg Complex.im h; simp [Real.pi_pos.ne'] at this
      have hK_int : IntervalIntegrable (fun t : ℝ => K_aux x α (t + (Real.pi : ℝ) * Complex.I)) volume (-R) R := by
        apply ContinuousOn.intervalIntegrable
        intro t _
        have h1e := one_sub_cexp_ne_zero (hne t) (by simp [abs_of_pos Real.pi_pos])
        have hea := cexp_mul_add_pos_ne_zero hx hα (z := (t : ℂ) + (Real.pi : ℝ) * Complex.I)
          (by simp [abs_of_pos Real.pi_pos])
        unfold K_aux
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul
          (((continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp (by fun_prop))).inv₀ h1e))
          (((Complex.continuous_exp.continuousAt.comp (by fun_prop)).add continuousAt_const).inv₀ hea)
      have hI_int : IntervalIntegrable (fun t : ℝ => (1 + (α : ℂ))⁻¹ * ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹) volume (-R) R := by
        apply ContinuousOn.intervalIntegrable
        intro t _
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul continuousAt_const
          ((by fun_prop : ContinuousAt (fun t : ℝ => (t : ℂ) + (Real.pi : ℝ) * Complex.I) t).inv₀ (hne t))
      have hcongr : ∀ t : ℝ, g_aux x α (t + (Real.pi : ℝ) * Complex.I) =
          K_aux x α (t + (Real.pi : ℝ) * Complex.I) +
          (1 + (α : ℂ))⁻¹ * ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹ := by
        intro t; rw [g_aux, if_neg (hne t), mul_inv]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_add hK_int hI_int, intervalIntegral.integral_const_mul]
    have hright : (∫ y : ℝ in (-Real.pi)..Real.pi, g_aux x α (R + y * Complex.I)) =
        (∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α (R + y * Complex.I)) +
        (1 + (α : ℂ))⁻¹ * (∫ y : ℝ in (-Real.pi)..Real.pi, ((R : ℂ) + y * Complex.I)⁻¹) := by
      have hne : ∀ y : ℝ, (R : ℂ) + y * Complex.I ≠ 0 := fun y h => by
        have := congr_arg Complex.re h; simp at this; linarith
      have hK_int : IntervalIntegrable (fun y : ℝ => K_aux x α (R + y * Complex.I)) volume (-Real.pi) Real.pi := by
        apply ContinuousOn.intervalIntegrable
        intro y hy
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hy
        have him : |((R : ℂ) + y * Complex.I).im| ≤ Real.pi := by simpa using abs_le.mpr hy
        have h1e := one_sub_cexp_ne_zero (hne y) him
        have hea := cexp_mul_add_pos_ne_zero hx hα him
        unfold K_aux
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul
          (((continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp (by fun_prop))).inv₀ h1e))
          (((Complex.continuous_exp.continuousAt.comp (by fun_prop)).add continuousAt_const).inv₀ hea)
      have hI_int : IntervalIntegrable (fun y : ℝ => (1 + (α : ℂ))⁻¹ * ((R : ℂ) + y * Complex.I)⁻¹) volume (-Real.pi) Real.pi := by
        apply ContinuousOn.intervalIntegrable
        intro y _
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul continuousAt_const
          ((by fun_prop : ContinuousAt (fun y : ℝ => (R : ℂ) + y * Complex.I) y).inv₀ (hne y))
      have hcongr : ∀ y : ℝ, g_aux x α (R + y * Complex.I) =
          K_aux x α (R + y * Complex.I) + (1 + (α : ℂ))⁻¹ * ((R : ℂ) + y * Complex.I)⁻¹ := by
        intro y; rw [g_aux, if_neg (hne y), mul_inv]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_add hK_int hI_int, intervalIntegral.integral_const_mul]
    have hleft : (∫ y : ℝ in (-Real.pi)..Real.pi, g_aux x α ((-R : ℝ) + y * Complex.I)) =
        (∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α ((-R : ℝ) + y * Complex.I)) +
        (1 + (α : ℂ))⁻¹ * (∫ y : ℝ in (-Real.pi)..Real.pi, ((-R : ℝ) + y * Complex.I)⁻¹) := by
      have hne : ∀ y : ℝ, ((-R : ℝ) : ℂ) + y * Complex.I ≠ 0 := fun y h => by
        have := congr_arg Complex.re h; simp at this; linarith
      have hK_int : IntervalIntegrable (fun y : ℝ => K_aux x α ((-R : ℝ) + y * Complex.I)) volume (-Real.pi) Real.pi := by
        apply ContinuousOn.intervalIntegrable
        intro y hy
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hy
        have him : |(((-R : ℝ) : ℂ) + y * Complex.I).im| ≤ Real.pi := by simpa using abs_le.mpr hy
        have h1e := one_sub_cexp_ne_zero (hne y) him
        have hea := cexp_mul_add_pos_ne_zero hx hα him
        unfold K_aux
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul
          (((continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp (by fun_prop))).inv₀ h1e))
          (((Complex.continuous_exp.continuousAt.comp (by fun_prop)).add continuousAt_const).inv₀ hea)
      have hI_int : IntervalIntegrable (fun y : ℝ => (1 + (α : ℂ))⁻¹ * (((-R : ℝ) : ℂ) + y * Complex.I)⁻¹) volume (-Real.pi) Real.pi := by
        apply ContinuousOn.intervalIntegrable
        intro y _
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul continuousAt_const
          ((by fun_prop : ContinuousAt (fun y : ℝ => ((-R : ℝ) : ℂ) + y * Complex.I) y).inv₀ (hne y))
      have hcongr : ∀ y : ℝ, g_aux x α ((-R : ℝ) + y * Complex.I) =
          K_aux x α ((-R : ℝ) + y * Complex.I) + (1 + (α : ℂ))⁻¹ * (((-R : ℝ) : ℂ) + y * Complex.I)⁻¹ := by
        intro y; rw [g_aux, if_neg (hne y), mul_inv]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_add hK_int hI_int, intervalIntegral.integral_const_mul]
    have hK_sub : (∫ t : ℝ in (-R)..R, K_aux x α (t + (-Real.pi : ℝ) * Complex.I)) -
        (∫ t : ℝ in (-R)..R, K_aux x α (t + (Real.pi : ℝ) * Complex.I)) =
        ∫ t : ℝ in (-R)..R, K_aux x α (t + (-Real.pi : ℝ) * Complex.I) -
          K_aux x α (t + (Real.pi : ℝ) * Complex.I) := by
      symm
      apply intervalIntegral.integral_sub
      · apply ContinuousOn.intervalIntegrable
        intro t _
        have hne : (t : ℂ) + (-Real.pi : ℝ) * Complex.I ≠ 0 := fun h => by
          have := congr_arg Complex.im h; simp [Real.pi_pos.ne'] at this
        have h1e := one_sub_cexp_ne_zero hne (by simp [abs_of_pos Real.pi_pos])
        have hea := cexp_mul_add_pos_ne_zero hx hα (z := (t : ℂ) + (-Real.pi : ℝ) * Complex.I)
          (by simp [abs_of_pos Real.pi_pos])
        unfold K_aux
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul
          (((continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp (by fun_prop))).inv₀ h1e))
          (((Complex.continuous_exp.continuousAt.comp (by fun_prop)).add continuousAt_const).inv₀ hea)
      · apply ContinuousOn.intervalIntegrable
        intro t _
        have hne : (t : ℂ) + (Real.pi : ℝ) * Complex.I ≠ 0 := fun h => by
          have := congr_arg Complex.im h; simp [Real.pi_pos.ne'] at this
        have h1e := one_sub_cexp_ne_zero hne (by simp [abs_of_pos Real.pi_pos])
        have hea := cexp_mul_add_pos_ne_zero hx hα (z := (t : ℂ) + (Real.pi : ℝ) * Complex.I)
          (by simp [abs_of_pos Real.pi_pos])
        unfold K_aux
        exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul
          (((continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp (by fun_prop))).inv₀ h1e))
          (((Complex.continuous_exp.continuousAt.comp (by fun_prop)).add continuousAt_const).inv₀ hea)
    have hI_sub : (∫ t : ℝ in (-R)..R, ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹) -
        (∫ t : ℝ in (-R)..R, ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹) =
        ∫ t : ℝ in (-R)..R, ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹ -
          ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹ := by
      symm
      apply intervalIntegral.integral_sub
      · apply ContinuousOn.intervalIntegrable
        intro t _
        have hne : (t : ℂ) + (-Real.pi : ℝ) * Complex.I ≠ 0 := fun h => by
          have := congr_arg Complex.im h; simp [Real.pi_pos.ne'] at this
        exact ContinuousAt.continuousWithinAt
          ((by fun_prop : ContinuousAt (fun t : ℝ => (t : ℂ) + (-Real.pi : ℝ) * Complex.I) t).inv₀ hne)
      · apply ContinuousOn.intervalIntegrable
        intro t _
        have hne : (t : ℂ) + (Real.pi : ℝ) * Complex.I ≠ 0 := fun h => by
          have := congr_arg Complex.im h; simp [Real.pi_pos.ne'] at this
        exact ContinuousAt.continuousWithinAt
          ((by fun_prop : ContinuousAt (fun t : ℝ => (t : ℂ) + (Real.pi : ℝ) * Complex.I) t).inv₀ hne)
    simp only [Complex.ofReal_neg, smul_eq_mul] at hcg hbot htop hright hleft hK_sub hI_sub ⊢
    rw [hbot, htop, hright, hleft] at hcg
    linear_combination hcg - hK_sub - (1 + (α : ℂ))⁻¹ * hI_sub
  -- Take limits as R → +∞ of each piece
  have hlim_horiz_K : Tendsto
      (fun R : ℝ => ∫ t : ℝ in (-R)..R, K_aux x α (t + (-Real.pi : ℝ) * Complex.I) -
        K_aux x α (t + (Real.pi : ℝ) * Complex.I))
      atTop (𝓝 ((2 * Complex.I) * ((∫ t : ℝ, φ t : ℝ) : ℂ))) := by
    have heq : (fun R : ℝ => ∫ t : ℝ in (-R)..R, K_aux x α (t + (-Real.pi : ℝ) * Complex.I) -
        K_aux x α (t + (Real.pi : ℝ) * Complex.I)) =
        (fun R : ℝ => (2 * Complex.I) * (((∫ t : ℝ in (-R)..R, φ t) : ℝ) : ℂ)) := by
      ext R
      simp_rw [K_aux_diff_on_horiz hx hα]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [heq]
    have ht : Tendsto (fun R : ℝ => ∫ t : ℝ in (-R)..R, φ t) atTop (𝓝 (∫ t : ℝ, φ t)) :=
      intervalIntegral_tendsto_integral hφ_int tendsto_neg_atTop_atBot tendsto_id
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul (2 * Complex.I)
  have hlim_right_K : Tendsto
      (fun R : ℝ => ∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α (R + y * Complex.I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (show Tendsto (fun R : ℝ => (2 * Real.pi) / (Real.exp R - 1)) atTop (𝓝 0) from ?_)
    · filter_upwards [eventually_ge_atTop (max 1 (Real.log (α + 1) / x + 1))] with R hR
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hRx : Real.log (α + 1) / x + 1 ≤ R := (le_max_right _ _).trans hR
      have hexp1 : 1 < Real.exp R := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
      have hexpx : α + 1 ≤ Real.exp (x * R) := by
        have h1 : Real.log (α + 1) ≤ x * R := by
          have : Real.log (α + 1) / x < R := by linarith
          have hlt := (div_lt_iff₀ hx.1).mp this
          linarith
        exact (Real.exp_log (by linarith)).symm.trans_le (Real.exp_le_exp.mpr h1)
      have hbd : ∀ y ∈ uIoc (-Real.pi) Real.pi, ‖K_aux x α (R + y * Complex.I)‖ ≤ 1 / (Real.exp R - 1) := by
        intro y _
        unfold K_aux
        rw [norm_mul, norm_inv, norm_inv]
        have hnorm1 : Real.exp R - 1 ≤ ‖(1 : ℂ) - Complex.exp (R + y * Complex.I)‖ := by
          have hn := norm_sub_norm_le (Complex.exp ((R : ℂ) + y * Complex.I)) 1
          rw [norm_sub_rev, Complex.norm_exp, show ((R : ℂ) + y * Complex.I).re = R by simp, norm_one] at hn
          exact hn
        have hnorm2 : 1 ≤ ‖Complex.exp ((x : ℂ) * (R + y * Complex.I)) + (α : ℂ)‖ := by
          have hn := norm_sub_norm_le (Complex.exp ((x : ℂ) * ((R : ℂ) + y * Complex.I))) (-(α : ℂ))
          rw [sub_neg_eq_add, Complex.norm_exp,
            show ((x : ℂ) * ((R : ℂ) + y * Complex.I)).re = x * R by simp,
            norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα] at hn
          linarith
        have hinv1 : ‖(1 : ℂ) - Complex.exp (R + y * Complex.I)‖⁻¹ ≤ (Real.exp R - 1)⁻¹ :=
          inv_anti₀ (by linarith) hnorm1
        have hinv2 : ‖Complex.exp ((x : ℂ) * (R + y * Complex.I)) + (α : ℂ)‖⁻¹ ≤ 1 := by
          simpa using inv_anti₀ zero_lt_one hnorm2
        calc ‖(1 : ℂ) - Complex.exp (R + y * Complex.I)‖⁻¹ *
              ‖Complex.exp ((x : ℂ) * (R + y * Complex.I)) + (α : ℂ)‖⁻¹
            ≤ (Real.exp R - 1)⁻¹ * 1 := mul_le_mul hinv1 hinv2 (inv_nonneg.mpr (norm_nonneg _))
              (inv_nonneg.mpr (by linarith))
          _ = 1 / (Real.exp R - 1) := by ring
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hlen : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
      rw [hlen] at hint_le
      simpa [div_eq_mul_inv, mul_comm] using hint_le
    · have hexp_inf : Tendsto (fun R : ℝ => Real.exp R - 1) atTop atTop :=
        Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hexp_inf
  have hlim_left_K : Tendsto
      (fun R : ℝ => ∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α ((-R : ℝ) + y * Complex.I))
      atTop (𝓝 ((2 * Real.pi : ℂ) * (α : ℂ)⁻¹)) := by
    have hconst : (2 * Real.pi : ℂ) * (α : ℂ)⁻¹ =
        ∫ _ : ℝ in (-Real.pi)..Real.pi, (α : ℂ)⁻¹ := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
      push_cast; ring
    rw [hconst, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hsub_eq : ∀ᶠ R : ℝ in atTop,
        (∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α ((-R : ℝ) + y * Complex.I)) -
        (∫ _ : ℝ in (-Real.pi)..Real.pi, (α : ℂ)⁻¹) =
        ∫ y : ℝ in (-Real.pi)..Real.pi, (K_aux x α ((-R : ℝ) + y * Complex.I) - (α : ℂ)⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      symm
      refine intervalIntegral.integral_sub ?_ intervalIntegrable_const
      apply ContinuousOn.intervalIntegrable
      intro y hy
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hy
      have hne : ((-R : ℝ) : ℂ) + y * Complex.I ≠ 0 := fun h => by
        have := congr_arg Complex.re h; simp at this; linarith
      have him : |(((-R : ℝ) : ℂ) + y * Complex.I).im| ≤ Real.pi := by simpa using abs_le.mpr hy
      have h1e := one_sub_cexp_ne_zero hne him
      have hea := cexp_mul_add_pos_ne_zero hx hα him
      unfold K_aux
      exact ContinuousAt.continuousWithinAt <| ContinuousAt.mul
        (((continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp (by fun_prop))).inv₀ h1e))
        (((Complex.continuous_exp.continuousAt.comp (by fun_prop)).add continuousAt_const).inv₀ hea)
    refine squeeze_zero_norm' ?_ (show Tendsto (fun R : ℝ =>
        (2 * Real.pi) * ((2 * (Real.exp (-x * R) + (α + 1) * Real.exp (-R))) / (α ^ 2 / 2))) atTop (𝓝 0) from ?_)
    · filter_upwards [hsub_eq, eventually_ge_atTop (max 1 (Real.log (2 / α) / x + 1))] with R hEq hR
      rw [hEq, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hRx : Real.log (2 / α) / x + 1 ≤ R := (le_max_right _ _).trans hR
      have hexpR : Real.exp (-R) ≤ 1 / 2 := by
        have h1 : Real.exp (-R) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
          simpa [one_div] using inv_anti₀ zero_lt_two h2
        rw [show Real.exp (-1) = (Real.exp 1)⁻¹ from Real.exp_neg 1] at h1
        exact h1.trans h3
      have hexpxR : Real.exp (-x * R) ≤ α / 2 := by
        have h1 : Real.log (2 / α) ≤ x * R := by
          have : Real.log (2 / α) / x < R := by linarith
          have hlt := (div_lt_iff₀ hx.1).mp this
          linarith
        have h2 : 2 / α ≤ Real.exp (x * R) :=
          (Real.exp_log (div_pos two_pos hα)).symm.trans_le (Real.exp_le_exp.mpr h1)
        rw [show -x * R = -(x * R) by ring, Real.exp_neg]
        have := inv_anti₀ (div_pos two_pos hα) h2
        simpa [inv_div] using this
      have hbd : ∀ y ∈ uIoc (-Real.pi) Real.pi,
          ‖K_aux x α ((-R : ℝ) + y * Complex.I) - (α : ℂ)⁻¹‖ ≤
            (2 * (Real.exp (-x * R) + (α + 1) * Real.exp (-R))) / (α ^ 2 / 2) := by
        intro y _
        set u : ℂ := Complex.exp (((-R : ℝ) : ℂ) + y * Complex.I)
        set v : ℂ := Complex.exp ((x : ℂ) * (((-R : ℝ) : ℂ) + y * Complex.I))
        have hu : ‖u‖ = Real.exp (-R) := by simp [u, Complex.norm_exp]
        have hv : ‖v‖ = Real.exp (-x * R) := by simp [v, Complex.norm_exp]
        have h1u : 1 / 2 ≤ ‖(1 : ℂ) - u‖ := by
          have hn := norm_sub_norm_le (1 : ℂ) u
          rw [norm_one, hu] at hn; linarith
        have hva : α / 2 ≤ ‖v + (α : ℂ)‖ := by
          have hn := norm_sub_norm_le (α : ℂ) (-v)
          rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hα, hv] at hn; linarith
        have h1u_ne : (1 : ℂ) - u ≠ 0 := norm_pos_iff.mp (by linarith)
        have hva_ne : v + (α : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
        have hdiff : K_aux x α ((-R : ℝ) + y * Complex.I) - (α : ℂ)⁻¹ =
            ((α : ℂ) - ((1 : ℂ) - u) * (v + (α : ℂ))) / ((α : ℂ) * ((1 : ℂ) - u) * (v + (α : ℂ))) := by
          unfold K_aux; change ((1 - u)⁻¹ * (v + (α : ℂ))⁻¹ - (α : ℂ)⁻¹ = _)
          field_simp [h1u_ne, hva_ne, hα_ne]
        rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
        have hnum_eq : (α : ℂ) - ((1 : ℂ) - u) * (v + (α : ℂ)) = -v + u * ((α : ℂ) + v) := by ring
        have hnum_le : ‖(α : ℂ) - ((1 : ℂ) - u) * (v + (α : ℂ))‖ ≤
            2 * (Real.exp (-x * R) + (α + 1) * Real.exp (-R)) := by
          rw [hnum_eq]
          have h1 : ‖-v + u * ((α : ℂ) + v)‖ ≤ ‖v‖ + ‖u‖ * (α + ‖v‖) := by
            calc ‖-v + u * ((α : ℂ) + v)‖
                ≤ ‖-v‖ + ‖u * ((α : ℂ) + v)‖ := norm_add_le _ _
              _ = ‖v‖ + ‖u‖ * ‖(α : ℂ) + v‖ := by rw [norm_neg, norm_mul]
              _ ≤ ‖v‖ + ‖u‖ * (‖(α : ℂ)‖ + ‖v‖) := by
                  gcongr; exact norm_add_le _ _
              _ = ‖v‖ + ‖u‖ * (α + ‖v‖) := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
          rw [hu, hv] at h1
          have hv1 : Real.exp (-x * R) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
          nlinarith [Real.exp_pos (-R), Real.exp_pos (-x * R)]
        have hden_ge : α ^ 2 / 4 ≤ α * ‖(1 : ℂ) - u‖ * ‖v + (α : ℂ)‖ := by
          have : α * (1 / 2) * (α / 2) ≤ α * ‖(1 : ℂ) - u‖ * ‖v + (α : ℂ)‖ := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1u hα.le) hva (by positivity) (by positivity)
          linarith
        -- Wait: α^2 / 4 vs α^2 / 2, adjust factor 2 in numerator -> 4 / (α^2 / 2) or use α^2 / 4!
        have h1 : ‖(α : ℂ) - ((1 : ℂ) - u) * (v + (α : ℂ))‖ ≤
            Real.exp (-x * R) + (α + 1) * Real.exp (-R) := by
          rw [hnum_eq]
          have h2 : ‖-v + u * ((α : ℂ) + v)‖ ≤ ‖v‖ + ‖u‖ * (α + ‖v‖) := by
            calc ‖-v + u * ((α : ℂ) + v)‖
                ≤ ‖-v‖ + ‖u * ((α : ℂ) + v)‖ := norm_add_le _ _
              _ = ‖v‖ + ‖u‖ * ‖(α : ℂ) + v‖ := by rw [norm_neg, norm_mul]
              _ ≤ ‖v‖ + ‖u‖ * (‖(α : ℂ)‖ + ‖v‖) := by
                  gcongr; exact norm_add_le _ _
              _ = ‖v‖ + ‖u‖ * (α + ‖v‖) := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
          rw [hu, hv] at h2
          have hv1 : Real.exp (-x * R) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
          nlinarith [Real.exp_pos (-R)]
        calc ‖(α : ℂ) - ((1 : ℂ) - u) * (v + (α : ℂ))‖ / (α * ‖(1 : ℂ) - u‖ * ‖v + (α : ℂ)‖)
            ≤ (Real.exp (-x * R) + (α + 1) * Real.exp (-R)) / (α ^ 2 / 4) :=
              (div_le_div_of_nonneg_right h1 (by positivity)).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
          _ = (2 * (Real.exp (-x * R) + (α + 1) * Real.exp (-R))) / (α ^ 2 / 2) := by ring
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
      rw [hlen] at hint_le
      simpa [mul_comm] using hint_le
    · have h1 : Tendsto (fun R : ℝ => Real.exp (-x * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [hx.1]))
      have h2 : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h3 := (h1.add (h2.const_mul (α + 1))).const_mul 2 |>.div_const (α ^ 2 / 2) |>.const_mul (2 * Real.pi)
      simpa using h3
  have hlim_horiz_inv : Tendsto
      (fun R : ℝ => ∫ t : ℝ in (-R)..R, ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹ -
        ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹)
      atTop (𝓝 (2 * Real.pi * Complex.I)) := by
    have heq : ∀ R : ℝ,
        (∫ t : ℝ in (-R)..R, ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹ -
          ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹) =
        (2 * Complex.I) * (((Real.arctan (R / Real.pi) - Real.arctan ((-R) / Real.pi)) : ℝ) : ℂ) := by
      intro R
      have hpt : ∀ t : ℝ, ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹ -
          ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹ =
          (2 * Complex.I) * (((Real.pi / (t ^ 2 + Real.pi ^ 2) : ℝ)) : ℂ) := by
        intro t
        have h1 : (t : ℂ) + (-Real.pi : ℝ) * Complex.I ≠ 0 := fun h => by
          have := congr_arg Complex.im h; simp [Real.pi_pos.ne'] at this
        have h2 : (t : ℂ) + (Real.pi : ℝ) * Complex.I ≠ 0 := fun h => by
          have := congr_arg Complex.im h; simp [Real.pi_pos.ne'] at this
        have hprod : ((t : ℂ) + (-Real.pi : ℝ) * Complex.I) * ((t : ℂ) + (Real.pi : ℝ) * Complex.I) =
            (t : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 := by
          have hi : Complex.I ^ 2 = -1 := Complex.I_sq
          push_cast
          calc ((t : ℂ) + -(Real.pi : ℂ) * Complex.I) * ((t : ℂ) + (Real.pi : ℂ) * Complex.I)
              = (t : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 := by ring
            _ = (t : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 := by rw [hi]; ring
        have h3 : (t : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 ≠ 0 := by rw [← hprod]; exact mul_ne_zero h1 h2
        push_cast
        have hLHS : ((t : ℂ) + -(Real.pi : ℂ) * Complex.I)⁻¹ - ((t : ℂ) + (Real.pi : ℂ) * Complex.I)⁻¹ =
            (2 * Complex.I * (Real.pi : ℂ)) / ((t : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2) := by
          have h1' : (t : ℂ) + -(Real.pi : ℂ) * Complex.I ≠ 0 := by simpa using h1
          have h2' : (t : ℂ) + (Real.pi : ℂ) * Complex.I ≠ 0 := by simpa using h2
          have hprod' : ((t : ℂ) + -(Real.pi : ℂ) * Complex.I) * ((t : ℂ) + (Real.pi : ℂ) * Complex.I) =
              (t : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 := by simpa using hprod
          rw [inv_sub_inv h1' h2', hprod']
          congr 1; ring
        rw [hLHS]
        ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      congr 1
      norm_cast
      have hftc : ∫ t : ℝ in (-R)..R, Real.pi / (t ^ 2 + Real.pi ^ 2) =
          Real.arctan (R / Real.pi) - Real.arctan ((-R) / Real.pi) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.arctan (t / Real.pi))
          (fun t _ => ?_) ?_
        · have hd : HasDerivAt (fun t : ℝ => t / Real.pi) (1 / Real.pi) t := by
            simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const Real.pi⁻¹
          have hc := (Real.hasDerivAt_arctan (t / Real.pi)).comp t hd
          have hval : 1 / (1 + (t / Real.pi) ^ 2) * (1 / Real.pi) = Real.pi / (t ^ 2 + Real.pi ^ 2) := by
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hd1 : t ^ 2 + Real.pi ^ 2 ≠ 0 :=
              (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos Real.pi_pos)).ne'
            have hd2 : 1 + (t / Real.pi) ^ 2 ≠ 0 :=
              (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
            field_simp [hpi, hd1, hd2]
            ring
          rwa [hval] at hc
        · apply Continuous.intervalIntegrable
          refine Continuous.div continuous_const (by fun_prop) (fun t => ?_)
          exact (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos Real.pi_pos)).ne'
      exact hftc
    simp_rw [heq]
    have h1 : Tendsto (fun R : ℝ => Real.arctan (R / Real.pi)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (tendsto_id.atTop_div_const Real.pi_pos)
    have h2 : Tendsto (fun R : ℝ => Real.arctan ((-R) / Real.pi)) atTop (𝓝 (-(Real.pi / 2))) := by
      have : (fun R : ℝ => Real.arctan ((-R) / Real.pi)) = (fun R : ℝ => -Real.arctan (R / Real.pi)) := by
        ext R; rw [neg_div, Real.arctan_neg]
      rw [this]; exact h1.neg
    have h3 : Tendsto (fun R : ℝ => Real.arctan (R / Real.pi) - Real.arctan ((-R) / Real.pi))
        atTop (𝓝 Real.pi) := by
      have := h1.sub h2
      simpa [sub_neg_eq_add, add_halves] using this
    have h4 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h3).const_mul (2 * Complex.I)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h4
  have hlim_vert_inv : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → Tendsto
      (fun R : ℝ => ∫ y : ℝ in (-Real.pi)..Real.pi, ((sgn * R : ℝ) + y * Complex.I)⁻¹)
      atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ => (2 * Real.pi) / R) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hbd : ∀ y ∈ uIoc (-Real.pi) Real.pi, ‖(((sgn * R : ℝ) : ℂ) + y * Complex.I)⁻¹‖ ≤ 1 / R := by
      intro y _
      rw [norm_inv]
      have hre : R ≤ ‖((sgn * R : ℝ) : ℂ) + y * Complex.I‖ := by
        have h1 := Complex.abs_re_le_norm (((sgn * R : ℝ) : ℂ) + y * Complex.I)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
        rcases hsgn with rfl | rfl <;> simpa [abs_of_pos hR] using h1
      simpa [one_div] using inv_anti₀ hR hre
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
      rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
    rw [hlen] at hint_le
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [div_eq_mul_inv, mul_comm] using hint_le
  have hlim_r_inv : Tendsto
      (fun R : ℝ => ∫ y : ℝ in (-Real.pi)..Real.pi, ((R : ℂ) + y * Complex.I)⁻¹) atTop (𝓝 0) := by
    simpa [one_mul] using hlim_vert_inv 1 (Or.inl rfl)
  have hlim_l_inv : Tendsto
      (fun R : ℝ => ∫ y : ℝ in (-Real.pi)..Real.pi, (((-R : ℝ) : ℂ) + y * Complex.I)⁻¹) atTop (𝓝 0) := by
    simpa [neg_one_mul] using hlim_vert_inv (-1) (Or.inr rfl)
  -- Combine all limits
  have htotal_lim : Tendsto
      (fun R : ℝ =>
        (∫ t : ℝ in (-R)..R, K_aux x α (t + (-Real.pi : ℝ) * Complex.I) -
          K_aux x α (t + (Real.pi : ℝ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α (R + y * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α ((-R : ℝ) + y * Complex.I)) +
        ((1 + (α : ℂ))⁻¹ *
          ((∫ t : ℝ in (-R)..R, ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹ -
              ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹) +
           Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, ((R : ℂ) + y * Complex.I)⁻¹) -
           Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, ((-R : ℝ) + y * Complex.I)⁻¹))))
      atTop
      (𝓝 ((2 * Complex.I) * ((∫ t : ℝ, φ t : ℝ) : ℂ) + Complex.I * 0 -
        Complex.I * ((2 * Real.pi : ℂ) * (α : ℂ)⁻¹) +
        ((1 + (α : ℂ))⁻¹ * (2 * Real.pi * Complex.I + Complex.I * 0 - Complex.I * 0)))) :=
    (((hlim_horiz_K.add (hlim_right_K.const_mul Complex.I)).sub
      (hlim_left_K.const_mul Complex.I)).add
      (((hlim_horiz_inv.add (hlim_r_inv.const_mul Complex.I)).sub
        (hlim_l_inv.const_mul Complex.I)).const_mul (1 + (α : ℂ))⁻¹))
  have hzero_lim : Tendsto
      (fun R : ℝ =>
        (∫ t : ℝ in (-R)..R, K_aux x α (t + (-Real.pi : ℝ) * Complex.I) -
          K_aux x α (t + (Real.pi : ℝ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α (R + y * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, K_aux x α ((-R : ℝ) + y * Complex.I)) +
        ((1 + (α : ℂ))⁻¹ *
          ((∫ t : ℝ in (-R)..R, ((t : ℂ) + (-Real.pi : ℝ) * Complex.I)⁻¹ -
              ((t : ℂ) + (Real.pi : ℝ) * Complex.I)⁻¹) +
           Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, ((R : ℂ) + y * Complex.I)⁻¹) -
           Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, ((-R : ℝ) + y * Complex.I)⁻¹))))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (hrect R hR).symm)
  have heq0 := tendsto_nhds_unique htotal_lim hzero_lim
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hC : ((∫ t : ℝ, φ t : ℝ) : ℂ) = ((Real.pi / (α * (1 + α)) : ℝ) : ℂ) := by
    push_cast
    apply mul_left_cancel₀ h2I
    have h1 : (2 * Complex.I) * ((∫ t : ℝ, φ t : ℝ) : ℂ) =
        2 * Complex.I * ((Real.pi : ℂ) * (α : ℂ)⁻¹ - (Real.pi : ℂ) * (1 + (α : ℂ))⁻¹) := by
      linear_combination heq0
    rw [h1]
    field_simp [hα_ne, h1a_ne]
    ring
  exact_mod_cast hC

lemma stieltjes_integral {x p : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) :
    ∫ s in Ioi (0 : ℝ), (p + s)⁻¹ * (s ^ (x - 1) * Real.sin (Real.pi * x) / den x s) =
    (Real.pi / a) * (p ^ (x - 1) / (p ^ x + a)) := by
  set α : ℝ := a / p ^ x with hα_def
  have hpx : 0 < p ^ x := Real.rpow_pos_of_pos hp x
  have hα : 0 < α := div_pos a_pos hpx
  -- Change of variables s = p * exp t
  have himg : (fun t : ℝ => p * Real.exp t) '' univ = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨t, rfl⟩; exact mul_pos hp (Real.exp_pos t)
    · intro hs; exact ⟨Real.log (s / p), by rw [Real.exp_log (div_pos hs hp)]; field_simp [hp.ne']⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ)) MeasurableSet.univ
    (f := fun t : ℝ => p * Real.exp t) (f' := fun t : ℝ => p * Real.exp t)
    (fun t _ => ((Real.hasDerivAt_exp t).const_mul p).hasDerivWithinAt)
    (fun t₁ _ t₂ _ h => Real.exp_injective (mul_left_cancel₀ hp.ne' h))
    (fun s => (p + s)⁻¹ * (s ^ (x - 1) * Real.sin (Real.pi * x) / den x s))
  rw [himg, Measure.restrict_univ] at hcov
  rw [hcov]
  have hpt : ∀ t : ℝ, |p * Real.exp t| •
      ((p + p * Real.exp t)⁻¹ * ((p * Real.exp t) ^ (x - 1) * Real.sin (Real.pi * x) / den x (p * Real.exp t))) =
      p ^ (-(x + 1)) * ((Real.exp (x * t) * Real.sin (Real.pi * x)) /
        ((1 + Real.exp t) * ((Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2))) := by
    intro t
    rw [smul_eq_mul, abs_of_pos (mul_pos hp (Real.exp_pos t))]
    have hpe : (p * Real.exp t) ^ x = p ^ x * Real.exp (x * t) := by
      rw [Real.mul_rpow hp.le (Real.exp_pos t).le, ← Real.exp_mul, mul_comm t x]
    have hpe1 : (p * Real.exp t) ^ (x - 1) = p ^ (x - 1) * Real.exp ((x - 1) * t) := by
      rw [Real.mul_rpow hp.le (Real.exp_pos t).le, ← Real.exp_mul, mul_comm t (x - 1)]
    have hden_eq : den x (p * Real.exp t) = (p ^ x) ^ 2 *
        ((Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2) := by
      unfold den; rw [hpe, hα_def]; field_simp [hpx.ne']
    have hexp_mul : Real.exp t * Real.exp ((x - 1) * t) = Real.exp (x * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hp_pow : p * p ^ (x - 1) / (p * (p ^ x) ^ 2) = p ^ (-(x + 1)) := by
      have h1 : p * p ^ (x - 1) = p ^ x := by
        calc p * p ^ (x - 1) = p ^ (1 : ℝ) * p ^ (x - 1) := by rw [Real.rpow_one]
          _ = p ^ (1 + (x - 1)) := (Real.rpow_add hp 1 (x - 1)).symm
          _ = p ^ x := by congr 1; ring
      have h2 : p * (p ^ x) ^ 2 = p ^ (2 * x + 1) := by
        calc p * (p ^ x) ^ 2 = p ^ (1 : ℝ) * (p ^ x * p ^ x) := by rw [Real.rpow_one, sq]
          _ = p ^ (1 : ℝ) * p ^ (x + x) := by rw [← Real.rpow_add hp]
          _ = p ^ (1 + (x + x)) := (Real.rpow_add hp 1 (x + x)).symm
          _ = p ^ (2 * x + 1) := by congr 1; ring
      rw [h1, h2, ← Real.rpow_sub hp]
      congr 1; ring
    rw [hpe1, hden_eq]
    have h1et : 1 + Real.exp t ≠ 0 := (add_pos zero_lt_one (Real.exp_pos t)).ne'
    have hden2 : (Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2 ≠ 0 := by
      have hpos := den_pos (s := p * Real.exp t) hx
      rw [hden_eq] at hpos
      exact (pos_of_mul_pos_right hpos (sq_nonneg (p ^ x))).ne'
    have hpt1 : p + p * Real.exp t = p * (1 + Real.exp t) := by ring
    rw [hpt1]
    calc p * Real.exp t * ((p * (1 + Real.exp t))⁻¹ *
            (p ^ (x - 1) * Real.exp ((x - 1) * t) * Real.sin (Real.pi * x) /
              ((p ^ x) ^ 2 * ((Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2))))
        = (p * p ^ (x - 1) / (p * (p ^ x) ^ 2)) *
            ((Real.exp t * Real.exp ((x - 1) * t)) * Real.sin (Real.pi * x) /
              ((1 + Real.exp t) * ((Real.exp (x * t)) ^ 2 + 2 * α * Real.exp (x * t) * Real.cos (Real.pi * x) + α ^ 2))) := by
          field_simp [hp.ne', h1et, hpx.ne', hden2]
      _ = _ := by rw [hp_pow, hexp_mul]
  simp_rw [hpt]
  rw [integral_const_mul, stieltjes_exp_integral hx hα, hα_def]
  have hpxa : p ^ x + a ≠ 0 := (add_pos hpx a_pos).ne'
  have hpx1 : p ^ (-(x + 1)) * (p ^ x) ^ 2 = p ^ (x - 1) := by
    rw [sq, ← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring
  calc p ^ (-(x + 1)) * (Real.pi / (a / p ^ x * (1 + a / p ^ x)))
      = (p ^ (-(x + 1)) * (p ^ x) ^ 2) * (Real.pi / (a * (p ^ x + a))) := by
        field_simp [hpx.ne', a_pos.ne', hpxa]
    _ = p ^ (x - 1) * (Real.pi / (a * (p ^ x + a))) := by rw [hpx1]
    _ = Real.pi / a * (p ^ (x - 1) / (p ^ x + a)) := by field_simp [a_pos.ne', hpxa]

/-! ### Section 3: Laplace transform identification and Weierstrass uniqueness -/

lemma Gamma_ge_half_on_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : (1 / 2 : ℝ) ≤ Real.Gamma t := by
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (Real.log ∘ Real.Gamma) := Real.convexOn_log_Gamma
  have hdiff1 : HasDerivAt (Real.log ∘ Real.Gamma) (-Real.eulerMascheroniConstant) 1 := by
    have hg := Real.hasDerivAt_Gamma_one
    have hlog := hg.log (by rw [Real.Gamma_one]; norm_num)
    simpa [Real.Gamma_one, Function.comp_def] using hlog
  have hlog_ge : -Real.eulerMascheroniConstant * (t - 1) ≤ Real.log (Real.Gamma t) := by
    by_cases h : t = 1
    · rw [h]; simp [Real.Gamma_one]
    · have hgt : 1 < t := lt_of_le_of_ne ht1 (Ne.symm h)
      have hsec := hconv.le_slope_of_hasDerivAt (x := 1) (y := t)
        (by norm_num : (1 : ℝ) ∈ Ioi 0) (show (0 : ℝ) < t by linarith) hgt hdiff1
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, Real.Gamma_one, Real.log_one,
        sub_zero, le_div_iff₀ (sub_pos.mpr hgt)] at hsec
      exact hsec
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hlog_lb : -(2 / 3 : ℝ) ≤ Real.log (Real.Gamma t) := by nlinarith
  have hexp_ge : Real.exp (-(2 / 3 : ℝ)) ≤ Real.Gamma t := by
    rw [← Real.exp_log (Real.Gamma_pos_of_pos (by linarith))]
    exact Real.exp_le_exp.mpr hlog_lb
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(2 / 3 : ℝ)) := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have he2 : Real.exp 2 < 8 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith [Real.exp_pos 1]
    have hlt : Real.exp (2 / 3 : ℝ) ^ 3 < 2 ^ 3 := by linarith
    have hle : Real.exp (2 / 3 : ℝ) ≤ 2 := by
      by_contra hc; push Not at hc
      have : (2 : ℝ) ^ 3 < Real.exp (2 / 3 : ℝ) ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
      linarith
    exact hle
  exact hexp_half.trans hexp_ge

lemma Gamma_ge_half_mul_factorial : ∀ (k : ℕ) (t : ℝ), (k : ℝ) + 1 ≤ t → t ≤ (k : ℝ) + 2 →
    (1 / 2 : ℝ) * (Nat.factorial k : ℝ) ≤ Real.Gamma t
  | 0, t, h1, h2 => by
      simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one] at h1 h2 ⊢
      exact Gamma_ge_half_on_Icc h1 h2
  | k + 1, t, h1, h2 => by
      have ht_sub1 : (k : ℝ) + 1 ≤ t - 1 := by push_cast at h1; linarith
      have ht_sub2 : t - 1 ≤ (k : ℝ) + 2 := by push_cast at h2; linarith
      have ih := Gamma_ge_half_mul_factorial k (t - 1) ht_sub1 ht_sub2
      have ht_eq : t = (t - 1) + 1 := by ring
      have ht_pos : t - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [ht_eq, Real.Gamma_add_one ht_pos]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ t - 1 := by push_cast; linarith
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))
          = ((k + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (Nat.factorial k : ℝ)) := by ring
        _ ≤ (t - 1) * Real.Gamma (t - 1) :=
            mul_le_mul hk1 ih (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])

lemma Gamma_ge_half_of_one_le {t : ℝ} (ht : 1 ≤ t) : (1 / 2 : ℝ) ≤ Real.Gamma t := by
  set k := Nat.floor (t - 1)
  have hk1 : (k : ℝ) + 1 ≤ t := by linarith [Nat.floor_le (sub_nonneg.mpr ht)]
  have hk2 : t ≤ (k : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (t - 1)]
  have h := Gamma_ge_half_mul_factorial k t hk1 hk2
  have hfact : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  linarith

/-- Mittag-Leffler series E_x(-a * t^x). -/
noncomputable def E_ML (x t : ℝ) : ℝ :=
  ∑' n : ℕ, (-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1)

noncomputable def F_ML (x : ℝ) : ℝ := E_ML x 2

lemma E_ML_term_bound {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) (n : ℕ) :
    ‖(-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1)‖ ≤
      2 * (1 + t) * Real.exp ((1 + t) / 5) * (1 / 2 : ℝ) ^ n := by
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx.1.le
  have hGpos : 0 < Real.Gamma ((n : ℝ) * x + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hGpos, abs_pow, abs_mul, abs_neg,
    abs_of_pos a_pos, abs_of_nonneg (Real.rpow_nonneg ht x)]
  set k := Nat.floor ((n : ℝ) * x)
  have hk_le : (k : ℝ) ≤ (n : ℝ) * x := Nat.floor_le hnx
  have hk_lt : (n : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) * x)
  have hk_le_n : k ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := hk_le.trans (by nlinarith [hx.2, Nat.cast_nonneg (α := ℝ) n])
    exact_mod_cast this
  have hG_lb : (1 / 2 : ℝ) * (Nat.factorial k : ℝ) ≤ Real.Gamma ((n : ℝ) * x + 1) :=
    Gamma_ge_half_mul_factorial k ((n : ℝ) * x + 1) (by linarith) (by linarith)
  have ht_pow : (t ^ x) ^ n ≤ (1 + t) * (1 + t) ^ k := by
    have h1 : (t ^ x) ^ n = t ^ ((n : ℝ) * x) := by
      rw [← Real.rpow_natCast (t ^ x) n, ← Real.rpow_mul ht, mul_comm]
    rw [h1]
    have h2 : t ^ ((n : ℝ) * x) ≤ (1 + t) ^ ((n : ℝ) * x) :=
      Real.rpow_le_rpow ht (by linarith) hnx
    have h3 : (1 + t) ^ ((n : ℝ) * x) ≤ (1 + t) ^ ((k : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hk_lt.le
    have h4 : (1 + t) ^ ((k : ℝ) + 1) = (1 + t) * (1 + t) ^ k := by
      rw [Real.rpow_add (by linarith : (0 : ℝ) < 1 + t), Real.rpow_natCast, Real.rpow_one, mul_comm]
    linarith
  have ha_split : a ^ n ≤ (1 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ n := by
    have h1 : a = (1 / 5 : ℝ) * (1 / 2 : ℝ) := by norm_num [a]
    rw [h1, mul_pow]
    have h2 : (1 / 5 : ℝ) ^ n ≤ (1 / 5 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le_n
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hexp_k : ((1 + t) / 5) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((1 + t) / 5) :=
    Real.pow_div_factorial_le_exp ((1 + t) / 5) (by linarith) k
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc (a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1)
      = a ^ n * (t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1) := by rw [mul_pow]
    _ ≤ ((1 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ n) * ((1 + t) * (1 + t) ^ k) /
          ((1 / 2 : ℝ) * (Nat.factorial k : ℝ)) := by
        have hnum : a ^ n * (t ^ x) ^ n ≤ ((1 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ n) * ((1 + t) * (1 + t) ^ k) :=
          mul_le_mul ha_split ht_pow (pow_nonneg (Real.rpow_nonneg ht x) n) (by positivity)
        exact (div_le_div_of_nonneg_right hnum hGpos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hG_lb)
    _ = 2 * (1 + t) * (((1 + t) / 5) ^ k / (Nat.factorial k : ℝ)) * (1 / 2 : ℝ) ^ n := by
        have hdiv5 : ((1 + t) / 5) ^ k = (1 / 5 : ℝ) ^ k * (1 + t) ^ k := by
          rw [show (1 + t) / 5 = (1 / 5 : ℝ) * (1 + t) by ring, mul_pow]
        rw [hdiv5]; field_simp [hfact_pos.ne']
    _ ≤ 2 * (1 + t) * Real.exp ((1 + t) / 5) * (1 / 2 : ℝ) ^ n := by
        have hpos : 0 ≤ 2 * (1 + t) := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_k hpos) (by positivity)

lemma summable_E_ML {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    Summable (fun n : ℕ => (-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1)) := by
  have hgeom : Summable (fun n : ℕ => 2 * (1 + t) * Real.exp ((1 + t) / 5) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_norm_bounded hgeom (E_ML_term_bound hx ht)

lemma abs_E_ML_le {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    |E_ML x t| ≤ 4 * (1 + t) * Real.exp ((1 + t) / 5) := by
  have hgeom : Summable (fun n : ℕ => 2 * (1 + t) * Real.exp ((1 + t) / 5) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h1 : ‖E_ML x t‖ ≤ ∑' n : ℕ, 2 * (1 + t) * Real.exp ((1 + t) / 5) * (1 / 2 : ℝ) ^ n :=
    norm_tsum_le_tsum_norm (summable_E_ML hx ht).norm |>.trans
      (Summable.tsum_le_tsum (E_ML_term_bound hx ht) (summable_E_ML hx ht).norm hgeom)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
  rw [Real.norm_eq_abs] at h1
  linarith

lemma continuousOn_E_ML {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t => E_ML x t) (Ici (0 : ℝ)) := by
  intro t₀ ht₀
  have hmem : Icc (0 : ℝ) (t₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t₀ + 1), isOpen_Iio, show t₀ < t₀ + 1 by linarith, fun t ⟨h1, h2⟩ => ⟨h2, h1.le⟩⟩
  have hcont_cc : ContinuousOn (fun t => E_ML x t) (Icc (0 : ℝ) (t₀ + 1)) := by
    have hu : Summable (fun n : ℕ => 2 * (1 + (t₀ + 1)) * Real.exp ((1 + (t₀ + 1)) / 5) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine continuousOn_tsum (fun n => ?_) hu (fun n t ht => ?_)
    · refine ContinuousOn.div ?_ continuousOn_const
        (fun _ _ => (Real.Gamma_pos_of_pos (by linarith [mul_nonneg (Nat.cast_nonneg n) hx.1.le])).ne')
      refine ContinuousOn.pow (ContinuousOn.mul continuousOn_const ?_) n
      exact ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr hx.1.le)
    · refine (E_ML_term_bound hx ht.1 n).trans ?_
      have h1 : 1 + t ≤ 1 + (t₀ + 1) := by linarith [ht.2]
      have h2 : Real.exp ((1 + t) / 5) ≤ Real.exp ((1 + (t₀ + 1)) / 5) :=
        Real.exp_le_exp.mpr (by linarith [ht.2])
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by linarith [mem_Ici.mp ht₀]))
        (by positivity)
  exact (hcont_cc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

lemma continuousOn_G {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t => G x t) (Ici (0 : ℝ)) := by
  intro t₀ ht₀
  have hcont := continuousWithinAt_of_dominated
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun t s => H x t s) (bound := fun s => H x 0 s) (s := Ici (0 : ℝ)) (x₀ := t₀)
    (by
      filter_upwards [self_mem_nhdsWithin] with t _
      exact (continuousOn_H x t hx).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (H_nonneg hx hs)]
      unfold H
      have hexp : Real.exp (-t * s) ≤ Real.exp (-0 * s) :=
        Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp ht, mem_Ioi.mp hs])
      have hsin : 0 < Real.sin (Real.pi * x) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
      exact mul_le_mul_of_nonneg_right hexp
        (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs _).le hsin.le) (den_pos hx).le))
    (integrableOn_H hx le_rfl)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      unfold H
      exact ContinuousAt.continuousWithinAt (by fun_prop))
  exact hcont

lemma laplace_G {x p : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * G x t = (Real.pi / a) * (p ^ (x - 1) / (p ^ x + a)) := by
  have hprod_int : Integrable (Function.uncurry (fun t s : ℝ => Real.exp (-p * t) * H x t s))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry (fun t s : ℝ => Real.exp (-p * t) * H x t s))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hcont : ContinuousOn (fun z : ℝ × ℝ => Real.exp (-p * z.1) * H x z.1 z.2)
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
        refine ContinuousOn.mul (by fun_prop) ?_
        unfold H
        refine ContinuousOn.mul (by fun_prop) ?_
        refine ContinuousOn.div ?_
          ((continuousOn_den x).comp continuousOn_snd (fun z hz => hz.2))
          (fun z _ => (den_pos hx).ne')
        refine ContinuousOn.mul ?_ continuousOn_const
        exact ContinuousOn.rpow_const continuousOn_snd (fun z hz => Or.inl (ne_of_gt hz.2))
      rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (integrableOn_H hx (le_of_lt ht)).const_mul (Real.exp (-p * t))
    · have hdom : IntegrableOn (fun t : ℝ => Real.exp (-p * t) * G x 0) (Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (a := -p) (by linarith) (0 : ℝ)).mul_const (G x 0)
      refine hdom.mono' ?_ ?_
      · have hcontG : ContinuousOn (fun t : ℝ => ∫ s in Ioi (0 : ℝ), ‖Real.exp (-p * t) * H x t s‖) (Ici (0 : ℝ)) := by
          have heq : ∀ t ∈ Ici (0 : ℝ), (∫ s in Ioi (0 : ℝ), ‖Real.exp (-p * t) * H x t s‖) =
              Real.exp (-p * t) * G x t := by
            intro t _
            have h1 : ∀ s ∈ Ioi (0 : ℝ), ‖Real.exp (-p * t) * H x t s‖ = Real.exp (-p * t) * H x t s := by
              intro s hs; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (H_nonneg hx hs))]
            rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]; rfl
          exact ((continuousOn_G hx).mul (by fun_prop : ContinuousOn (fun t => Real.exp (-p * t)) (Ici 0)) |>.congr
            (fun t ht => by simp only [Pi.mul_apply]; rw [heq t ht, mul_comm]))
        exact (hcontG.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have h1 : ∫ s in Ioi (0 : ℝ), ‖Real.exp (-p * t) * H x t s‖ = Real.exp (-p * t) * G x t := by
          have hae : ∀ s ∈ Ioi (0 : ℝ), ‖Real.exp (-p * t) * H x t s‖ = Real.exp (-p * t) * H x t s := by
            intro s hs; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (H_nonneg hx hs))]
          rw [setIntegral_congr_fun measurableSet_Ioi hae, integral_const_mul]; rfl
        have hG_le : G x t ≤ G x 0 := by
          unfold G
          refine setIntegral_mono_on (integrableOn_H hx ht0.le) (integrableOn_H hx le_rfl) measurableSet_Ioi ?_
          intro s hs
          unfold H
          have hexp : Real.exp (-t * s) ≤ Real.exp (-0 * s) :=
            Real.exp_le_exp.mpr (by nlinarith [ht0, mem_Ioi.mp hs])
          have hsin : 0 < Real.sin (Real.pi * x) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
          exact mul_le_mul_of_nonneg_right hexp
            (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs _).le hsin.le) (den_pos hx).le)
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), h1]
        exact mul_le_mul_of_nonneg_left hG_le (Real.exp_pos _).le
  have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * G x t) =
      ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), Real.exp (-p * t) * H x t s := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    unfold G; rw [integral_const_mul]
  rw [h1, integral_integral_swap hprod_int]
  have hinner : ∀ s ∈ Ioi (0 : ℝ),
      (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * H x t s) =
      (p + s)⁻¹ * (s ^ (x - 1) * Real.sin (Real.pi * x) / den x s) := by
    intro s hs
    have hps : 0 < p + s := add_pos hp hs
    have hpt : ∀ t : ℝ, Real.exp (-p * t) * H x t s =
        Real.exp (-(p + s) * t) * (s ^ (x - 1) * Real.sin (Real.pi * x) / den x s) := by
      intro t; unfold H; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [hpt]
    rw [integral_mul_const]
    have hexp_int : ∫ t in Ioi (0 : ℝ), Real.exp (-(p + s) * t) = (p + s)⁻¹ := by
      have h := integral_exp_mul_Ioi (a := -(p + s)) (by linarith) (0 : ℝ)
      rw [h, mul_zero, Real.exp_zero]; field_simp [hps.ne']
    rw [hexp_int]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  exact stieltjes_integral hx hp

lemma laplace_E_ML {x p : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * E_ML x t = p ^ (x - 1) / (p ^ x + a) := by
  have hp0 : 0 < p := by linarith
  have hpx_ge : 1 ≤ p ^ x := Real.one_le_rpow hp hx.1.le
  have hpx_pos : 0 < p ^ x := by linarith
  have hterm_eq : ∀ n : ℕ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * ((-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1))) =
      ((-a) ^ n / Real.Gamma ((n : ℝ) * x + 1)) * ((1 / p) ^ ((n : ℝ) * x + 1) * Real.Gamma ((n : ℝ) * x + 1)) := by
    intro n
    have hnx : 0 < (n : ℝ) * x + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hx.1.le]
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        Real.exp (-p * t) * ((-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1)) =
        ((-a) ^ n / Real.Gamma ((n : ℝ) * x + 1)) * (t ^ (((n : ℝ) * x + 1) - 1) * Real.exp (-(p * t))) := by
      intro t ht
      have htx : (t ^ x) ^ n = t ^ (((n : ℝ) * x + 1) - 1) := by
        rw [add_sub_cancel_right, ← Real.rpow_natCast (t ^ x) n, ← Real.rpow_mul (le_of_lt ht), mul_comm]
      rw [mul_pow, htx]
      have : -p * t = -(p * t) := by ring
      rw [this]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hnx hp0]
  have hterm_norm : ∀ n : ℕ,
      (∫ t in Ioi (0 : ℝ), ‖Real.exp (-p * t) * ((-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1))‖) =
      (1 / p) * (a / p ^ x) ^ n := by
    intro n
    have hnx : 0 < (n : ℝ) * x + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hx.1.le]
    have hGpos : 0 < Real.Gamma ((n : ℝ) * x + 1) := Real.Gamma_pos_of_pos hnx
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ‖Real.exp (-p * t) * ((-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1))‖ =
        (a ^ n / Real.Gamma ((n : ℝ) * x + 1)) * (t ^ (((n : ℝ) * x + 1) - 1) * Real.exp (-(p * t))) := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hGpos,
        abs_pow, abs_mul, abs_neg, abs_of_pos a_pos, abs_of_pos (Real.rpow_pos_of_pos ht x), mul_pow]
      have htx : (t ^ x) ^ n = t ^ (((n : ℝ) * x + 1) - 1) := by
        rw [add_sub_cancel_right, ← Real.rpow_natCast (t ^ x) n, ← Real.rpow_mul (le_of_lt ht), mul_comm]
      rw [htx, show -p * t = -(p * t) by ring]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hnx hp0]
    have hcancel : a ^ n / Real.Gamma ((n : ℝ) * x + 1) * ((1 / p) ^ ((n : ℝ) * x + 1) * Real.Gamma ((n : ℝ) * x + 1)) =
        a ^ n * (1 / p) ^ ((n : ℝ) * x + 1) := by field_simp [hGpos.ne']
    rw [hcancel]
    have hp_pow : (1 / p) ^ ((n : ℝ) * x + 1) = (1 / p) * (1 / p ^ x) ^ n := by
      rw [Real.rpow_add (one_div_pos.mpr hp0), Real.rpow_one, mul_comm, one_div,
        Real.inv_rpow hp0.le, one_div, inv_pow, ← Real.rpow_natCast (p ^ x) n,
        ← Real.rpow_mul hp0.le, mul_comm x (n : ℝ)]
    rw [hp_pow, div_pow, div_pow, one_pow]; ring
  have hF_int : ∀ n : ℕ, IntegrableOn
      (fun t : ℝ => Real.exp (-p * t) * ((-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1))) (Ioi (0 : ℝ)) := by
    intro n
    have hGpos : 0 < Real.Gamma ((n : ℝ) * x + 1) :=
      Real.Gamma_pos_of_pos (by linarith [mul_nonneg (Nat.cast_nonneg n) hx.1.le])
    have hcont : ContinuousOn
        (fun t : ℝ => Real.exp (-p * t) * ((-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1))) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div ?_ continuousOn_const (fun _ _ => hGpos.ne'))
      refine ContinuousOn.pow (ContinuousOn.mul continuousOn_const ?_) n
      exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht))
    have hdom : IntegrableOn
        (fun t : ℝ => (2 * Real.exp (1 / 5) * (1 / 2 : ℝ) ^ n) * ((1 + t) * Real.exp (-(4 / 5 : ℝ) * t))) (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => (1 + t) * Real.exp (-(4 / 5 : ℝ) * t)) (Ioi (0 : ℝ)) := by
        have ha : IntegrableOn (fun t : ℝ => Real.exp (-(4 / 5 : ℝ) * t)) (Ioi (0 : ℝ)) :=
          integrableOn_exp_mul_Ioi (a := -(4 / 5 : ℝ)) (by norm_num) (0 : ℝ)
        have hb : IntegrableOn (fun t : ℝ => t * Real.exp (-(4 / 5 : ℝ) * t)) (Ioi (0 : ℝ)) := by
          have hc : IntegrableOn (fun t : ℝ => (5 / 2 : ℝ) * Real.exp (-(2 / 5 : ℝ) * t)) (Ioi (0 : ℝ)) :=
            (integrableOn_exp_mul_Ioi (a := -(2 / 5 : ℝ)) (by norm_num) (0 : ℝ)).const_mul (5 / 2)
          refine hc.mono' (by fun_prop : Continuous (fun t : ℝ => t * Real.exp (-(4 / 5 : ℝ) * t))).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := ht
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht0 (Real.exp_pos _))]
          have hlin : (2 / 5 : ℝ) * t ≤ Real.exp ((2 / 5 : ℝ) * t) := by
            linarith [Real.add_one_le_exp ((2 / 5 : ℝ) * t)]
          have hexp_eq : Real.exp (-(4 / 5 : ℝ) * t) = Real.exp (-(2 / 5 : ℝ) * t) * (Real.exp ((2 / 5 : ℝ) * t))⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          rw [hexp_eq]
          have hpos : 0 < Real.exp ((2 / 5 : ℝ) * t) := Real.exp_pos _
          calc t * (Real.exp (-(2 / 5 : ℝ) * t) * (Real.exp ((2 / 5 : ℝ) * t))⁻¹)
              = (t * (Real.exp ((2 / 5 : ℝ) * t))⁻¹) * Real.exp (-(2 / 5 : ℝ) * t) := by ring
            _ ≤ ((5 / 2 : ℝ) * Real.exp ((2 / 5 : ℝ) * t) * (Real.exp ((2 / 5 : ℝ) * t))⁻¹) *
                Real.exp (-(2 / 5 : ℝ) * t) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le))
                  (Real.exp_pos _).le
            _ = (5 / 2 : ℝ) * Real.exp (-(2 / 5 : ℝ) * t) := by field_simp [hpos.ne']
        have heq : (fun t : ℝ => (1 + t) * Real.exp (-(4 / 5 : ℝ) * t)) =
            (fun t : ℝ => Real.exp (-(4 / 5 : ℝ) * t) + t * Real.exp (-(4 / 5 : ℝ) * t)) := by
          ext t; ring
        rw [heq]; exact ha.add hb
      exact h1.const_mul _
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hbd := E_ML_term_bound hx (le_of_lt ht) n
    have hexp_le : Real.exp (-p * t) * Real.exp ((1 + t) / 5) ≤ Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp ht])
    calc Real.exp (-p * t) * ‖(-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1)‖
        ≤ Real.exp (-p * t) * (2 * (1 + t) * Real.exp ((1 + t) / 5) * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = (2 * (1 + t) * (1 / 2 : ℝ) ^ n) * (Real.exp (-p * t) * Real.exp ((1 + t) / 5)) := by ring
      _ ≤ (2 * (1 + t) * (1 / 2 : ℝ) ^ n) * (Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hexp_le (by have := mem_Ioi.mp ht; positivity)
      _ = (2 * Real.exp (1 / 5) * (1 / 2 : ℝ) ^ n) * ((1 + t) * Real.exp (-(4 / 5 : ℝ) * t)) := by ring
  have hsum_norm : Summable (fun n : ℕ =>
      ∫ t in Ioi (0 : ℝ), ‖Real.exp (-p * t) * ((-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1))‖) := by
    simp_rw [hterm_norm]
    have hratio : a / p ^ x < 1 := by
      rw [div_lt_one hpx_pos]; rw [a_eq]; linarith
    exact (summable_geometric_of_lt_one (div_nonneg a_pos.le hpx_pos.le) hratio).mul_left (1 / p)
  have htsum_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * E_ML x t) =
      ∫ t in Ioi (0 : ℝ), ∑' n : ℕ, Real.exp (-p * t) * ((-a * t ^ x) ^ n / Real.Gamma ((n : ℝ) * x + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    unfold E_ML; rw [tsum_mul_left]
  rw [htsum_eq, ← integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  simp_rw [hterm_eq]
  have hsimp_term : ∀ n : ℕ,
      (-a) ^ n / Real.Gamma ((n : ℝ) * x + 1) * ((1 / p) ^ ((n : ℝ) * x + 1) * Real.Gamma ((n : ℝ) * x + 1)) =
      (1 / p) * (-(a / p ^ x)) ^ n := by
    intro n
    have hGne : Real.Gamma ((n : ℝ) * x + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [mul_nonneg (Nat.cast_nonneg n) hx.1.le])).ne'
    have h1 : (-a) ^ n / Real.Gamma ((n : ℝ) * x + 1) *
        ((1 / p) ^ ((n : ℝ) * x + 1) * Real.Gamma ((n : ℝ) * x + 1)) =
        (-a) ^ n * (1 / p) ^ ((n : ℝ) * x + 1) := by field_simp [hGne]
    rw [h1]
    have hp_pow : (1 / p) ^ ((n : ℝ) * x + 1) = (1 / p) * (1 / p ^ x) ^ n := by
      rw [Real.rpow_add (one_div_pos.mpr hp0), Real.rpow_one, mul_comm, one_div,
        Real.inv_rpow hp0.le, one_div, inv_pow, ← Real.rpow_natCast (p ^ x) n,
        ← Real.rpow_mul hp0.le, mul_comm x (n : ℝ)]
    rw [hp_pow, show -(a / p ^ x) = (-a) * (1 / p ^ x) by ring, mul_pow]
    ring
  simp_rw [hsimp_term]
  rw [tsum_mul_left]
  have hlt1 : ‖-(a / p ^ x)‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (div_pos a_pos hpx_pos), div_lt_one hpx_pos, a_eq]
    linarith
  rw [tsum_geometric_of_norm_lt_one hlt1]
  have hpxa : p ^ x + a ≠ 0 := (add_pos hpx_pos a_pos).ne'
  have hpxm1 : p ^ (x - 1) = p ^ x / p := by
    rw [Real.rpow_sub hp0, Real.rpow_one]
  rw [hpxm1]
  field_simp [hp0.ne', hpx_pos.ne', hpxa]
  ring

/-- Weierstrass uniqueness on [0, 1]: a continuous function orthogonal to all monomials vanishes. -/
lemma eq_zero_of_integral_pow_mul_eq_zero {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Icc (0 : ℝ) 1))
    (horth : ∀ k : ℕ, ∫ u in Ioc (0 : ℝ) 1, u ^ k * Φ u = 0) :
    ∀ u ∈ Icc (0 : ℝ) 1, Φ u = 0 := by
  have hpoly : ∀ P : Polynomial ℝ, ∫ u in Ioc (0 : ℝ) 1, P.eval u * Φ u = 0 := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · intro p q hp hq
      have hp_int : IntegrableOn (fun u => p.eval u * Φ u) (Ioc (0 : ℝ) 1) :=
        ((p.continuous.continuousOn.mul hcont).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hq_int : IntegrableOn (fun u => q.eval u * Φ u) (Ioc (0 : ℝ) 1) :=
        ((q.continuous.continuousOn.mul hcont).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hrew : (fun u => (p + q).eval u * Φ u) = (fun u => p.eval u * Φ u + q.eval u * Φ u) := by
        ext u; simp [add_mul]
      rw [hrew, integral_add hp_int hq_int, hp, hq, add_zero]
    · intro k c
      have hrew : (fun u => (Polynomial.monomial k c).eval u * Φ u) = (fun u => c * (u ^ k * Φ u)) := by
        ext u; simp [Polynomial.eval_monomial]; ring
      rw [hrew, integral_const_mul, horth k, mul_zero]
  have hsq_zero : ∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2 := integral_nonneg (fun u => sq_nonneg (Φ u))
    have hle : ∀ ε : ℝ, 0 < ε → ∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2 ≤ ε * (∫ u in Ioc (0 : ℝ) 1, |Φ u|) := by
      intro ε hε
      obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 Φ hcont ε hε
      have hsub_eq : (∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2) =
          ∫ u in Ioc (0 : ℝ) 1, (Φ u - P.eval u) * Φ u := by
        have h1 : IntegrableOn (fun u => Φ u * Φ u) (Ioc (0 : ℝ) 1) :=
          ((hcont.mul hcont).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have h2 : IntegrableOn (fun u => P.eval u * Φ u) (Ioc (0 : ℝ) 1) :=
          ((P.continuous.continuousOn.mul hcont).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have hrew : (fun u => (Φ u - P.eval u) * Φ u) = (fun u => Φ u * Φ u - P.eval u * Φ u) := by
          ext u; ring
        rw [hrew, integral_sub h1 h2, hpoly P, sub_zero]
        simp_rw [sq]
      rw [hsub_eq, ← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
      · exact (((hcont.sub P.continuous.continuousOn).mul hcont).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · exact ((hcont.abs.const_mul ε).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · intro u hu
        have hu' : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
        have h1 : |Φ u - P.eval u| < ε := by rw [abs_sub_comm]; exact hP u hu'
        calc (Φ u - P.eval u) * Φ u ≤ |(Φ u - P.eval u) * Φ u| := le_abs_self _
          _ = |Φ u - P.eval u| * |Φ u| := abs_mul _ _
          _ ≤ ε * |Φ u| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
    by_contra hne
    have hpos : 0 < ∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2 := lt_of_le_of_ne hnn (Ne.symm hne)
    set M := ∫ u in Ioc (0 : ℝ) 1, |Φ u|
    have hM_nn : 0 ≤ M := integral_nonneg (fun u => abs_nonneg (Φ u))
    have hε : 0 < (∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2) / (2 * (M + 1)) := by positivity
    have hbound := hle _ hε
    have hcontra : ((∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2) / (2 * (M + 1))) * M <
        ∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2 := by
      have hM_lt : M / (2 * (M + 1)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      calc ((∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2) / (2 * (M + 1))) * M
          = (∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2) * (M / (2 * (M + 1))) := by ring
        _ < (∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2) * 1 := mul_lt_mul_of_pos_left hM_lt hpos
        _ = ∫ u in Ioc (0 : ℝ) 1, Φ u ^ 2 := mul_one _
    linarith
  have hzero_oo : ∀ u ∈ Ioo (0 : ℝ) 1, Φ u = 0 := by
    intro u hu
    by_contra hne
    have hsq_pos : 0 < Φ u ^ 2 := sq_pos_of_ne_zero hne
    have hcont_sq : ContinuousOn (fun v => Φ v ^ 2) (Icc (0 : ℝ) 1) := hcont.pow 2
    have hca : ContinuousAt (fun v => Φ v ^ 2) u :=
      hcont_sq.continuousAt (Icc_mem_nhds hu.1 hu.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hca (Φ u ^ 2 / 2) (half_pos hsq_pos)
    set δ' := min (δ / 2) (min (u / 2) ((1 - u) / 2))
    have hδ' : 0 < δ' := lt_min (half_pos hδ) (lt_min (half_pos hu.1) (half_pos (sub_pos.mpr hu.2)))
    have hsub : Ioc (u - δ') (u + δ') ⊆ Ioc (0 : ℝ) 1 := by
      intro v hv
      have h1 : δ' ≤ u / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ' ≤ (1 - u) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hlb : ∀ v ∈ Ioc (u - δ') (u + δ'), Φ u ^ 2 / 2 ≤ Φ v ^ 2 := by
      intro v hv
      have hdist : dist v u < δ := by
        rw [Real.dist_eq, abs_lt]
        have h3 : δ' ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hv.1, hv.2]
      have h4 := hball hdist
      rw [Real.dist_eq, abs_lt] at h4
      linarith
    have hint_ge : (∫ v in Ioc (u - δ') (u + δ'), Φ u ^ 2 / 2) ≤ ∫ v in Ioc (0 : ℝ) 1, Φ v ^ 2 := by
      calc (∫ v in Ioc (u - δ') (u + δ'), Φ u ^ 2 / 2)
          ≤ ∫ v in Ioc (u - δ') (u + δ'), Φ v ^ 2 :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              ((hcont_sq.integrableOn_Icc).mono_set (hsub.trans Ioc_subset_Icc_self))
              measurableSet_Ioc hlb
        _ ≤ ∫ v in Ioc (0 : ℝ) 1, Φ v ^ 2 :=
            setIntegral_mono_set ((hcont_sq.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
              (ae_of_all _ (fun v => sq_nonneg (Φ v))) (Eventually.of_forall hsub)
    have hconst_int : ∫ v in Ioc (u - δ') (u + δ'), Φ u ^ 2 / 2 = (2 * δ') * (Φ u ^ 2 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
    rw [hconst_int, hsq_zero] at hint_ge
    nlinarith
  -- Extend from Ioo 0 1 to Icc 0 1 by continuity
  intro u hu
  have hmem : u ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact hu
  have hlim_zero : Tendsto Φ (𝓝[Ioo (0 : ℝ) 1] u) (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv; exact (hzero_oo v hv).symm)
  have hlim_val : Tendsto Φ (𝓝[Ioo (0 : ℝ) 1] u) (𝓝 (Φ u)) :=
    (hcont u hu).mono_left (nhdsWithin_mono u Ioo_subset_Icc_self)
  have : (𝓝[Ioo (0 : ℝ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact tendsto_nhds_unique hlim_val hlim_zero

lemma G_eq_pi_div_a_mul_E_ML {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    G x t = (Real.pi / a) * E_ML x t := by
  set ψ : ℝ → ℝ := fun τ => Real.exp (-τ) * (G x τ - (Real.pi / a) * E_ML x τ)
  set Φ : ℝ → ℝ := fun u => if 0 < u then ψ (-Real.log u) else 0
  have hψ_tendsto : Tendsto ψ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M := |G x 0| + (Real.pi / a) * (4 * Real.exp (1 / 5))
    have hlim0 : Tendsto (fun τ : ℝ => M * ((1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ => Real.exp (-(4 / 5 : ℝ) * τ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      have h2 : Tendsto (fun τ : ℝ => τ * Real.exp (-(4 / 5 : ℝ) * τ)) atTop (𝓝 0) := by
        have ht0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := ht0.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 5))
        have hscaled := hcomp.const_mul (5 / 4 : ℝ)
        dsimp only [Function.comp_def, id_eq] at hscaled
        have heq : (fun τ : ℝ => (5 / 4 : ℝ) * (((4 / 5 : ℝ) * τ) ^ 1 * Real.exp (-((4 / 5 : ℝ) * τ)))) =
            (fun τ : ℝ => τ * Real.exp (-(4 / 5 : ℝ) * τ)) := by
          ext τ; rw [pow_one, show -((4 / 5 : ℝ) * τ) = -(4 / 5 : ℝ) * τ by ring]; ring
        rw [heq, mul_zero] at hscaled
        exact hscaled
      have h3 := (h1.add h2).const_mul M
      have heq : (fun τ : ℝ => M * (Real.exp (-(4 / 5 : ℝ) * τ) + τ * Real.exp (-(4 / 5 : ℝ) * τ))) =
          (fun τ : ℝ => M * ((1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ))) := by ext τ; ring
      rw [heq, add_zero, mul_zero] at h3
      exact h3
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    have hG_nn : 0 ≤ G x τ := setIntegral_nonneg measurableSet_Ioi (fun s hs => H_nonneg hx hs)
    have hG_le : G x τ ≤ G x 0 := by
      unfold G
      refine setIntegral_mono_on (integrableOn_H hx hτ) (integrableOn_H hx le_rfl) measurableSet_Ioi ?_
      intro s hs
      unfold H
      have hexp : Real.exp (-τ * s) ≤ Real.exp (-0 * s) :=
        Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs])
      have hsin : 0 < Real.sin (Real.pi * x) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
      exact mul_le_mul_of_nonneg_right hexp
        (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs _).le hsin.le) (den_pos hx).le)
    have hG_abs : |G x τ| ≤ |G x 0| := by
      rw [abs_of_nonneg hG_nn]
      exact hG_le.trans (le_abs_self _)
    have hE_abs := abs_E_ML_le hx hτ
    have hexp_le : Real.exp (-τ) ≤ (1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ) := by
      have h1 : Real.exp (-τ) ≤ Real.exp (-(4 / 5 : ℝ) * τ) := Real.exp_le_exp.mpr (by linarith)
      exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
    have hexp_prod : Real.exp (-τ) * Real.exp ((1 + τ) / 5) = Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * τ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    unfold ψ
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : |G x τ - Real.pi / a * E_ML x τ| ≤ |G x 0| + (Real.pi / a) * (4 * (1 + τ) * Real.exp ((1 + τ) / 5)) := by
      calc |G x τ - Real.pi / a * E_ML x τ|
          ≤ |G x τ| + |Real.pi / a * E_ML x τ| := abs_sub _ _
        _ = |G x τ| + (Real.pi / a) * |E_ML x τ| := by
            rw [abs_mul, abs_of_pos (div_pos Real.pi_pos a_pos)]
        _ ≤ |G x 0| + (Real.pi / a) * (4 * (1 + τ) * Real.exp ((1 + τ) / 5)) :=
            add_le_add hG_abs (mul_le_mul_of_nonneg_left hE_abs (div_pos Real.pi_pos a_pos).le)
    calc Real.exp (-τ) * |G x τ - Real.pi / a * E_ML x τ|
        ≤ Real.exp (-τ) * (|G x 0| + (Real.pi / a) * (4 * (1 + τ) * Real.exp ((1 + τ) / 5))) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = |G x 0| * Real.exp (-τ) + (Real.pi / a) * (4 * (1 + τ)) * (Real.exp (-τ) * Real.exp ((1 + τ) / 5)) := by ring
      _ = |G x 0| * Real.exp (-τ) + (Real.pi / a) * (4 * Real.exp (1 / 5)) * ((1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ)) := by
          rw [hexp_prod]; ring
      _ ≤ |G x 0| * ((1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ)) +
            (Real.pi / a) * (4 * Real.exp (1 / 5)) * ((1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)) le_rfl
      _ = M * ((1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ)) := by ring
  have hψ_cont : ContinuousOn ψ (Ici (0 : ℝ)) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact (continuousOn_G hx).sub (continuousOn_const.mul (continuousOn_E_ML hx))
  have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) 1) := by
    intro u hu
    by_cases hu0 : 0 < u
    · have hlog_nn : 0 ≤ -Real.log u := by
        have := Real.log_nonpos hu0.le hu.2; linarith
      have hcomp : ContinuousWithinAt (fun v : ℝ => ψ (-Real.log v)) (Icc (0 : ℝ) 1) u := by
        refine ContinuousWithinAt.comp (f := fun v : ℝ => -Real.log v) (g := ψ)
          (hψ_cont (-Real.log u) hlog_nn) ?_ ?_
        · exact ((Real.continuousAt_log hu0.ne').neg).continuousWithinAt
        · intro v hv
          by_cases hv0 : 0 < v
          · have := Real.log_nonpos hv0.le hv.2; exact show 0 ≤ -Real.log v by linarith
          · have hv_eq : v = 0 := le_antisymm (not_lt.mp hv0) hv.1
            simp [hv_eq]
      have hev : Φ =ᶠ[𝓝[Icc (0 : ℝ) 1] u] (fun v : ℝ => ψ (-Real.log v)) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu0)] with v hv
        exact if_pos hv
      exact hcomp.congr_of_eventuallyEq hev (if_pos hu0)
    · have hu_eq : u = 0 := le_antisymm (not_lt.mp hu0) hu.1
      subst hu_eq
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hψ_tendsto ε hε
      refine ⟨Real.exp (-max R 1), Real.exp_pos _, fun v hv hdist => ?_⟩
      have hΦ0 : Φ 0 = 0 := if_neg (lt_irrefl 0)
      rw [hΦ0]
      by_cases hv0 : 0 < v
      · rw [show Φ v = ψ (-Real.log v) from if_pos hv0]
        have hv_lt : v < Real.exp (-max R 1) := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hv0] at hdist
          exact hdist
        have hlog_lt : Real.log v < -max R 1 := by
          have := Real.log_lt_log hv0 hv_lt
          rwa [Real.log_exp] at this
        exact hR (-Real.log v) (le_trans (le_max_left R 1) (by linarith))
      · have hv_eq : v = 0 := le_antisymm (not_lt.mp hv0) hv.1
        rw [hv_eq, hΦ0, dist_self]; exact hε
  have horth : ∀ k : ℕ, ∫ u in Ioc (0 : ℝ) 1, u ^ k * Φ u = 0 := by
    intro k
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have himg : (fun τ : ℝ => Real.exp (-τ)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext u
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hτ])⟩
      · intro hu
        refine ⟨-Real.log u, ?_, ?_⟩
        · exact show 0 < -Real.log u by linarith [Real.log_neg hu.1 hu.2]
        · dsimp only; rw [neg_neg, Real.exp_log hu.1]
    rw [← himg]
    have hderiv : ∀ τ ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-τ)) (Ioi (0 : ℝ)) τ := by
      intro τ _
      have h1 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (Real.exp (-τ) * (-1)) τ :=
        (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_id τ).neg
      simpa using h1.hasDerivWithinAt
    have hinj : Set.InjOn (fun τ : ℝ => Real.exp (-τ)) (Ioi (0 : ℝ)) :=
      (Real.exp_injective.comp neg_injective).injOn
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    set p : ℝ := (k : ℝ) + 2
    have hp1 : 1 ≤ p := by simp only [p]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrew : ∀ τ ∈ Ioi (0 : ℝ),
        |-Real.exp (-τ)| • (Real.exp (-τ) ^ k * Φ (Real.exp (-τ))) =
        Real.exp (-p * τ) * G x τ - (Real.pi / a) * (Real.exp (-p * τ) * E_ML x τ) := by
      intro τ _
      rw [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        show Φ (Real.exp (-τ)) = ψ (-Real.log (Real.exp (-τ))) from if_pos (Real.exp_pos _),
        Real.log_exp, neg_neg]
      unfold ψ
      rw [← Real.exp_nat_mul]
      have hexp : Real.exp (-τ) * (Real.exp ((k : ℝ) * -τ) * Real.exp (-τ)) = Real.exp (-p * τ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [p]; ring
      calc Real.exp (-τ) * (Real.exp ((k : ℝ) * -τ) * (Real.exp (-τ) * (G x τ - Real.pi / a * E_ML x τ)))
          = (Real.exp (-τ) * (Real.exp ((k : ℝ) * -τ) * Real.exp (-τ))) * (G x τ - Real.pi / a * E_ML x τ) := by ring
        _ = Real.exp (-p * τ) * (G x τ - Real.pi / a * E_ML x τ) := by rw [hexp]
        _ = Real.exp (-p * τ) * G x τ - (Real.pi / a) * (Real.exp (-p * τ) * E_ML x τ) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew]
    have hint_G : IntegrableOn (fun τ : ℝ => Real.exp (-p * τ) * G x τ) (Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun τ : ℝ => |G x 0| * Real.exp (-p * τ)) (Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (a := -p) (by linarith) (0 : ℝ)).const_mul |G x 0|
      have hcont : ContinuousOn (fun τ : ℝ => Real.exp (-p * τ) * G x τ) (Ioi (0 : ℝ)) :=
        (by fun_prop : Continuous (fun τ : ℝ => Real.exp (-p * τ))).continuousOn.mul
          ((continuousOn_G hx).mono Ioi_subset_Ici_self)
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 ≤ τ := le_of_lt hτ
      have hG_nn : 0 ≤ G x τ := setIntegral_nonneg measurableSet_Ioi (fun s hs => H_nonneg hx hs)
      have hG_le : G x τ ≤ G x 0 := by
        unfold G
        refine setIntegral_mono_on (integrableOn_H hx hτ0) (integrableOn_H hx le_rfl) measurableSet_Ioi ?_
        intro s hs
        unfold H
        have hsin : 0 < Real.sin (Real.pi * x) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs]))
          (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs _).le hsin.le) (den_pos hx).le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hG_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hG_le.trans (le_abs_self _)) (Real.exp_pos _).le
    have hint_E : IntegrableOn (fun τ : ℝ => Real.exp (-p * τ) * E_ML x τ) (Ioi (0 : ℝ)) := by
      have hdom1 : IntegrableOn (fun τ : ℝ => Real.exp (-(4 / 5 : ℝ) * τ)) (Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (a := -(4 / 5 : ℝ)) (by norm_num) (0 : ℝ)
      have hdom2 : IntegrableOn (fun τ : ℝ => τ * Real.exp (-(4 / 5 : ℝ) * τ)) (Ioi (0 : ℝ)) := by
        have hc : IntegrableOn (fun τ : ℝ => (5 / 2 : ℝ) * Real.exp (-(2 / 5 : ℝ) * τ)) (Ioi (0 : ℝ)) :=
          (integrableOn_exp_mul_Ioi (a := -(2 / 5 : ℝ)) (by norm_num) (0 : ℝ)).const_mul (5 / 2)
        refine hc.mono' (by fun_prop : Continuous (fun τ : ℝ => τ * Real.exp (-(4 / 5 : ℝ) * τ))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        have hτ0 : 0 < τ := hτ
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos hτ0 (Real.exp_pos _))]
        have hlin : (2 / 5 : ℝ) * τ ≤ Real.exp ((2 / 5 : ℝ) * τ) := by
          linarith [Real.add_one_le_exp ((2 / 5 : ℝ) * τ)]
        have hexp_eq : Real.exp (-(4 / 5 : ℝ) * τ) = Real.exp (-(2 / 5 : ℝ) * τ) * (Real.exp ((2 / 5 : ℝ) * τ))⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        rw [hexp_eq]
        have hpos : 0 < Real.exp ((2 / 5 : ℝ) * τ) := Real.exp_pos _
        calc τ * (Real.exp (-(2 / 5 : ℝ) * τ) * (Real.exp ((2 / 5 : ℝ) * τ))⁻¹)
            = (τ * (Real.exp ((2 / 5 : ℝ) * τ))⁻¹) * Real.exp (-(2 / 5 : ℝ) * τ) := by ring
          _ ≤ ((5 / 2 : ℝ) * Real.exp ((2 / 5 : ℝ) * τ) * (Real.exp ((2 / 5 : ℝ) * τ))⁻¹) *
              Real.exp (-(2 / 5 : ℝ) * τ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le))
                (Real.exp_pos _).le
          _ = (5 / 2 : ℝ) * Real.exp (-(2 / 5 : ℝ) * τ) := by field_simp [hpos.ne']
      have hdom : IntegrableOn (fun τ : ℝ => (4 * Real.exp (1 / 5)) * ((1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ))) (Ioi (0 : ℝ)) := by
        have h12 : IntegrableOn (fun τ : ℝ => (1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ)) (Ioi (0 : ℝ)) := by
          have heq : (fun τ : ℝ => (1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ)) =
              (fun τ : ℝ => Real.exp (-(4 / 5 : ℝ) * τ) + τ * Real.exp (-(4 / 5 : ℝ) * τ)) := by
            ext τ; ring
          rw [heq]; exact hdom1.add hdom2
        exact h12.const_mul _
      have hcont : ContinuousOn (fun τ : ℝ => Real.exp (-p * τ) * E_ML x τ) (Ioi (0 : ℝ)) :=
        (by fun_prop : Continuous (fun τ : ℝ => Real.exp (-p * τ))).continuousOn.mul
          ((continuousOn_E_ML hx).mono Ioi_subset_Ici_self)
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 ≤ τ := le_of_lt hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hE := abs_E_ML_le hx hτ0
      have hexp_le : Real.exp (-p * τ) * Real.exp ((1 + τ) / 5) ≤ Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * τ) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (-p * τ) * |E_ML x τ|
          ≤ Real.exp (-p * τ) * (4 * (1 + τ) * Real.exp ((1 + τ) / 5)) :=
            mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
        _ = (4 * (1 + τ)) * (Real.exp (-p * τ) * Real.exp ((1 + τ) / 5)) := by ring
        _ ≤ (4 * (1 + τ)) * (Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * τ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (4 * Real.exp (1 / 5)) * ((1 + τ) * Real.exp (-(4 / 5 : ℝ) * τ)) := by ring
    rw [integral_sub hint_G (hint_E.const_mul (Real.pi / a)), integral_const_mul,
      laplace_G hx (by linarith : 0 < p), laplace_E_ML hx hp1, sub_self]
  have hzero := eq_zero_of_integral_pow_mul_eq_zero hΦ_cont horth
  have hu_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hval := hzero (Real.exp (-t)) hu_mem
  rw [show Φ (Real.exp (-t)) = ψ (-Real.log (Real.exp (-t))) from if_pos (Real.exp_pos _),
    Real.log_exp, neg_neg] at hval
  have hmul : G x t - Real.pi / a * E_ML x t = 0 := by
    have := mul_eq_zero.mp hval
    rcases this with h1 | h2
    · exact absurd h1 (Real.exp_pos _).ne'
    · exact h2
  linarith

/-! ### Section 4: Digamma, trigamma, tetragamma, and derivatives of F_ML -/

noncomputable def ψ (t : ℝ) : ℝ := deriv (Real.log ∘ Real.Gamma) t

noncomputable def ψ₁ (t : ℝ) : ℝ := ∑' k : ℕ, 1 / (t + (k : ℝ)) ^ 2

noncomputable def ψ₂ (t : ℝ) : ℝ := -2 * ∑' k : ℕ, 1 / (t + (k : ℝ)) ^ 3

lemma hasDerivAt_log_Gamma {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Real.log ∘ Real.Gamma) (ψ t) t := by
  have hdiffG : DifferentiableAt ℝ Real.Gamma t :=
    Real.differentiableAt_Gamma (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hdiff : DifferentiableAt ℝ (Real.log ∘ Real.Gamma) t :=
    (Real.differentiableAt_log (Real.Gamma_pos_of_pos ht).ne').comp t hdiffG
  exact hdiff.hasDerivAt

lemma ψ_mono : MonotoneOn ψ (Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  by_cases heq : s = t
  · rw [heq]
  · have hlt : s < t := lt_of_le_of_ne hst heq
    have h1 := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt hs ht hlt (hasDerivAt_log_Gamma hs)
    have h2 := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt hs ht hlt (hasDerivAt_log_Gamma ht)
    exact h1.trans h2

lemma ψ_add_one {t : ℝ} (ht : 0 < t) : ψ (t + 1) = ψ t + t⁻¹ := by
  have hL : HasDerivAt (fun s : ℝ => (Real.log ∘ Real.Gamma) (s + 1)) (ψ (t + 1)) t := by
    have h1 := (hasDerivAt_log_Gamma (by linarith : 0 < t + 1)).comp t ((hasDerivAt_id t).add_const (1 : ℝ))
    simpa [Function.comp_def] using h1
  have hR : HasDerivAt (fun s : ℝ => Real.log s + (Real.log ∘ Real.Gamma) s) (t⁻¹ + ψ t) t :=
    (Real.hasDerivAt_log ht.ne').add (hasDerivAt_log_Gamma ht)
  have hev : (fun s : ℝ => (Real.log ∘ Real.Gamma) (s + 1)) =ᶠ[𝓝 t]
      (fun s : ℝ => Real.log s + (Real.log ∘ Real.Gamma) s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs0 : (0 : ℝ) < s := hs
    simp only [Function.comp_apply]
    rw [Real.Gamma_add_one hs0.ne', Real.log_mul hs0.ne' (Real.Gamma_pos_of_pos hs0).ne']
  have huniq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  linarith

lemma ψ_add_nat {t : ℝ} (ht : 0 < t) : ∀ N : ℕ,
    ψ (t + (N : ℝ)) = ψ t + ∑ k ∈ Finset.range N, (t + (k : ℝ))⁻¹
  | 0 => by simp
  | N + 1 => by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
        ψ_add_one (by linarith [Nat.cast_nonneg (α := ℝ) N]),
        ψ_add_nat ht N, Finset.sum_range_succ]
      ring

lemma ψ_nat_add_one (N : ℕ) :
    ψ ((N : ℝ) + 1) = -Real.eulerMascheroniConstant + (harmonic N : ℝ) := by
  have hG : HasDerivAt Real.Gamma ((Nat.factorial N : ℝ) * (-Real.eulerMascheroniConstant + (harmonic N : ℝ)))
      ((N : ℝ) + 1) := Real.hasDerivAt_Gamma_nat N
  have hpos : (0 : ℝ) < Real.Gamma ((N : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlog : HasDerivAt (Real.log ∘ Real.Gamma)
      (((Nat.factorial N : ℝ) * (-Real.eulerMascheroniConstant + (harmonic N : ℝ))) /
        Real.Gamma ((N : ℝ) + 1)) ((N : ℝ) + 1) := by
    simpa [Function.comp_def] using hG.log hpos.ne'
  have hfact_eq : Real.Gamma ((N : ℝ) + 1) = (Nat.factorial N : ℝ) := Real.Gamma_nat_eq_factorial N
  have hfact_ne : (Nat.factorial N : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have huniq := (hasDerivAt_log_Gamma (by linarith [Nat.cast_nonneg (α := ℝ) N])).unique hlog
  rw [huniq, hfact_eq, mul_div_cancel_left₀ _ hfact_ne]

lemma harmonic_cast_eq_sum : ∀ N : ℕ,
    (harmonic N : ℝ) = ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)
  | 0 => by simp [harmonic_zero]
  | N + 1 => by
      rw [harmonic_succ, Rat.cast_add, harmonic_cast_eq_sum N, Finset.sum_range_succ]
      push_cast
      rw [one_div]

lemma summable_inv_add_sq {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => 1 / (t + (k : ℝ)) ^ 2) := by
  have hp : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ)) ^ 2) := by
    simp only [one_div]
    exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((hp.mul_left 1).add (summable_of_ne_finset_zero (s := {0}) (fun k hk => by
      simp at hk; exact if_neg hk))) (f := fun k : ℕ =>
      (1 : ℝ) * (1 / (k : ℝ) ^ 2) + if k = 0 then 1 / t ^ 2 else 0)
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, add_zero, one_mul]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    exact one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (by nlinarith)

lemma summable_inv_add_cube {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => 1 / (t + (k : ℝ)) ^ 3) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_inv_add_sq ht).mul_left (1 / t))
  have htk : t ≤ t + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have htk0 : 0 < t + (k : ℝ) := by linarith
  calc 1 / (t + (k : ℝ)) ^ 3
      = (1 / (t + (k : ℝ))) * (1 / (t + (k : ℝ)) ^ 2) := by
          rw [one_div, one_div, one_div, ← mul_inv, ← pow_succ']
    _ ≤ (1 / t) * (1 / (t + (k : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ht htk) (by positivity)

lemma summable_ψ_term {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (t + (k : ℝ))) := by
  have hmin : 0 < min (1 : ℝ) t := lt_min zero_lt_one ht
  refine Summable.of_norm_bounded ((summable_inv_add_sq hmin).mul_left |t - 1|) (fun k => ?_)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have htk : (0 : ℝ) < t + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiff : 1 / ((k : ℝ) + 1) - 1 / (t + (k : ℝ)) = (t - 1) / (((k : ℝ) + 1) * (t + (k : ℝ))) := by
    field_simp [hk1.ne', htk.ne']; ring
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hk1 htk)]
  have hm1 : min (1 : ℝ) t + (k : ℝ) ≤ (k : ℝ) + 1 := by linarith [min_le_left (1 : ℝ) t]
  have hm2 : min (1 : ℝ) t + (k : ℝ) ≤ t + (k : ℝ) := by linarith [min_le_right (1 : ℝ) t]
  have hm0 : 0 < min (1 : ℝ) t + (k : ℝ) := by linarith [hmin, Nat.cast_nonneg (α := ℝ) k]
  have hsq : (min (1 : ℝ) t + (k : ℝ)) ^ 2 ≤ ((k : ℝ) + 1) * (t + (k : ℝ)) := by nlinarith
  calc |t - 1| / (((k : ℝ) + 1) * (t + (k : ℝ)))
      = |t - 1| * (1 / (((k : ℝ) + 1) * (t + (k : ℝ)))) := by ring
    _ ≤ |t - 1| * (1 / (min (1 : ℝ) t + (k : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sq_pos_of_pos hm0) hsq) (abs_nonneg _)

lemma hasSum_ψ_add_γ {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (t + (k : ℝ))) (ψ t + Real.eulerMascheroniConstant) := by
  have hsum := summable_ψ_term ht
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / (t + (k : ℝ))) =
      (ψ t + Real.eulerMascheroniConstant) - (ψ (t + (N : ℝ)) - ψ ((N : ℝ) + 1)) := by
    intro N
    rw [Finset.sum_sub_distrib, ← harmonic_cast_eq_sum N]
    have h1 := ψ_add_nat ht N
    have h2 := ψ_nat_add_one N
    have h3 : ∑ k ∈ Finset.range N, 1 / (t + (k : ℝ)) = ∑ k ∈ Finset.range N, (t + (k : ℝ))⁻¹ := by
      simp_rw [one_div]
    rw [h3]; linarith
  have hdiff_lim : Tendsto (fun N : ℕ => ψ (t + (N : ℝ)) - ψ ((N : ℝ) + 1)) atTop (𝓝 0) := by
    set m : ℕ := ⌈t⌉₊ + 1
    have htm : t ≤ (m : ℝ) := by
      have := Nat.le_ceil t
      simp only [m]; push_cast; linarith
    have hm1 : 1 ≤ m := by omega
    have hlow : Tendsto (fun N : ℕ => -((N : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using h1.neg
    have hhigh : Tendsto (fun N : ℕ => (m : ℝ) * ((N : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using h1.const_mul (m : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hle : ψ (N : ℝ) ≤ ψ (t + (N : ℝ)) :=
        ψ_mono (show (0 : ℝ) < (N : ℝ) from hNpos) (show (0 : ℝ) < t + (N : ℝ) by linarith) (by linarith)
      have hrec := ψ_add_one hNpos
      linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hle : ψ (t + (N : ℝ)) ≤ ψ (((N : ℝ) + 1) + ((m - 1 : ℕ) : ℝ)) := by
        refine ψ_mono (show (0 : ℝ) < t + (N : ℝ) by linarith)
          (show (0 : ℝ) < ((N : ℝ) + 1) + ((m - 1 : ℕ) : ℝ) by positivity) ?_
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm1, Nat.cast_one]
        linarith
      have hrec := ψ_add_nat (by linarith : (0 : ℝ) < (N : ℝ) + 1) (m - 1)
      have hsum_le : ∑ k ∈ Finset.range (m - 1), (((N : ℝ) + 1) + (k : ℝ))⁻¹ ≤ (m : ℝ) * (N : ℝ)⁻¹ := by
        calc ∑ k ∈ Finset.range (m - 1), (((N : ℝ) + 1) + (k : ℝ))⁻¹
            ≤ ∑ _k ∈ Finset.range (m - 1), (N : ℝ)⁻¹ := by
              refine Finset.sum_le_sum (fun k _ => inv_anti₀ hNpos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          _ = ((m - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ := by simp
          _ ≤ (m : ℝ) * (N : ℝ)⁻¹ := by
              have hcast : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
              exact mul_le_mul_of_nonneg_right hcast (inv_nonneg.mpr hNpos.le)
      linarith
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / (t + (k : ℝ))))
      atTop (𝓝 (ψ t + Real.eulerMascheroniConstant)) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub hdiff_lim
  have heq : (∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / (t + (k : ℝ)))) = ψ t + Real.eulerMascheroniConstant :=
    tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend
  rw [← heq]
  exact hsum.hasSum

lemma ψ_eq_tsum {t : ℝ} (ht : 0 < t) :
    ψ t = -Real.eulerMascheroniConstant + ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / (t + (k : ℝ))) := by
  have := (hasSum_ψ_add_γ ht).tsum_eq
  linarith

lemma hasDerivAt_ψ {t : ℝ} (ht : 0 < t) : HasDerivAt ψ (ψ₁ t) t := by
  have hopen : IsOpen (Ioi (t / 2)) := isOpen_Ioi
  have hpre : IsPreconnected (Ioi (t / 2)) := (convex_Ioi (t / 2)).isPreconnected
  have hmem : t ∈ Ioi (t / 2) := by show t / 2 < t; linarith
  have hu : Summable (fun k : ℕ => 1 / (t / 2 + (k : ℝ)) ^ 2) := summable_inv_add_sq (half_pos ht)
  have htsum_deriv : HasDerivAt (fun s : ℝ => ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / (s + (k : ℝ))))
      (∑' k : ℕ, 1 / (t + (k : ℝ)) ^ 2) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ) (s : ℝ) => 1 / ((k : ℝ) + 1) - 1 / (s + (k : ℝ)))
      (g' := fun (k : ℕ) (s : ℝ) => 1 / (s + (k : ℝ)) ^ 2)
      hu hopen hpre (fun k s hs => ?_) (fun k s hs => ?_) hmem (summable_ψ_term ht) hmem
    · have hsk : (0 : ℝ) < s + (k : ℝ) := by linarith [mem_Ioi.mp hs, Nat.cast_nonneg (α := ℝ) k]
      have h1 : HasDerivAt (fun y : ℝ => 1 / (y + (k : ℝ))) (-(1 / (s + (k : ℝ)) ^ 2)) s := by
        have hi : HasDerivAt (fun y : ℝ => (y + (k : ℝ))⁻¹) (-1 / (s + (k : ℝ)) ^ 2) s :=
          ((hasDerivAt_id s).add_const (k : ℝ)).inv hsk.ne'
        have hfun : (fun y : ℝ => (y + (k : ℝ))⁻¹) = (fun y : ℝ => 1 / (y + (k : ℝ))) := by
          ext y; rw [one_div]
        rw [hfun] at hi
        exact hi.congr_deriv (by ring)
      exact (h1.const_sub (1 / ((k : ℝ) + 1))).congr_deriv (by ring)
    · have hs0 : t / 2 < s := hs
      have hsk0 : 0 < t / 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hsk0) (by nlinarith)
  have hadd : HasDerivAt (fun s : ℝ => -Real.eulerMascheroniConstant +
      ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / (s + (k : ℝ)))) (ψ₁ t) t := by
    exact (htsum_deriv.const_add (-Real.eulerMascheroniConstant))
  have hev : ψ =ᶠ[𝓝 t] (fun s : ℝ => -Real.eulerMascheroniConstant +
      ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / (s + (k : ℝ)))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ψ_eq_tsum hs
  exact hadd.congr_of_eventuallyEq hev

lemma hasDerivAt_ψ₁ {t : ℝ} (ht : 0 < t) : HasDerivAt ψ₁ (ψ₂ t) t := by
  have hopen : IsOpen (Ioi (t / 2)) := isOpen_Ioi
  have hpre : IsPreconnected (Ioi (t / 2)) := (convex_Ioi (t / 2)).isPreconnected
  have hmem : t ∈ Ioi (t / 2) := by show t / 2 < t; linarith
  have hu : Summable (fun k : ℕ => 2 * (1 / (t / 2 + (k : ℝ)) ^ 3)) :=
    (summable_inv_add_cube (half_pos ht)).mul_left 2
  have hderiv : HasDerivAt (fun s : ℝ => ∑' k : ℕ, 1 / (s + (k : ℝ)) ^ 2)
      (∑' k : ℕ, (-2) * (1 / (t + (k : ℝ)) ^ 3)) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ) (s : ℝ) => 1 / (s + (k : ℝ)) ^ 2)
      (g' := fun (k : ℕ) (s : ℝ) => (-2) * (1 / (s + (k : ℝ)) ^ 3))
      hu hopen hpre (fun k s hs => ?_) (fun k s hs => ?_) hmem (summable_inv_add_sq ht) hmem
    · have hsk : (0 : ℝ) < s + (k : ℝ) := by linarith [mem_Ioi.mp hs, Nat.cast_nonneg (α := ℝ) k]
      have hsq : HasDerivAt (fun y : ℝ => (y + (k : ℝ)) ^ 2) (2 * (s + (k : ℝ))) s := by
        have hlin : HasDerivAt (fun y : ℝ => y + (k : ℝ)) 1 s := (hasDerivAt_id s).add_const (k : ℝ)
        have hm : HasDerivAt (fun y : ℝ => (y + (k : ℝ)) * (y + (k : ℝ))) (1 * (s + (k : ℝ)) + (s + (k : ℝ)) * 1) s :=
          hlin.mul hlin
        have hrew : (fun y : ℝ => (y + (k : ℝ)) * (y + (k : ℝ))) = (fun y : ℝ => (y + (k : ℝ)) ^ 2) := by
          ext y; ring
        rw [hrew] at hm
        exact hm.congr_deriv (by ring)
      have hinv : HasDerivAt (fun y : ℝ => ((y + (k : ℝ)) ^ 2)⁻¹)
          (-(2 * (s + (k : ℝ))) / ((s + (k : ℝ)) ^ 2) ^ 2) s := hsq.inv (sq_pos_of_pos hsk).ne'
      have hrew2 : (fun y : ℝ => ((y + (k : ℝ)) ^ 2)⁻¹) = (fun y : ℝ => 1 / (y + (k : ℝ)) ^ 2) := by
        ext y; rw [one_div]
      rw [hrew2] at hinv
      exact hinv.congr_deriv (by field_simp [hsk.ne'])
    · have hs0 : t / 2 < s := hs
      have hsk0 : 0 < t / 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsk : 0 < s + (k : ℝ) := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos (by positivity)]
      have hcube : (t / 2 + (k : ℝ)) ^ 3 ≤ (s + (k : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hsk0.le (by linarith) 3
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hsk0 3) hcube) two_pos.le
  exact hderiv.congr_deriv (by unfold ψ₂; rw [tsum_mul_left])

lemma ψ₁_anti : AntitoneOn ψ₁ (Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_inv_add_sq ht) (summable_inv_add_sq hs)
  have hs0 : 0 < s + (k : ℝ) := by linarith [mem_Ioi.mp hs, Nat.cast_nonneg (α := ℝ) k]
  exact one_div_le_one_div_of_le (sq_pos_of_pos hs0) (by nlinarith)

lemma ψ₂_mono : MonotoneOn ψ₂ (Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  unfold ψ₂
  have hle : ∑' k : ℕ, 1 / (t + (k : ℝ)) ^ 3 ≤ ∑' k : ℕ, 1 / (s + (k : ℝ)) ^ 3 := by
    refine Summable.tsum_le_tsum (fun k => ?_) (summable_inv_add_cube ht) (summable_inv_add_cube hs)
    have hs0 : 0 < s + (k : ℝ) := by linarith [mem_Ioi.mp hs, Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le (pow_pos hs0 3) (pow_le_pow_left₀ hs0.le (by linarith) 3)
  linarith

lemma ψ₁_one : ψ₁ 1 = Real.pi ^ 2 / 6 := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).mpr hz
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero, sub_zero] at hshift
  have heq : (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) = (fun k : ℕ => 1 / (1 + (k : ℝ)) ^ 2) := by
    ext k; push_cast; ring
  rw [heq] at hshift
  exact hshift.tsum_eq

lemma ψ_one : ψ 1 = -Real.eulerMascheroniConstant := by
  have h := ψ_nat_add_one 0
  simpa [harmonic_zero] using h

lemma ψ_two : ψ 2 = 1 - Real.eulerMascheroniConstant := by
  have h := ψ_add_one zero_lt_one
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ψ_one] at h
  linarith

lemma ψ_three_halves : ψ (3 / 2) = 2 - 2 * Real.log 2 - Real.eulerMascheroniConstant := by
  have hG : HasDerivAt Real.Gamma (-Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2)) (1 / 2) :=
    Real.hasDerivAt_Gamma_one_half
  have hpos : (0 : ℝ) < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog : HasDerivAt (Real.log ∘ Real.Gamma)
      ((-Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2)) / Real.Gamma (1 / 2)) (1 / 2) := by
    simpa [Function.comp_def] using hG.log hpos.ne'
  have huniq := (hasDerivAt_log_Gamma (by norm_num : (0 : ℝ) < 1 / 2)).unique hlog
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hhalf : ψ (1 / 2) = -(Real.eulerMascheroniConstant + 2 * Real.log 2) := by
    rw [huniq, Real.Gamma_one_half_eq]
    field_simp [hsq_ne]
  have h32 := ψ_add_one (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, hhalf] at h32
  linarith

lemma Gamma_three_halves_bounds :
    (8862 / 10000 : ℝ) < Real.Gamma (3 / 2) ∧ Real.Gamma (3 / 2) < 8863 / 10000 := by
  have hG : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hG]
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ two_pos]
    have hsq : ((8862 / 10000 : ℝ) * 2) ^ 2 < Real.pi := by linarith
    have hnn : 0 ≤ (8862 / 10000 : ℝ) * 2 := by norm_num
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  · rw [div_lt_iff₀ two_pos]
    have hsq : Real.pi < ((8863 / 10000 : ℝ) * 2) ^ 2 := by linarith
    have hnn : 0 ≤ (8863 / 10000 : ℝ) * 2 := by norm_num
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le hsq

lemma log_one_add_bounds {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ Real.log (1 + y) ∧ Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
  have hsq_d : ∀ s : ℝ, HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
    intro s
    have h := (hasDerivAt_id s).mul (hasDerivAt_id s)
    have hr : (fun u : ℝ => u * u) = (fun u : ℝ => u ^ 2) := by ext u; ring
    have h' : HasDerivAt (fun u : ℝ => u * u) (1 * s + s * 1) s := h
    rw [hr] at h'
    exact h'.congr_deriv (by ring)
  have hcu_d : ∀ s : ℝ, HasDerivAt (fun u : ℝ => u ^ 3) (3 * s ^ 2) s := by
    intro s
    have h : HasDerivAt (fun u : ℝ => u ^ 2 * u) (2 * s * s + s ^ 2 * 1) s := (hsq_d s).mul (hasDerivAt_id s)
    have hr : (fun u : ℝ => u ^ 2 * u) = (fun u : ℝ => u ^ 3) := by ext u; ring
    rw [hr] at h
    exact h.congr_deriv (by ring)
  have hlog_d : ∀ s : ℝ, 0 < s → HasDerivAt (fun u : ℝ => Real.log (1 + u)) ((1 + s)⁻¹) s := by
    intro s hs
    have hlin : HasDerivAt (fun u : ℝ => 1 + u) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
    exact (hlin.log (by linarith)).congr_deriv (by ring)
  constructor
  · set g : ℝ → ℝ := fun s => Real.log (1 + s) - (s - s ^ 2 / 2)
    have hg_d : ∀ s : ℝ, 0 < s → HasDerivAt g ((1 + s)⁻¹ - (1 - s)) s := by
      intro s hs
      have h2 : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - s) s :=
        ((hasDerivAt_id s).sub ((hsq_d s).div_const 2)).congr_deriv (by ring)
      exact (hlog_d s hs).sub h2
    have hmono : MonotoneOn g (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (by fun_prop)
        exact ContinuousOn.log (by fun_prop) (fun s hs => by linarith [mem_Ici.mp hs])
      · intro s hs
        have hs0 : (0 : ℝ) < s := by simpa [interior_Ici] using hs
        exact (hg_d s hs0).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : (0 : ℝ) < s := by simpa [interior_Ici] using hs
        rw [(hg_d s hs0).deriv]
        have heq : (1 + s)⁻¹ - (1 - s) = s ^ 2 / (1 + s) := by field_simp [show (1 : ℝ) + s ≠ 0 by linarith]; ring
        rw [heq]; positivity
    have h0 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
    simp only [g, add_zero, Real.log_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
    linarith
  · set g : ℝ → ℝ := fun s => (s - s ^ 2 / 2 + s ^ 3 / 3) - Real.log (1 + s)
    have hg_d : ∀ s : ℝ, 0 < s → HasDerivAt g ((1 - s + s ^ 2) - (1 + s)⁻¹) s := by
      intro s hs
      have h2 : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2 + u ^ 3 / 3) (1 - s + s ^ 2) s :=
        (((hasDerivAt_id s).sub ((hsq_d s).div_const 2)).add ((hcu_d s).div_const 3)).congr_deriv (by ring)
      exact h2.sub (hlog_d s hs)
    have hmono : MonotoneOn g (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · refine ContinuousOn.sub (by fun_prop) ?_
        exact ContinuousOn.log (by fun_prop) (fun s hs => by linarith [mem_Ici.mp hs])
      · intro s hs
        have hs0 : (0 : ℝ) < s := by simpa [interior_Ici] using hs
        exact (hg_d s hs0).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : (0 : ℝ) < s := by simpa [interior_Ici] using hs
        rw [(hg_d s hs0).deriv]
        have heq : (1 - s + s ^ 2) - (1 + s)⁻¹ = s ^ 3 / (1 + s) := by
          field_simp [show (1 : ℝ) + s ≠ 0 by linarith]; ring
        rw [heq]; positivity
    have h0 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
    simp only [g, add_zero, Real.log_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), zero_div] at h0
    linarith

lemma log_div_sub_two_mul_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ Real.log ((1 + u) / (1 - u)) - 2 * u ∧ Real.log ((1 + u) / (1 - u)) - 2 * u ≤ u ^ 3 := by
  have hderiv_g : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun v : ℝ => Real.log (1 + v) - Real.log (1 - v) - 2 * v)
        (2 * s ^ 2 / (1 - s ^ 2)) s := by
    intro s hs
    have h1 : HasDerivAt (fun v : ℝ => Real.log (1 + v)) ((1 + s)⁻¹) s := by
      have hlin : HasDerivAt (fun v : ℝ => 1 + v) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
      exact (hlin.log (by linarith [hs.1])).congr_deriv (by ring)
    have h2 : HasDerivAt (fun v : ℝ => Real.log (1 - v)) (-(1 - s)⁻¹) s := by
      have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
      exact (hlin.log (by linarith [hs.2])).congr_deriv (by ring)
    have h3 : HasDerivAt (fun v : ℝ => 2 * v) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hne1 : (1 : ℝ) + s ≠ 0 := by linarith [hs.1]
    have hne2 : (1 : ℝ) - s ≠ 0 := by linarith [hs.2]
    have hne3 : (1 : ℝ) - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    field_simp [hne1, hne2, hne3]; ring
  have hrew : Real.log ((1 + u) / (1 - u)) - 2 * u = Real.log (1 + u) - Real.log (1 - u) - 2 * u := by
    rw [Real.log_div (by linarith) (by linarith)]
  rw [hrew]
  have hcont_g : ContinuousOn (fun v : ℝ => Real.log (1 + v) - Real.log (1 - v) - 2 * v) (Icc (0 : ℝ) (1 / 2)) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (by fun_prop)
    · exact ContinuousOn.log (by fun_prop) (fun s hs => by linarith [hs.1])
    · exact ContinuousOn.log (by fun_prop) (fun s hs => by linarith [hs.2])
  constructor
  · have hmono : MonotoneOn (fun v : ℝ => Real.log (1 + v) - Real.log (1 - v) - 2 * v) (Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont_g ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hderiv_g s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hderiv_g s hs).deriv]
        have : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        positivity
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    simp only [add_zero, sub_zero, Real.log_one, mul_zero] at h0
    exact h0
  · set h : ℝ → ℝ := fun v => v ^ 3 - (Real.log (1 + v) - Real.log (1 - v) - 2 * v)
    have hh_d : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt h (3 * s ^ 2 - 2 * s ^ 2 / (1 - s ^ 2)) s := by
      intro s hs
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * s) s := by
        have hm : HasDerivAt (fun v : ℝ => v * v) (1 * s + s * 1) s := (hasDerivAt_id s).mul (hasDerivAt_id s)
        have hr : (fun v : ℝ => v * v) = (fun v : ℝ => v ^ 2) := by ext v; ring
        rw [hr] at hm; exact hm.congr_deriv (by ring)
      have hcu : HasDerivAt (fun v : ℝ => v ^ 3) (3 * s ^ 2) s := by
        have hm : HasDerivAt (fun v : ℝ => v ^ 2 * v) (2 * s * s + s ^ 2 * 1) s := hsq.mul (hasDerivAt_id s)
        have hr : (fun v : ℝ => v ^ 2 * v) = (fun v : ℝ => v ^ 3) := by ext v; ring
        rw [hr] at hm; exact hm.congr_deriv (by ring)
      exact hcu.sub (hderiv_g s hs)
    have hmono : MonotoneOn h (Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ((by fun_prop : ContinuousOn (fun v : ℝ => v ^ 3) _).sub hcont_g) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hh_d s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hh_d s hs).deriv]
        have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have heq : 3 * s ^ 2 - 2 * s ^ 2 / (1 - s ^ 2) = s ^ 2 * (1 - 3 * s ^ 2) / (1 - s ^ 2) := by
          field_simp [hpos.ne']; ring
        rw [heq]
        have h13 : 0 ≤ 1 - 3 * s ^ 2 := by nlinarith [hs.1, hs.2]
        exact div_nonneg (mul_nonneg (sq_nonneg s) h13) hpos.le
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    simp only [h, zero_pow (by norm_num : 3 ≠ 0), add_zero, sub_zero, Real.log_one, mul_zero] at h0
    linarith

lemma γ_bounds :
    (5769 / 10000 : ℝ) < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 5779 / 10000 := by
  set seq : ℕ → ℝ := fun n => (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      0 ≤ seq k - seq (k + 1) ∧
      seq k - seq (k + 1) ≤ (1 / 16 : ℝ) * (1 / ((k : ℝ) * ((k : ℝ) + 1)) - 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    set u : ℝ := 1 / (2 * ((k : ℝ) + 1))
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 / 2 := by
      simp only [u]; rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
    have hdiff_eq : seq k - seq (k + 1) = Real.log ((1 + u) / (1 - u)) - 2 * u := by
      simp only [seq, harmonic_succ, Rat.cast_add]
      push_cast
      have hrat : ((k : ℝ) + 1 + 1 / 2) / ((k : ℝ) + 1 / 2) = (1 + u) / (1 - u) := by
        simp only [u]
        have h1 : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by linarith
        have h2 : (k : ℝ) + 1 / 2 ≠ 0 := by linarith
        have h3 : 1 - 1 / (2 * ((k : ℝ) + 1)) ≠ 0 := by
          have : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := hu1
          linarith
        rw [div_eq_div_iff h2 h3]
        field_simp [h1]; ring
      have hlog : Real.log ((k : ℝ) + 1 + 1 / 2) - Real.log ((k : ℝ) + 1 / 2) =
          Real.log ((1 + u) / (1 - u)) := by
        rw [← Real.log_div (by linarith) (by linarith), hrat]
      have h2u : 2 * u = ((k : ℝ) + 1)⁻¹ := by
        simp only [u]; field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]
      linarith
    have hbd := log_div_sub_two_mul_bounds hu0 hu1
    rw [hdiff_eq]
    refine ⟨hbd.1, hbd.2.trans ?_⟩
    have htele : (1 / 16 : ℝ) * (1 / ((k : ℝ) * ((k : ℝ) + 1)) - 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        1 / (8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      have h1 : (k : ℝ) ≠ 0 := hk_pos.ne'
      have h2 : (k : ℝ) + 1 ≠ 0 := by linarith
      have h3 : (k : ℝ) + 2 ≠ 0 := by linarith
      field_simp [h1, h2, h3]; ring
    rw [htele]
    have hu3 : u ^ 3 = 1 / (8 * ((k : ℝ) + 1) ^ 3) := by
      simp only [u]; rw [div_pow, one_pow, mul_pow]; ring
    rw [hu3]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hsum_step : ∀ m : ℕ, 0 ≤ seq 8 - seq (8 + m) ∧ seq 8 - seq (8 + m) ≤ 1 / 1152 := by
    intro m
    have h1 : ∀ m : ℕ, 0 ≤ seq 8 - seq (8 + m) ∧
        seq 8 - seq (8 + m) ≤ (1 / 16 : ℝ) * (1 / (8 * 9 : ℝ) - 1 / (((8 + m : ℕ) : ℝ) * (((8 + m : ℕ) : ℝ) + 1))) := by
      intro m
      induction m with
      | zero => simp; norm_num
      | succ m ih =>
        have hs := hstep (8 + m) (by omega)
        rw [show 8 + (m + 1) = (8 + m) + 1 by omega]
        constructor
        · linarith [ih.1, hs.1]
        · rw [Nat.cast_add, Nat.cast_one]
          have hadd2 : ((8 + m : ℕ) : ℝ) + 1 + 1 = ((8 + m : ℕ) : ℝ) + 2 := by ring
          rw [hadd2]
          have : seq 8 - seq (8 + m + 1) = (seq 8 - seq (8 + m)) + (seq (8 + m) - seq (8 + m + 1)) := by ring
          linarith [ih.2, hs.2]
    have hm := h1 m
    refine ⟨hm.1, hm.2.trans ?_⟩
    have hnn : (0 : ℝ) ≤ 1 / (((8 + m : ℕ) : ℝ) * (((8 + m : ℕ) : ℝ) + 1)) := by positivity
    linarith
  have hlim : Tendsto (fun m : ℕ => seq (8 + m)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hbase : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ)) atTop (𝓝 Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log
    have hbase8 := hbase.comp (tendsto_add_atTop_nat 8)
    have hlog0 : Tendsto (fun m : ℕ => Real.log (1 + 1 / (2 * ((8 + m : ℕ) : ℝ)))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun m : ℕ => 1 + 1 / (2 * ((8 + m : ℕ) : ℝ))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun m : ℕ => 1 / (2 * ((8 + m : ℕ) : ℝ))) atTop (𝓝 0) := by
          have : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
            simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (1 / 2 : ℝ)
          refine (this.comp (tendsto_add_atTop_nat 8)).congr (fun m => ?_)
          simp only [Function.comp_apply, one_div]; ring
        simpa using tendsto_const_nhds.add h0
      have hc := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hinv
      simpa [Function.comp_def, Real.log_one] using hc
    have hsub := hbase8.sub hlog0
    rw [sub_zero] at hsub
    refine hsub.congr (fun m => ?_)
    simp only [Function.comp_apply, seq]
    have hm_pos : (0 : ℝ) < ((8 + m : ℕ) : ℝ) := by positivity
    have hmul : ((8 + m : ℕ) : ℝ) + 1 / 2 = ((8 + m : ℕ) : ℝ) * (1 + 1 / (2 * ((8 + m : ℕ) : ℝ))) := by
      field_simp [hm_pos.ne']
    rw [hmul, Real.log_mul hm_pos.ne' (by positivity)]
    ring
  have hγ_le : Real.eulerMascheroniConstant ≤ seq 8 :=
    le_of_tendsto hlim (Eventually.of_forall (fun m => by linarith [(hsum_step m).1]))
  have hγ_ge : seq 8 - 1 / 1152 ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto hlim (Eventually.of_forall (fun m => by linarith [(hsum_step m).2]))
  -- Evaluate seq 8 = harmonic 8 - log (17 / 2) = 761 / 280 - 3 * log 2 - log (1 + 1 / 16)
  have hH8 : (harmonic 8 : ℝ) = 761 / 280 := by
    rw [harmonic_cast_eq_sum 8]
    simp [Finset.sum_range_succ]
    norm_num
  have hlog85 : Real.log ((8 : ℝ) + 1 / 2) = 3 * Real.log 2 + Real.log (1 + 1 / 16) := by
    have h1 : (8 : ℝ) + 1 / 2 = (2 : ℝ) ^ (3 : ℕ) * (1 + 1 / 16) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hseq8 : seq 8 = 761 / 280 - 3 * Real.log 2 - Real.log (1 + 1 / 16) := by
    simp only [seq, hH8, Nat.cast_ofNat]; rw [hlog85]; ring
  have hlog16 := log_one_add_bounds (by norm_num : (0 : ℝ) ≤ 1 / 16)
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  constructor <;> linarith

/-! ### Derivatives of hML, φML, dφML and global bounds on [1, ∞) -/

noncomputable def hML (t : ℝ) : ℝ := (2 : ℝ) ^ (t - 1) / Real.Gamma t

noncomputable def dhML (t : ℝ) : ℝ := hML t * (Real.log 2 - ψ t)

noncomputable def φML (t : ℝ) : ℝ := hML t * (ψ₁ t - (Real.log 2 - ψ t) ^ 2)

noncomputable def dφML (t : ℝ) : ℝ :=
  hML t * (3 * (Real.log 2 - ψ t) * ψ₁ t - (Real.log 2 - ψ t) ^ 3 + ψ₂ t)

lemma hML_pos {t : ℝ} (ht : 0 < t) : 0 < hML t :=
  div_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos ht)

lemma hasDerivAt_hML {t : ℝ} (ht : 0 < t) : HasDerivAt hML (dhML t) t := by
  have hev : hML =ᶠ[𝓝 t] (fun s : ℝ => Real.exp (Real.log 2 * (s - 1) - (Real.log ∘ Real.Gamma) s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    unfold hML
    rw [Real.exp_sub, Real.rpow_def_of_pos two_pos, Function.comp_apply, Real.exp_log (Real.Gamma_pos_of_pos hs)]
  have hlin : HasDerivAt (fun s : ℝ => Real.log 2 * (s - 1)) (Real.log 2) t := by
    simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (Real.log 2)
  have hsub : HasDerivAt (fun s : ℝ => Real.log 2 * (s - 1) - (Real.log ∘ Real.Gamma) s) (Real.log 2 - ψ t) t :=
    hlin.sub (hasDerivAt_log_Gamma ht)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (Real.log 2 * (s - 1) - (Real.log ∘ Real.Gamma) s))
      (Real.exp (Real.log 2 * (t - 1) - (Real.log ∘ Real.Gamma) t) * (Real.log 2 - ψ t)) t :=
    hsub.exp
  have heval : Real.exp (Real.log 2 * (t - 1) - (Real.log ∘ Real.Gamma) t) = hML t := by
    unfold hML
    rw [Real.exp_sub, Real.rpow_def_of_pos two_pos, Function.comp_apply, Real.exp_log (Real.Gamma_pos_of_pos ht)]
  exact (hexp.congr_of_eventuallyEq hev).congr_deriv (by rw [heval]; rfl)

lemma hasDerivAt_dhML {t : ℝ} (ht : 0 < t) : HasDerivAt dhML (-φML t) t := by
  have hw : HasDerivAt (fun s : ℝ => Real.log 2 - ψ s) (-ψ₁ t) t :=
    (hasDerivAt_ψ ht).const_sub (Real.log 2)
  have h1 : HasDerivAt (fun s : ℝ => hML s * (Real.log 2 - ψ s))
      (dhML t * (Real.log 2 - ψ t) + hML t * (-ψ₁ t)) t :=
    (hasDerivAt_hML ht).mul hw
  exact h1.congr_deriv (by unfold dhML φML; ring)

lemma hasDerivAt_φML {t : ℝ} (ht : 0 < t) : HasDerivAt φML (dφML t) t := by
  have hw : HasDerivAt (fun s : ℝ => Real.log 2 - ψ s) (-ψ₁ t) t :=
    (hasDerivAt_ψ ht).const_sub (Real.log 2)
  have hw2 : HasDerivAt (fun s : ℝ => (Real.log 2 - ψ s) ^ 2) (2 * (Real.log 2 - ψ t) * (-ψ₁ t)) t := by
    have hm : HasDerivAt (fun s : ℝ => (Real.log 2 - ψ s) * (Real.log 2 - ψ s))
        ((-ψ₁ t) * (Real.log 2 - ψ t) + (Real.log 2 - ψ t) * (-ψ₁ t)) t := hw.mul hw
    have hr : (fun s : ℝ => (Real.log 2 - ψ s) * (Real.log 2 - ψ s)) = (fun s : ℝ => (Real.log 2 - ψ s) ^ 2) := by
      ext s; ring
    rw [hr] at hm
    exact hm.congr_deriv (by ring)
  have hsub : HasDerivAt (fun s : ℝ => ψ₁ s - (Real.log 2 - ψ s) ^ 2)
      (ψ₂ t - 2 * (Real.log 2 - ψ t) * (-ψ₁ t)) t :=
    (hasDerivAt_ψ₁ ht).sub hw2
  have h1 : HasDerivAt (fun s : ℝ => hML s * (ψ₁ s - (Real.log 2 - ψ s) ^ 2))
      (dhML t * (ψ₁ t - (Real.log 2 - ψ t) ^ 2) + hML t * (ψ₂ t - 2 * (Real.log 2 - ψ t) * (-ψ₁ t))) t :=
    (hasDerivAt_hML ht).mul hsub
  exact h1.congr_deriv (by unfold dhML dφML; ring)

lemma two_pow_div_fact_mul_cube_le_864 : ∀ k : ℕ, 4 ≤ k →
    (6 : ℝ) * ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (2 + (k : ℝ)) ^ 3 ≤ 864 := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => norm_num [Nat.factorial]
  | succ m ih =>
      have hk4 : 4 ≤ 4 + m := by omega
      have ih' := ih (by omega)
      set n : ℕ := 4 + m
      have hn : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk4
      have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hratio : (6 : ℝ) * ((2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (2 + ((n + 1 : ℕ) : ℝ)) ^ 3 ≤
          (6 : ℝ) * ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (2 + (n : ℝ)) ^ 3 := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        have hstep : 2 * (2 + ((n : ℝ) + 1)) ^ 3 ≤ ((n : ℝ) + 1) * (2 + (n : ℝ)) ^ 3 := by
          nlinarith [sq_nonneg ((n : ℝ) - 4)]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by positivity
        have h1 : (6 : ℝ) * ((2 : ℝ) ^ n * 2 / (((n : ℝ) + 1) * (Nat.factorial n : ℝ))) * (2 + ((n : ℝ) + 1)) ^ 3 =
            (6 * (2 : ℝ) ^ n / (((n : ℝ) + 1) * (Nat.factorial n : ℝ))) * (2 * (2 + ((n : ℝ) + 1)) ^ 3) := by ring
        have h2 : (6 : ℝ) * ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (2 + (n : ℝ)) ^ 3 =
            (6 * (2 : ℝ) ^ n / (((n : ℝ) + 1) * (Nat.factorial n : ℝ))) * (((n : ℝ) + 1) * (2 + (n : ℝ)) ^ 3) := by
          field_simp [show (n : ℝ) + 1 ≠ 0 by linarith, hfact_pos.ne']
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
      have heq : 4 + (m + 1) = n + 1 := by omega
      rw [heq]
      exact hratio.trans ih'

lemma global_ML_bounds {t : ℝ} (ht : 1 ≤ t) :
    |dhML t| ≤ 40 ∧ |φML t| ≤ 150 ∧ |dφML t| ≤ 900 := by
  set k : ℕ := ⌊t - 1⌋₊
  have hk_le : (k : ℝ) + 1 ≤ t := by linarith [Nat.floor_le (sub_nonneg.mpr ht)]
  have hk_lt : t < (k : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (t - 1)]
  have ht0 : 0 < t := by linarith
  have hG_lb : (1 / 2 : ℝ) * (Nat.factorial k : ℝ) ≤ Real.Gamma t :=
    Gamma_ge_half_mul_factorial k t hk_le hk_lt.le
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hh_pos : 0 < hML t := hML_pos ht0
  have hh_ub : hML t ≤ 4 * (2 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    unfold hML
    have hpow : (2 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast, pow_succ] at hpow
    calc (2 : ℝ) ^ (t - 1) / Real.Gamma t
        ≤ ((2 : ℝ) ^ k * 2) / ((1 / 2 : ℝ) * (Nat.factorial k : ℝ)) :=
          (div_le_div_of_nonneg_right hpow (Real.Gamma_pos_of_pos ht0).le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hG_lb)
      _ = 4 * (2 : ℝ) ^ k / (Nat.factorial k : ℝ) := by field_simp [hfact_pos.ne']; ring
  -- Bound |log 2 - ψ t| ≤ 2 + k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hψ_lo : -1 < ψ t := by
    have h1 : ψ 1 ≤ ψ t := ψ_mono (show (0 : ℝ) < 1 from zero_lt_one) (show (0 : ℝ) < t from ht0) ht
    rw [ψ_one] at h1
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hψ_hi : ψ t ≤ (k : ℝ) + 1 := by
    have h1 : ψ t ≤ ψ (((k + 1 : ℕ) : ℝ) + 1) :=
      ψ_mono (show (0 : ℝ) < t from ht0) (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 by positivity) (by push_cast; linarith)
    rw [ψ_nat_add_one (k + 1), harmonic_cast_eq_sum (k + 1)] at h1
    have hH_le : ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((j : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      calc ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((j : ℝ) + 1)
          ≤ ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity))
        _ = (k : ℝ) + 1 := by simp
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hw_abs : |Real.log 2 - ψ t| ≤ 2 + (k : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  -- Bound 0 < ψ₁ t ≤ 2
  have hψ₁_nn : 0 ≤ ψ₁ t := tsum_nonneg (fun j => by positivity)
  have hψ₁_le : ψ₁ t ≤ 2 := by
    have h1 : ψ₁ t ≤ ψ₁ 1 := ψ₁_anti (show (0 : ℝ) < 1 from zero_lt_one) (show (0 : ℝ) < t from ht0) ht
    rw [ψ₁_one] at h1
    have hpi := Real.pi_lt_d4
    nlinarith [Real.pi_pos]
  -- Bound |ψ₂ t| ≤ 4
  have hψ₂_abs : |ψ₂ t| ≤ 4 := by
    unfold ψ₂
    have hs_nn : 0 ≤ ∑' j : ℕ, 1 / (t + (j : ℝ)) ^ 3 := tsum_nonneg (fun j => by positivity)
    rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg hs_nn]
    have htele : HasSum (fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) 1 := by
      have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) = 1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]; push_cast
          have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
          field_simp [h1, h2]; ring
      have hsum : Summable (fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
        refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (summable_inv_add_sq zero_lt_one)
        have : 0 < (1 + (j : ℝ)) ^ 2 := by positivity
        exact one_div_le_one_div_of_le this (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      have htend : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) atTop (𝓝 1) := by
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
          have hc := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
          simpa [Function.comp_def, one_div] using hc
        simpa using tendsto_const_nhds.sub h0
      have hval : (∑' j : ℕ, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) = 1 :=
        tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend
      have hs := hsum.hasSum
      rwa [hval] at hs
    have hs_le : ∑' j : ℕ, 1 / (t + (j : ℝ)) ^ 3 ≤ 2 := by
      have hsplit := (summable_inv_add_cube ht0).tsum_eq_zero_add
      rw [hsplit]
      have h0 : 1 / (t + (0 : ℕ)) ^ 3 ≤ 1 := by
        rw [Nat.cast_zero, add_zero]
        exact div_le_one_of_le₀ (one_le_pow₀ ht) (by positivity)
      have htail : ∑' j : ℕ, 1 / (t + ((j + 1 : ℕ) : ℝ)) ^ 3 ≤ 1 := by
        calc ∑' j : ℕ, 1 / (t + ((j + 1 : ℕ) : ℝ)) ^ 3
            ≤ ∑' j : ℕ, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
              refine Summable.tsum_le_tsum (fun j => ?_)
                ((summable_inv_add_cube ht0).comp_injective Nat.succ_injective) htele.summable
              push_cast
              have h1 : 0 < ((j : ℝ) + 1) * ((j : ℝ) + 2) := by positivity
              refine one_div_le_one_div_of_le h1 ?_
              have hge : (j : ℝ) + 2 ≤ t + ((j : ℝ) + 1) := by linarith
              have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              have hsq : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ (t + ((j : ℝ) + 1)) ^ 2 := by nlinarith
              have hge1 : 1 ≤ t + ((j : ℝ) + 1) := by linarith
              nlinarith [sq_nonneg (t + ((j : ℝ) + 1))]
          _ = 1 := htele.tsum_eq
      linarith
    linarith
  -- Combine with k-dependent arithmetic bound
  have hkey : 4 * (2 : ℝ) ^ k / (Nat.factorial k : ℝ) * (6 * (2 + (k : ℝ)) + (2 + (k : ℝ)) ^ 3 + 4) ≤ 900 := by
    by_cases hk4 : 4 ≤ k
    · have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hpoly : 6 * (2 + (k : ℝ)) + (2 + (k : ℝ)) ^ 3 + 4 ≤ (3 / 2 : ℝ) * (2 + (k : ℝ)) ^ 3 := by
        nlinarith [sq_nonneg ((k : ℝ) - 4)]
      calc 4 * (2 : ℝ) ^ k / (Nat.factorial k : ℝ) * (6 * (2 + (k : ℝ)) + (2 + (k : ℝ)) ^ 3 + 4)
          ≤ 4 * (2 : ℝ) ^ k / (Nat.factorial k : ℝ) * ((3 / 2 : ℝ) * (2 + (k : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = 6 * ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (2 + (k : ℝ)) ^ 3 := by ring
        _ ≤ 864 := two_pow_div_fact_mul_cube_le_864 k hk4
        _ ≤ 900 := by norm_num
    · interval_cases k <;> norm_num [Nat.factorial]
  have hkey1 : 4 * (2 : ℝ) ^ k / (Nat.factorial k : ℝ) * (2 + (k : ℝ)) ≤ 40 := by
    by_cases hk4 : 4 ≤ k
    · have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hpoly2 : 4 * (2 + (k : ℝ)) ≤ (1 / 25 : ℝ) * (6 * (2 + (k : ℝ)) ^ 3) := by
        nlinarith [sq_nonneg ((k : ℝ) - 4)]
      calc 4 * (2 : ℝ) ^ k / (Nat.factorial k : ℝ) * (2 + (k : ℝ))
          = ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (4 * (2 + (k : ℝ))) := by ring
        _ ≤ ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((1 / 25 : ℝ) * (6 * (2 + (k : ℝ)) ^ 3)) :=
            mul_le_mul_of_nonneg_left hpoly2 (by positivity)
        _ = (1 / 25 : ℝ) * (6 * ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (2 + (k : ℝ)) ^ 3) := by ring
        _ ≤ (1 / 25 : ℝ) * 864 := by linarith [two_pow_div_fact_mul_cube_le_864 k hk4]
        _ ≤ 40 := by norm_num
    · interval_cases k <;> norm_num [Nat.factorial]
  have hkey2 : 4 * (2 : ℝ) ^ k / (Nat.factorial k : ℝ) * (2 + (2 + (k : ℝ)) ^ 2) ≤ 150 := by
    by_cases hk4 : 4 ≤ k
    · have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hpoly : 4 * (2 + (2 + (k : ℝ)) ^ 2) ≤ (1 / 6 : ℝ) * (6 * (2 + (k : ℝ)) ^ 3) := by
        nlinarith [sq_nonneg ((k : ℝ) - 4)]
      calc 4 * (2 : ℝ) ^ k / (Nat.factorial k : ℝ) * (2 + (2 + (k : ℝ)) ^ 2)
          = ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (4 * (2 + (2 + (k : ℝ)) ^ 2)) := by ring
        _ ≤ ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((1 / 6 : ℝ) * (6 * (2 + (k : ℝ)) ^ 3)) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = (1 / 6 : ℝ) * (6 * ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (2 + (k : ℝ)) ^ 3) := by ring
        _ ≤ (1 / 6 : ℝ) * 864 := by linarith [two_pow_div_fact_mul_cube_le_864 k hk4]
        _ ≤ 150 := by norm_num
    · interval_cases k <;> norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_⟩
  · unfold dhML
    rw [abs_mul, abs_of_pos hh_pos]
    exact (mul_le_mul hh_ub hw_abs (abs_nonneg _) (by positivity)).trans hkey1
  · unfold φML
    rw [abs_mul, abs_of_pos hh_pos]
    have hinner : |ψ₁ t - (Real.log 2 - ψ t) ^ 2| ≤ 2 + (2 + (k : ℝ)) ^ 2 := by
      calc |ψ₁ t - (Real.log 2 - ψ t) ^ 2|
          ≤ |ψ₁ t| + |(Real.log 2 - ψ t) ^ 2| := abs_sub _ _
        _ = ψ₁ t + |Real.log 2 - ψ t| ^ 2 := by rw [abs_of_nonneg hψ₁_nn, abs_pow]
        _ ≤ 2 + (2 + (k : ℝ)) ^ 2 := add_le_add hψ₁_le (pow_le_pow_left₀ (abs_nonneg _) hw_abs 2)
    exact (mul_le_mul hh_ub hinner (abs_nonneg _) (by positivity)).trans hkey2
  · unfold dφML
    rw [abs_mul, abs_of_pos hh_pos]
    have hinner : |3 * (Real.log 2 - ψ t) * ψ₁ t - (Real.log 2 - ψ t) ^ 3 + ψ₂ t| ≤
        6 * (2 + (k : ℝ)) + (2 + (k : ℝ)) ^ 3 + 4 := by
      have h1 : |3 * (Real.log 2 - ψ t) * ψ₁ t| ≤ 6 * (2 + (k : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hψ₁_nn]
        nlinarith [hw_abs, hψ₁_le, abs_nonneg (Real.log 2 - ψ t)]
      have h2 : |(Real.log 2 - ψ t) ^ 3| ≤ (2 + (k : ℝ)) ^ 3 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hw_abs 3
      calc |3 * (Real.log 2 - ψ t) * ψ₁ t - (Real.log 2 - ψ t) ^ 3 + ψ₂ t|
          ≤ |3 * (Real.log 2 - ψ t) * ψ₁ t - (Real.log 2 - ψ t) ^ 3| + |ψ₂ t| := abs_add_le _ _
        _ ≤ (|3 * (Real.log 2 - ψ t) * ψ₁ t| + |(Real.log 2 - ψ t) ^ 3|) + |ψ₂ t| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (6 * (2 + (k : ℝ)) + (2 + (k : ℝ)) ^ 3) + 4 :=
            add_le_add (add_le_add h1 h2) hψ₂_abs
        _ = 6 * (2 + (k : ℝ)) + (2 + (k : ℝ)) ^ 3 + 4 := by ring
    exact (mul_le_mul hh_ub hinner (abs_nonneg _) (by positivity)).trans hkey

/-! ### Derivatives F₁, F₂, F₃ of F_ML and relation to f -/

noncomputable def F₁ (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-a) ^ n * (n : ℝ) * dhML ((n : ℝ) * x + 1)

noncomputable def F₂ (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-a) ^ n * (n : ℝ) ^ 2 * (-φML ((n : ℝ) * x + 1))

noncomputable def F₃ (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-a) ^ n * (n : ℝ) ^ 3 * (-dφML ((n : ℝ) * x + 1))

lemma nat_cube_le_four_mul_two_pow : ∀ n : ℕ, ((n : ℝ) ^ 3) ≤ 4 * (2 : ℝ) ^ n := by
  intro n
  by_cases hn4 : 4 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn4
    induction m with
    | zero => norm_num
    | succ m ih =>
        have ih' : ((4 + m : ℕ) : ℝ) ^ 3 ≤ 4 * (2 : ℝ) ^ (4 + m) := ih (by omega)
        have h4 : (4 : ℝ) ≤ ((4 + m : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 4 + m by omega)
        have hstep : (((4 + m : ℕ) : ℝ) + 1) ^ 3 ≤ 2 * ((4 + m : ℕ) : ℝ) ^ 3 := by
          nlinarith [sq_nonneg (((4 + m : ℕ) : ℝ) - 4)]
        have heq : 4 + (m + 1) = (4 + m) + 1 := by omega
        rw [heq, pow_succ (2 : ℝ), Nat.cast_add, Nat.cast_one]
        linarith
  · interval_cases n <;> norm_num

lemma summable_nat_pow_mul_a_pow (p : ℕ) (hp : p ≤ 3) :
    Summable (fun n : ℕ => (n : ℝ) ^ p * a ^ n) := by
  have ha0 : 0 ≤ a := a_pos.le
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1)).mul_left 4)
  have ha_eq : a ^ n = (1 / 5 : ℝ) ^ n / (2 : ℝ) ^ n := by
    rw [a_eq, ← div_pow]; congr 1; norm_num
  have hnp : (n : ℝ) ^ p ≤ 4 * (2 : ℝ) ^ n := by
    by_cases hn0 : n = 0
    · subst hn0; interval_cases p <;> norm_num
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      exact (pow_le_pow_right₀ hn1 hp).trans (nat_cube_le_four_mul_two_pow n)
  rw [ha_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc (n : ℝ) ^ p * ((1 / 5 : ℝ) ^ n / (2 : ℝ) ^ n)
      = ((n : ℝ) ^ p / (2 : ℝ) ^ n) * (1 / 5 : ℝ) ^ n := by ring
    _ ≤ 4 * (1 / 5 : ℝ) ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ h2pos]; exact hnp

lemma F_ML_eq_tsum_hML (x : ℝ) :
    F_ML x = ∑' n : ℕ, (-a) ^ n * hML ((n : ℝ) * x + 1) := by
  unfold F_ML E_ML hML
  congr 1; ext n
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ x) n, ← Real.rpow_mul two_pos.le, mul_comm x (n : ℝ),
    add_sub_cancel_right]
  ring

lemma hasDerivAt_F_ML {x : ℝ} (hx : 0 < x) : HasDerivAt F_ML (F₁ x) x := by
  have ha0 : 0 ≤ a := a_pos.le
  have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hpre : IsPreconnected (Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).isPreconnected
  have hu : Summable (fun n : ℕ => 40 * ((n : ℝ) ^ 1 * a ^ n)) :=
    (summable_nat_pow_mul_a_pow 1 (by norm_num)).mul_left 40
  have hsumm0 : Summable (fun n : ℕ => (-a) ^ n * hML ((n : ℝ) * x + 1)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)).mul_left 8) (fun n => ?_)
    have ht1 : 1 ≤ (n : ℝ) * x + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hx.le]
    set k : ℕ := ⌊(n : ℝ) * x⌋₊
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) * x + 1 := by linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx.le)]
    have hk_lt : (n : ℝ) * x + 1 < (k : ℝ) + 2 := by linarith [Nat.lt_floor_add_one ((n : ℝ) * x)]
    have hG_lb : (1 / 2 : ℝ) * (Nat.factorial k : ℝ) ≤ Real.Gamma ((n : ℝ) * x + 1) :=
      Gamma_ge_half_mul_factorial k _ hk_le hk_lt.le
    have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hh_ub : hML ((n : ℝ) * x + 1) ≤ 8 := by
      unfold hML
      have hpow : (2 : ℝ) ^ (((n : ℝ) * x + 1) - 1) ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      rw [Real.rpow_natCast, pow_succ] at hpow
      have h2k : (2 : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ 2 := by
        have hstep : ∀ j : ℕ, 2 ≤ j → (2 : ℝ) ^ j / (Nat.factorial j : ℝ) ≤ 2 := by
          intro j hj
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
          induction m with
          | zero => norm_num [Nat.factorial]
          | succ m ih =>
              have heq : 2 + (m + 1) = (2 + m) + 1 := by omega
              rw [heq, pow_succ, Nat.factorial_succ, Nat.cast_mul]
              have hpos : (0 : ℝ) < (Nat.factorial (2 + m) : ℝ) := by exact_mod_cast Nat.factorial_pos _
              have hge2 : (2 : ℝ) ≤ ((2 + m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 + m + 1 by omega)
              calc (2 : ℝ) ^ (2 + m) * 2 / (((2 + m + 1 : ℕ) : ℝ) * (Nat.factorial (2 + m) : ℝ))
                  = (2 / ((2 + m + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (2 + m) / (Nat.factorial (2 + m) : ℝ)) := by ring
                _ ≤ 1 * 2 := mul_le_mul (div_le_one_of_le₀ hge2 (by positivity)) (ih (by omega)) (by positivity) zero_le_one
                _ = 2 := one_mul 2
        by_cases hk2 : 2 ≤ k
        · exact hstep k hk2
        · interval_cases k <;> norm_num [Nat.factorial]
      calc (2 : ℝ) ^ (((n : ℝ) * x + 1) - 1) / Real.Gamma ((n : ℝ) * x + 1)
          ≤ ((2 : ℝ) ^ k * 2) / ((1 / 2 : ℝ) * (Nat.factorial k : ℝ)) :=
            (div_le_div_of_nonneg_right hpow (Real.Gamma_pos_of_pos (by linarith)).le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hG_lb)
        _ = 4 * ((2 : ℝ) ^ k / (Nat.factorial k : ℝ)) := by field_simp [hfact_pos.ne']; ring
        _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left h2k (by norm_num)
        _ = 8 := by norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
      abs_of_pos (hML_pos (by linarith)), a_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hh_ub (by positivity)
  have hderiv : HasDerivAt (fun z : ℝ => ∑' n : ℕ, (-a) ^ n * hML ((n : ℝ) * z + 1))
      (∑' n : ℕ, (-a) ^ n * (n : ℝ) * dhML ((n : ℝ) * x + 1)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (z : ℝ) => (-a) ^ n * hML ((n : ℝ) * z + 1))
      (g' := fun (n : ℕ) (z : ℝ) => (-a) ^ n * (n : ℝ) * dhML ((n : ℝ) * z + 1))
      hu hopen hpre (fun n y hy => ?_) (fun n y hy => ?_) hx hsumm0 hx
    · have hy0 : 0 < y := hy
      have hlin : HasDerivAt (fun z : ℝ => (n : ℝ) * z + 1) (n : ℝ) y := by
        simpa using ((hasDerivAt_id y).const_mul (n : ℝ)).add_const (1 : ℝ)
      have hcomp := (hasDerivAt_hML (by linarith [mul_nonneg (Nat.cast_nonneg n) hy0.le])).comp y hlin
      exact (hcomp.const_mul ((-a) ^ n)).congr_deriv (by ring)
    · have hy0 : 0 < y := hy
      have ht1 : 1 ≤ (n : ℝ) * y + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hy0.le]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
        abs_of_nonneg (Nat.cast_nonneg n), pow_one]
      have hbd := (global_ML_bounds ht1).1
      calc a ^ n * (n : ℝ) * |dhML ((n : ℝ) * y + 1)|
          ≤ a ^ n * (n : ℝ) * 40 := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = 40 * ((n : ℝ) * a ^ n) := by ring
  have hfun : F_ML = (fun z : ℝ => ∑' n : ℕ, (-a) ^ n * hML ((n : ℝ) * z + 1)) := by
    ext z; exact F_ML_eq_tsum_hML z
  rw [← hfun] at hderiv
  exact hderiv

lemma hasDerivAt_F₁ {x : ℝ} (hx : 0 < x) : HasDerivAt F₁ (F₂ x) x := by
  have ha0 : 0 ≤ a := a_pos.le
  have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hpre : IsPreconnected (Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).isPreconnected
  have hu : Summable (fun n : ℕ => 150 * ((n : ℝ) ^ 2 * a ^ n)) :=
    (summable_nat_pow_mul_a_pow 2 (by norm_num)).mul_left 150
  have hsumm0 : Summable (fun n : ℕ => (-a) ^ n * (n : ℝ) * dhML ((n : ℝ) * x + 1)) := by
    refine Summable.of_norm_bounded ((summable_nat_pow_mul_a_pow 1 (by norm_num)).mul_left 40) (fun n => ?_)
    have ht1 : 1 ≤ (n : ℝ) * x + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hx.le]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
      abs_of_nonneg (Nat.cast_nonneg n), pow_one]
    calc a ^ n * (n : ℝ) * |dhML ((n : ℝ) * x + 1)|
        ≤ a ^ n * (n : ℝ) * 40 := mul_le_mul_of_nonneg_left (global_ML_bounds ht1).1 (by positivity)
      _ = 40 * ((n : ℝ) * a ^ n) := by ring
  have hderiv : HasDerivAt (fun z : ℝ => ∑' n : ℕ, (-a) ^ n * (n : ℝ) * dhML ((n : ℝ) * z + 1))
      (∑' n : ℕ, (-a) ^ n * (n : ℝ) ^ 2 * (-φML ((n : ℝ) * x + 1))) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (z : ℝ) => (-a) ^ n * (n : ℝ) * dhML ((n : ℝ) * z + 1))
      (g' := fun (n : ℕ) (z : ℝ) => (-a) ^ n * (n : ℝ) ^ 2 * (-φML ((n : ℝ) * z + 1)))
      hu hopen hpre (fun n y hy => ?_) (fun n y hy => ?_) hx hsumm0 hx
    · have hy0 : 0 < y := hy
      have hlin : HasDerivAt (fun z : ℝ => (n : ℝ) * z + 1) (n : ℝ) y := by
        simpa using ((hasDerivAt_id y).const_mul (n : ℝ)).add_const (1 : ℝ)
      have hcomp := (hasDerivAt_dhML (by linarith [mul_nonneg (Nat.cast_nonneg n) hy0.le])).comp y hlin
      exact (hcomp.const_mul ((-a) ^ n * (n : ℝ))).congr_deriv (by ring)
    · have hy0 : 0 < y := hy
      have ht1 : 1 ≤ (n : ℝ) * y + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hy0.le]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
        abs_of_nonneg (sq_nonneg (n : ℝ)), abs_neg]
      calc a ^ n * (n : ℝ) ^ 2 * |φML ((n : ℝ) * y + 1)|
          ≤ a ^ n * (n : ℝ) ^ 2 * 150 := mul_le_mul_of_nonneg_left (global_ML_bounds ht1).2.1 (by positivity)
        _ = 150 * ((n : ℝ) ^ 2 * a ^ n) := by ring
  exact hderiv

lemma hasDerivAt_F₂ {x : ℝ} (hx : 0 < x) : HasDerivAt F₂ (F₃ x) x := by
  have ha0 : 0 ≤ a := a_pos.le
  have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hpre : IsPreconnected (Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).isPreconnected
  have hu : Summable (fun n : ℕ => 900 * ((n : ℝ) ^ 3 * a ^ n)) :=
    (summable_nat_pow_mul_a_pow 3 (by norm_num)).mul_left 900
  have hsumm0 : Summable (fun n : ℕ => (-a) ^ n * (n : ℝ) ^ 2 * (-φML ((n : ℝ) * x + 1))) := by
    refine Summable.of_norm_bounded ((summable_nat_pow_mul_a_pow 2 (by norm_num)).mul_left 150) (fun n => ?_)
    have ht1 : 1 ≤ (n : ℝ) * x + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hx.le]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
      abs_of_nonneg (sq_nonneg (n : ℝ)), abs_neg]
    calc a ^ n * (n : ℝ) ^ 2 * |φML ((n : ℝ) * x + 1)|
        ≤ a ^ n * (n : ℝ) ^ 2 * 150 := mul_le_mul_of_nonneg_left (global_ML_bounds ht1).2.1 (by positivity)
      _ = 150 * ((n : ℝ) ^ 2 * a ^ n) := by ring
  have hderiv : HasDerivAt (fun z : ℝ => ∑' n : ℕ, (-a) ^ n * (n : ℝ) ^ 2 * (-φML ((n : ℝ) * z + 1)))
      (∑' n : ℕ, (-a) ^ n * (n : ℝ) ^ 3 * (-dφML ((n : ℝ) * x + 1))) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (z : ℝ) => (-a) ^ n * (n : ℝ) ^ 2 * (-φML ((n : ℝ) * z + 1)))
      (g' := fun (n : ℕ) (z : ℝ) => (-a) ^ n * (n : ℝ) ^ 3 * (-dφML ((n : ℝ) * z + 1)))
      hu hopen hpre (fun n y hy => ?_) (fun n y hy => ?_) hx hsumm0 hx
    · have hy0 : 0 < y := hy
      have hlin : HasDerivAt (fun z : ℝ => (n : ℝ) * z + 1) (n : ℝ) y := by
        simpa using ((hasDerivAt_id y).const_mul (n : ℝ)).add_const (1 : ℝ)
      have hcomp := ((hasDerivAt_φML (by linarith [mul_nonneg (Nat.cast_nonneg n) hy0.le])).neg).comp y hlin
      exact (hcomp.const_mul ((-a) ^ n * (n : ℝ) ^ 2)).congr_deriv (by ring)
    · have hy0 : 0 < y := hy
      have ht1 : 1 ≤ (n : ℝ) * y + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hy0.le]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
        abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3), abs_neg]
      calc a ^ n * (n : ℝ) ^ 3 * |dφML ((n : ℝ) * y + 1)|
          ≤ a ^ n * (n : ℝ) ^ 3 * 900 := mul_le_mul_of_nonneg_left (global_ML_bounds ht1).2.2 (by positivity)
        _ = 900 * ((n : ℝ) ^ 3 * a ^ n) := by ring
  exact hderiv

lemma continuousOn_F₂ : ContinuousOn F₂ (Icc (0 : ℝ) 1) := by
  have ha0 : 0 ≤ a := a_pos.le
  have hu : Summable (fun n : ℕ => 150 * ((n : ℝ) ^ 2 * a ^ n)) :=
    (summable_nat_pow_mul_a_pow 2 (by norm_num)).mul_left 150
  refine continuousOn_tsum (fun n => ?_) hu (fun n x hx => ?_)
  · intro x hx
    have ht0 : 0 < (n : ℝ) * x + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hx.1]
    have hlin : HasDerivAt (fun z : ℝ => (n : ℝ) * z + 1) (n : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).add_const (1 : ℝ)
    have hcomp := ((hasDerivAt_φML ht0).neg).comp x hlin
    exact (hcomp.const_mul ((-a) ^ n * (n : ℝ) ^ 2)).continuousAt.continuousWithinAt
  · have ht1 : 1 ≤ (n : ℝ) * x + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hx.1]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
      abs_of_nonneg (sq_nonneg (n : ℝ)), abs_neg]
    calc a ^ n * (n : ℝ) ^ 2 * |φML ((n : ℝ) * x + 1)|
        ≤ a ^ n * (n : ℝ) ^ 2 * 150 := mul_le_mul_of_nonneg_left (global_ML_bounds ht1).2.1 (by positivity)
      _ = 150 * ((n : ℝ) ^ 2 * a ^ n) := by ring

lemma f_eq_pi_div_a_mul_F₁ {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    f x = (Real.pi / a) * F₁ x := by
  have h1 : HasDerivAt (fun y : ℝ => G y 2) (f x) x := hasDerivAt_G_two hx
  have h2 : HasDerivAt (fun y : ℝ => (Real.pi / a) * F_ML y) ((Real.pi / a) * F₁ x) x :=
    (hasDerivAt_F_ML hx.1).const_mul (Real.pi / a)
  have hev : (fun y : ℝ => G y 2) =ᶠ[𝓝 x] (fun y : ℝ => (Real.pi / a) * F_ML y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact G_eq_pi_div_a_mul_E_ML hy two_pos
  exact (h1.congr_of_eventuallyEq hev.symm).unique h2

/-! ### Section 5: Positivity of F₂ 0, verified interval certificate for F₃ > 0, and main theorem -/

lemma F₂_zero_pos : 0 < F₂ 0 := by
  have ha0 : 0 ≤ a := a_pos.le
  have hφ1 : 0 < φML 1 := by
    unfold φML hML
    have hh1 : (2 : ℝ) ^ ((1 : ℝ) - 1) / Real.Gamma 1 = 1 := by simp [Real.Gamma_one]
    rw [hh1, one_mul, ψ₁_one, ψ_one]
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hγ := γ_bounds
    nlinarith
  have hsum_coeff : Summable (fun n : ℕ => -((-a) ^ n * (n : ℝ) ^ 2)) := by
    refine Summable.of_norm_bounded (summable_nat_pow_mul_a_pow 2 (by norm_num)) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
      abs_of_nonneg (sq_nonneg (n : ℝ)), mul_comm]
  have hF2_eq : F₂ 0 = φML 1 * ∑' n : ℕ, -((-a) ^ n * (n : ℝ) ^ 2) := by
    unfold F₂
    rw [← tsum_mul_left]
    congr 1; ext n; simp; ring
  rw [hF2_eq]
  refine mul_pos hφ1 ?_
  rw [← hsum_coeff.sum_add_tsum_nat_add 3]
  have hhead : ∑ n ∈ Finset.range 3, -((-a) ^ n * (n : ℝ) ^ 2) = 3 / 50 := by
    simp [Finset.sum_range_succ, a_eq]; norm_num
  have htail_bd : ∀ m : ℕ, ‖-((-a) ^ (m + 3) * ((m + 3 : ℕ) : ℝ) ^ 2)‖ ≤ (9 / 1000 : ℝ) * (1 / 5 : ℝ) ^ m := by
    intro m
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
      abs_of_nonneg (sq_nonneg _), a_eq]
    induction m with
    | zero => norm_num
    | succ m ih =>
        have hstep : (((m + 3 : ℕ) : ℝ) + 1) ^ 2 ≤ 2 * ((m + 3 : ℕ) : ℝ) ^ 2 := by
          have hm3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 3 by omega)
          nlinarith
        have hcast : ((m + 1 + 3 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ (1 / 10 : ℝ), pow_succ (1 / 5 : ℝ)]
        have hcast2 : (((m + 3) + 1 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast2]
        calc ((1 / 10 : ℝ) ^ (m + 3) * (1 / 10)) * (((m + 3 : ℕ) : ℝ) + 1) ^ 2
            ≤ ((1 / 10 : ℝ) ^ (m + 3) * (1 / 10)) * (2 * ((m + 3 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = ((1 / 10 : ℝ) ^ (m + 3) * ((m + 3 : ℕ) : ℝ) ^ 2) * (1 / 5) := by ring
          _ ≤ ((9 / 1000 : ℝ) * (1 / 5 : ℝ) ^ m) * (1 / 5) :=
              mul_le_mul_of_nonneg_right ih (by norm_num)
          _ = (9 / 1000 : ℝ) * ((1 / 5 : ℝ) ^ m * (1 / 5)) := by ring
  have hgeom : Summable (fun m : ℕ => (9 / 1000 : ℝ) * (1 / 5 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_abs : |∑' m : ℕ, -((-a) ^ (m + 3) * ((m + 3 : ℕ) : ℝ) ^ 2)| ≤ 9 / 800 := by
    have hsum_t : Summable (fun m : ℕ => -((-a) ^ (m + 3) * ((m + 3 : ℕ) : ℝ) ^ 2)) :=
      Summable.of_norm_bounded hgeom htail_bd
    have h1 : ‖∑' m : ℕ, -((-a) ^ (m + 3) * ((m + 3 : ℕ) : ℝ) ^ 2)‖ ≤
        ∑' m : ℕ, (9 / 1000 : ℝ) * (1 / 5 : ℝ) ^ m :=
      (norm_tsum_le_tsum_norm hsum_t.norm).trans (Summable.tsum_le_tsum htail_bd hsum_t.norm hgeom)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), Real.norm_eq_abs] at h1
    linarith
  have htail_ge : -(9 / 800 : ℝ) ≤ ∑' m : ℕ, -((-a) ^ (m + 3) * ((m + 3 : ℕ) : ℝ) ^ 2) :=
    (abs_le.mp htail_abs).1
  linarith

/-! ### Telescoping series helpers for ψ, ψ₁, ψ₂ interval bounds -/

lemma hasSum_tele2 {c : ℝ} (hc : 0 < c) :
    HasSum (fun k : ℕ => 1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1))) (1 / c) := by
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1))) =
      1 / c - 1 / (c + (N : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]; push_cast
        have h1 : c + (N : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have h2 : c + ((N : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have h3 : c + (N : ℝ) + 1 = c + ((N : ℝ) + 1) := by ring
        rw [h3]; field_simp [h1, h2]; ring
  have hsum : Summable (fun k : ℕ => 1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (summable_inv_add_sq hc)
    have hck : 0 < c + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hck) (by nlinarith)
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, 1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1)))
      atTop (𝓝 (1 / c)) := by
    simp_rw [hpart]
    have h0 : Tendsto (fun N : ℕ => 1 / (c + (N : ℝ))) atTop (𝓝 0) := by
      have h1 := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ c (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa [Function.comp_def, one_div] using h1
    simpa using tendsto_const_nhds.sub h0
  have hval : (∑' k : ℕ, 1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1))) = 1 / c :=
    tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend
  have hs := hsum.hasSum
  rwa [hval] at hs

lemma hasSum_tele3 {c : ℝ} (hc : 0 < c) :
    HasSum (fun k : ℕ => 1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1) * (c + (k : ℝ) + 2)))
      (1 / (2 * c * (c + 1))) := by
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1) * (c + (k : ℝ) + 2))) =
      1 / (2 * c * (c + 1)) - 1 / (2 * (c + (N : ℝ)) * (c + (N : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]; push_cast
        have h1 : c + (N : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have h2 : c + (N : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have h3 : c + (N : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have he1 : c + ((N : ℝ) + 1) = c + (N : ℝ) + 1 := by ring
        have he2 : c + (N : ℝ) + 1 + 1 = c + (N : ℝ) + 2 := by ring
        rw [he1, he2]; field_simp [h1, h2, h3]; ring
  have hsum : Summable (fun k : ℕ => 1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1) * (c + (k : ℝ) + 2))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (summable_inv_add_cube hc)
    have hck : 0 < c + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le (pow_pos hck 3) (by nlinarith [sq_nonneg (c + (k : ℝ))])
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, 1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1) * (c + (k : ℝ) + 2)))
      atTop (𝓝 (1 / (2 * c * (c + 1)))) := by
    simp_rw [hpart]
    have h0 : Tendsto (fun N : ℕ => 1 / (2 * (c + (N : ℝ)) * (c + (N : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => 1 / (c + (N : ℝ))) atTop (𝓝 0) := by
        have := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ c (tendsto_natCast_atTop_atTop (R := ℝ)))
        simpa [Function.comp_def, one_div] using this
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) h1
      have hN : 0 < c + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
      exact one_div_le_one_div_of_le hN (by nlinarith)
    simpa using tendsto_const_nhds.sub h0
  have hval : (∑' k : ℕ, 1 / ((c + (k : ℝ)) * (c + (k : ℝ) + 1) * (c + (k : ℝ) + 2))) = 1 / (2 * c * (c + 1)) :=
    tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend
  have hs := hsum.hasSum
  rwa [hval] at hs

lemma exp_ge_poly3 (y : ℝ) : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have hf1 : ∀ x : ℝ, 0 ≤ Real.exp x - (1 + x) := fun x => by linarith [Real.add_one_le_exp x]
  have hsq : ∀ x : ℝ, HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
    intro x
    have hm : HasDerivAt (fun u : ℝ => u * u) (1 * x + x * 1) x := (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hr : (fun u : ℝ => u * u) = (fun u : ℝ => u ^ 2) := by ext u; ring
    rw [hr] at hm; exact hm.congr_deriv (by ring)
  have hcu : ∀ x : ℝ, HasDerivAt (fun u : ℝ => u ^ 3) (3 * x ^ 2) x := by
    intro x
    have hm : HasDerivAt (fun u : ℝ => u ^ 2 * u) (2 * x * x + x ^ 2 * 1) x := (hsq x).mul (hasDerivAt_id x)
    have hr : (fun u : ℝ => u ^ 2 * u) = (fun u : ℝ => u ^ 3) := by ext u; ring
    rw [hr] at hm; exact hm.congr_deriv (by ring)
  set f₂ : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2)
  have hf2_d : ∀ x : ℝ, HasDerivAt f₂ (Real.exp x - (1 + x)) x := by
    intro x
    have hp : HasDerivAt (fun u : ℝ => 1 + u + u ^ 2 / 2) (1 + x) x :=
      (((hasDerivAt_id x).const_add (1 : ℝ)).add ((hsq x).div_const 2)).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp x).sub hp
  have hf2_mono : Monotone f₂ :=
    monotone_of_deriv_nonneg (fun x => (hf2_d x).differentiableAt) (fun x => by rw [(hf2_d x).deriv]; exact hf1 x)
  have hf2_zero : f₂ 0 = 0 := by simp [f₂]
  set f₃ : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)
  have hf3_d : ∀ x : ℝ, HasDerivAt f₃ (f₂ x) x := by
    intro x
    have hp : HasDerivAt (fun u : ℝ => 1 + u + u ^ 2 / 2 + u ^ 3 / 6) (1 + x + x ^ 2 / 2) x :=
      ((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hsq x).div_const 2)).add ((hcu x).div_const 6)).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp x).sub hp
  have hf3_zero : f₃ 0 = 0 := by simp [f₃]
  by_cases hy : 0 ≤ y
  · have hmono : MonotoneOn f₃ (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hf3_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hf3_d x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
      rw [(hf3_d x).deriv, ← hf2_zero]
      exact hf2_mono (le_of_lt (by simpa [interior_Ici] using hx))
    have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
    rw [hf3_zero] at this; unfold f₃ at this; linarith
  · have hy' : y ≤ 0 := le_of_not_ge hy
    have hanti : AntitoneOn f₃ (Iic (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) (fun x _ => (hf3_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hf3_d x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
      rw [(hf3_d x).deriv, ← hf2_zero]
      exact hf2_mono (le_of_lt (by simpa [interior_Iic] using hx))
    have := hanti (mem_Iic.mpr hy') (mem_Iic.mpr le_rfl) hy'
    rw [hf3_zero] at this; unfold f₃ at this; linarith

lemma log_Gamma_tangent_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Real.log (Real.Gamma c) + ψ c * (t - c) ≤ Real.log (Real.Gamma t) := by
  by_cases hct : c = t
  · subst hct; simp
  · rcases lt_or_gt_of_ne hct with hlt | hgt
    · have h := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt hc ht hlt (hasDerivAt_log_Gamma hc)
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, le_div_iff₀ (sub_pos.mpr hlt)] at h
      linarith
    · have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt ht hc hgt (hasDerivAt_log_Gamma hc)
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, div_le_iff₀ (sub_pos.mpr hgt)] at h
      linarith

lemma Gamma_tangent_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Real.Gamma c * Real.exp (ψ c * (t - c)) ≤ Real.Gamma t := by
  have h1 := log_Gamma_tangent_le hc ht
  have h2 := Real.exp_le_exp.mpr h1
  rw [Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hc), Real.exp_log (Real.Gamma_pos_of_pos ht)] at h2
  exact h2

lemma Gamma_le_tent {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    Real.Gamma t ≤ 1 - 2 * min (t - 1) (2 - t) * (1137 / 10000 : ℝ) := by
  have hG32 : Real.Gamma (3 / 2) < 8863 / 10000 := Gamma_three_halves_bounds.2
  by_cases hmid : t ≤ 3 / 2
  · have hmin : min (t - 1) (2 - t) = t - 1 := min_eq_left (by linarith)
    rw [hmin]
    set a1 : ℝ := 1 - 2 * (t - 1)
    set b1 : ℝ := 2 * (t - 1)
    have ha1 : 0 ≤ a1 := by simp only [a1]; linarith
    have hb1 : 0 ≤ b1 := by simp only [b1]; linarith
    have hab : a1 + b1 = 1 := by simp only [a1, b1]; ring
    have hpt : a1 • (1 : ℝ) + b1 • (3 / 2 : ℝ) = t := by simp only [a1, b1, smul_eq_mul]; ring
    have hcv := Real.convexOn_Gamma.2 (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 3 / 2 by norm_num) ha1 hb1 hab
    rw [hpt, smul_eq_mul, smul_eq_mul, Real.Gamma_one] at hcv
    nlinarith
  · have hmid' : 3 / 2 ≤ t := le_of_not_ge hmid
    have hmin : min (t - 1) (2 - t) = 2 - t := min_eq_right (by linarith)
    rw [hmin]
    set a1 : ℝ := 2 * (2 - t)
    set b1 : ℝ := 1 - 2 * (2 - t)
    have ha1 : 0 ≤ a1 := by simp only [a1]; linarith
    have hb1 : 0 ≤ b1 := by simp only [b1]; linarith
    have hab : a1 + b1 = 1 := by simp only [a1, b1]; ring
    have hpt : a1 • (3 / 2 : ℝ) + b1 • (2 : ℝ) = t := by simp only [a1, b1, smul_eq_mul]; ring
    have hcv := Real.convexOn_Gamma.2 (show (0 : ℝ) < 3 / 2 by norm_num) (show (0 : ℝ) < 2 by norm_num) ha1 hb1 hab
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hpt, smul_eq_mul, smul_eq_mul, hG2] at hcv
    nlinarith

/-! ### Verified fixed-point ℤ interval arithmetic at scale S = 1000000 -/

def S : ℤ := 1000000

def divFloor (a b : ℤ) : ℤ := a / b

def divCeil (a b : ℤ) : ℤ := -((-a) / b)

def InIv (I : ℤ × ℤ) (v : ℝ) : Prop :=
  (I.1 : ℝ) / (S : ℝ) ≤ v ∧ v ≤ (I.2 : ℝ) / (S : ℝ)

lemma S_pos_int : (0 : ℤ) < S := by decide

lemma S_pos_real : (0 : ℝ) < (S : ℝ) := by norm_num [S]

lemma divFloor_le {a b : ℤ} (hb : 0 < b) : (divFloor a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have h1 : b * (a / b) ≤ a := by linarith [Int.mul_ediv_add_emod a b, Int.emod_nonneg a hb.ne']
  have h1' : (b : ℝ) * (divFloor a b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ))]; linarith

lemma le_divCeil {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
  have h1 : b * ((-a) / b) ≤ -a := by linarith [Int.mul_ediv_add_emod (-a) b, Int.emod_nonneg (-a) hb.ne']
  have h2 : a ≤ b * (-((-a) / b)) := by linarith
  have h2' : (a : ℝ) ≤ (b : ℝ) * (divCeil a b : ℝ) := by exact_mod_cast h2
  rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ))]; linarith

lemma max_div_pos {a b c : ℝ} (hc : 0 < c) : max a b / c = max (a / c) (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hc.le)]

lemma min_div_pos {a b c : ℝ} (hc : 0 < c) : min a b / c = min (a / c) (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hc.le)]

def addIv (A B : ℤ × ℤ) : ℤ × ℤ := (A.1 + B.1, A.2 + B.2)

def subIv (A B : ℤ × ℤ) : ℤ × ℤ := (A.1 - B.2, A.2 - B.1)

def mulIv (A B : ℤ × ℤ) : ℤ × ℤ :=
  let p1 := A.1 * B.1
  let p2 := A.1 * B.2
  let p3 := A.2 * B.1
  let p4 := A.2 * B.2
  (divFloor (min (min p1 p2) (min p3 p4)) S, divCeil (max (max p1 p2) (max p3 p4)) S)

def divPosIv (A B : ℤ × ℤ) : ℤ × ℤ :=
  let lo := if 0 ≤ A.1 then divFloor (A.1 * S) B.2 else divFloor (A.1 * S) B.1
  let hi := if 0 ≤ A.2 then divCeil (A.2 * S) B.1 else divCeil (A.2 * S) B.2
  (lo, hi)

lemma addIv_sound {A B : ℤ × ℤ} {u v : ℝ} (hA : InIv A u) (hB : InIv B v) :
    InIv (addIv A B) (u + v) := by
  constructor <;> simp only [addIv, Int.cast_add, add_div] <;> linarith [hA.1, hA.2, hB.1, hB.2]

lemma subIv_sound {A B : ℤ × ℤ} {u v : ℝ} (hA : InIv A u) (hB : InIv B v) :
    InIv (subIv A B) (u - v) := by
  constructor <;> simp only [subIv, Int.cast_sub, sub_div] <;> linarith [hA.1, hA.2, hB.1, hB.2]

lemma mulIv_sound {A B : ℤ × ℤ} {u v : ℝ} (hA : InIv A u) (hB : InIv B v) :
    InIv (mulIv A B) (u * v) := by
  set a1 : ℝ := (A.1 : ℝ) / (S : ℝ)
  set a2 : ℝ := (A.2 : ℝ) / (S : ℝ)
  set b1 : ℝ := (B.1 : ℝ) / (S : ℝ)
  set b2 : ℝ := (B.2 : ℝ) / (S : ℝ)
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hcorners_lo : min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ u * v := by
    by_cases hv : 0 ≤ v
    · have h1 : a1 * v ≤ u * v := mul_le_mul_of_nonneg_right hA.1 hv
      by_cases ha1 : 0 ≤ a1
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans ((mul_le_mul_of_nonneg_left hB.1 ha1).trans h1)
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans ((mul_le_mul_of_nonpos_left hB.2 (le_of_not_ge ha1)).trans h1)
    · have hv' : v ≤ 0 := le_of_not_ge hv
      have h1 : a2 * v ≤ u * v := mul_le_mul_of_nonpos_right hA.2 hv'
      by_cases ha2 : 0 ≤ a2
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans ((mul_le_mul_of_nonneg_left hB.1 ha2).trans h1)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans ((mul_le_mul_of_nonpos_left hB.2 (le_of_not_ge ha2)).trans h1)
  have hcorners_hi : u * v ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
    by_cases hv : 0 ≤ v
    · have h1 : u * v ≤ a2 * v := mul_le_mul_of_nonneg_right hA.2 hv
      by_cases ha2 : 0 ≤ a2
      · exact h1.trans ((mul_le_mul_of_nonneg_left hB.2 ha2).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact h1.trans ((mul_le_mul_of_nonpos_left hB.1 (le_of_not_ge ha2)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · have hv' : v ≤ 0 := le_of_not_ge hv
      have h1 : u * v ≤ a1 * v := mul_le_mul_of_nonpos_right hA.1 hv'
      by_cases ha1 : 0 ≤ a1
      · exact h1.trans ((mul_le_mul_of_nonneg_left hB.2 ha1).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · exact h1.trans ((mul_le_mul_of_nonpos_left hB.1 (le_of_not_ge ha1)).trans ((le_max_left _ _).trans (le_max_left _ _)))
  set m := min (min (A.1 * B.1) (A.1 * B.2)) (min (A.2 * B.1) (A.2 * B.2))
  set M := max (max (A.1 * B.1) (A.1 * B.2)) (max (A.2 * B.1) (A.2 * B.2))
  have hm_eq : (m : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) := by
    have h1 : (m : ℝ) ≤ (A.1 * B.1 : ℤ) := by exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (m : ℝ) ≤ (A.1 * B.2 : ℤ) := by exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
    have h3 : (m : ℝ) ≤ (A.2 * B.1 : ℤ) := by exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
    have h4 : (m : ℝ) ≤ (A.2 * B.2 : ℤ) := by exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
    · simp only [a1, a2, b1, b2, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (by push_cast at *; linarith) (mul_pos hS hS).le
  have hM_eq : max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) ≤ (M : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    have h1 : ((A.1 * B.1 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    have h2 : ((A.1 * B.2 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    have h3 : ((A.2 * B.1 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    have h4 : ((A.2 * B.2 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
    · simp only [a1, a2, b1, b2, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (by push_cast at *; linarith) (mul_pos hS hS).le
  constructor
  · simp only [mulIv]
    calc (divFloor m S : ℝ) / (S : ℝ)
        ≤ ((m : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right (divFloor_le S_pos_int) hS.le
      _ = (m : ℝ) / ((S : ℝ) * (S : ℝ)) := by rw [div_div]
      _ ≤ u * v := hm_eq.trans hcorners_lo
  · simp only [mulIv]
    calc u * v
        ≤ (M : ℝ) / ((S : ℝ) * (S : ℝ)) := hcorners_hi.trans hM_eq
      _ = ((M : ℝ) / (S : ℝ)) / (S : ℝ) := by rw [div_div]
      _ ≤ (divCeil M S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (le_divCeil S_pos_int) hS.le

lemma divPosIv_sound {A B : ℤ × ℤ} {u v : ℝ} (hA : InIv A u) (hB : InIv B v) (hBpos : 0 < B.1) :
    InIv (divPosIv A B) (u / v) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hB1_pos : (0 : ℝ) < (B.1 : ℝ) := by exact_mod_cast hBpos
  have hv_pos : 0 < v := lt_of_lt_of_le (div_pos hB1_pos hS) hB.1
  have hB2_pos : (0 : ℝ) < (B.2 : ℝ) := by
    have : (0 : ℝ) < (B.2 : ℝ) / (S : ℝ) := lt_of_lt_of_le hv_pos hB.2
    exact (div_pos_iff_of_pos_right hS).mp this
  have hB2_int : (0 : ℤ) < B.2 := by exact_mod_cast hB2_pos
  constructor
  · simp only [divPosIv]
    split_ifs with hA1
    · have hA1r : (0 : ℝ) ≤ (A.1 : ℝ) := by exact_mod_cast hA1
      calc (divFloor (A.1 * S) B.2 : ℝ) / (S : ℝ)
          ≤ (((A.1 * S : ℤ) : ℝ) / (B.2 : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right (divFloor_le hB2_int) hS.le
        _ = ((A.1 : ℝ) / (S : ℝ)) / ((B.2 : ℝ) / (S : ℝ)) := by
            push_cast; field_simp [hS.ne', hB2_pos.ne']
        _ ≤ u / ((B.2 : ℝ) / (S : ℝ)) := div_le_div_of_nonneg_right hA.1 (div_pos hB2_pos hS).le
        _ ≤ u / v := div_le_div_of_nonneg_left (le_trans (div_nonneg hA1r hS.le) hA.1) hv_pos hB.2
    · have hA1r : (A.1 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hA1
      calc (divFloor (A.1 * S) B.1 : ℝ) / (S : ℝ)
          ≤ (((A.1 * S : ℤ) : ℝ) / (B.1 : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right (divFloor_le hBpos) hS.le
        _ = ((A.1 : ℝ) / (S : ℝ)) / ((B.1 : ℝ) / (S : ℝ)) := by
            push_cast; field_simp [hS.ne', hB1_pos.ne']
        _ ≤ ((A.1 : ℝ) / (S : ℝ)) / v := by
            have hinv : v⁻¹ ≤ ((B.1 : ℝ) / (S : ℝ))⁻¹ := inv_anti₀ (div_pos hB1_pos hS) hB.1
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonpos_left hinv (div_nonpos_of_nonpos_of_nonneg hA1r hS.le)
        _ ≤ u / v := div_le_div_of_nonneg_right hA.1 hv_pos.le
  · simp only [divPosIv]
    split_ifs with hA2
    · have hA2r : (0 : ℝ) ≤ (A.2 : ℝ) := by exact_mod_cast hA2
      calc u / v
          ≤ ((A.2 : ℝ) / (S : ℝ)) / v := div_le_div_of_nonneg_right hA.2 hv_pos.le
        _ ≤ ((A.2 : ℝ) / (S : ℝ)) / ((B.1 : ℝ) / (S : ℝ)) :=
            div_le_div_of_nonneg_left (div_nonneg hA2r hS.le) (div_pos hB1_pos hS) hB.1
        _ = (((A.2 * S : ℤ) : ℝ) / (B.1 : ℝ)) / (S : ℝ) := by
            push_cast; field_simp [hS.ne', hB1_pos.ne']
        _ ≤ (divCeil (A.2 * S) B.1 : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (le_divCeil hBpos) hS.le
    · have hA2r : (A.2 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hA2
      calc u / v
          ≤ ((A.2 : ℝ) / (S : ℝ)) / v := div_le_div_of_nonneg_right hA.2 hv_pos.le
        _ ≤ ((A.2 : ℝ) / (S : ℝ)) / ((B.2 : ℝ) / (S : ℝ)) := by
            have hinv : ((B.2 : ℝ) / (S : ℝ))⁻¹ ≤ v⁻¹ := inv_anti₀ hv_pos hB.2
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonpos_left hinv (div_nonpos_of_nonpos_of_nonneg hA2r hS.le)
        _ = (((A.2 * S : ℤ) : ℝ) / (B.2 : ℝ)) / (S : ℝ) := by
            push_cast; field_simp [hS.ne', hB2_pos.ne']
        _ ≤ (divCeil (A.2 * S) B.2 : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (le_divCeil hB2_int) hS.le

def expNonnegIv (U : ℤ × ℤ) : ℤ × ℤ :=
  let u1 := U.1
  let u2 := U.2
  let lo := S + u1 + divFloor (u1 * u1) (2 * S) + divFloor (u1 * u1 * u1) (6 * S * S) +
    divFloor (u1 * u1 * u1 * u1) (24 * S * S * S)
  let hi := S + u2 + divCeil (u2 * u2) (2 * S) + divCeil (u2 * u2 * u2) (6 * S * S) +
    divCeil (u2 * u2 * u2 * u2) (24 * S * S * S) + divCeil (u2 * u2 * u2 * u2 * u2) (100 * S * S * S * S)
  (lo, hi)

lemma expNonnegIv_sound {U : ℤ × ℤ} {x : ℝ} (hU : InIv U x) (h0 : 0 ≤ U.1) (h1 : U.2 ≤ S) :
    InIv (expNonnegIv U) (Real.exp x) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  set x1 : ℝ := (U.1 : ℝ) / (S : ℝ)
  set x2 : ℝ := (U.2 : ℝ) / (S : ℝ)
  have hx1_nn : 0 ≤ x1 := div_nonneg (by exact_mod_cast h0) hS.le
  have hx2_le1 : x2 ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast h1)
  have hx2_nn : 0 ≤ x2 := hx1_nn.trans (hU.1.trans hU.2)
  constructor
  · have hpoly : 1 + x1 + x1 ^ 2 / 2 + x1 ^ 3 / 6 + x1 ^ 4 / 24 ≤ Real.exp x1 := by
      have h := Real.sum_le_exp_of_nonneg hx1_nn 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hmon : Real.exp x1 ≤ Real.exp x := Real.exp_le_exp.mpr hU.1
    have hd2 : (divFloor (U.1 * U.1) (2 * S) : ℝ) / (S : ℝ) ≤ x1 ^ 2 / 2 := by
      have h := divFloor_le (a := U.1 * U.1) (b := 2 * S) (by decide)
      calc (divFloor (U.1 * U.1) (2 * S) : ℝ) / (S : ℝ)
          ≤ (((U.1 * U.1 : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right h hS.le
        _ = x1 ^ 2 / 2 := by simp only [x1]; push_cast; field_simp [hS.ne']
    have hd3 : (divFloor (U.1 * U.1 * U.1) (6 * S * S) : ℝ) / (S : ℝ) ≤ x1 ^ 3 / 6 := by
      have h := divFloor_le (a := U.1 * U.1 * U.1) (b := 6 * S * S) (by decide)
      calc (divFloor (U.1 * U.1 * U.1) (6 * S * S) : ℝ) / (S : ℝ)
          ≤ (((U.1 * U.1 * U.1 : ℤ) : ℝ) / ((6 * S * S : ℤ) : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right h hS.le
        _ = x1 ^ 3 / 6 := by simp only [x1]; push_cast; field_simp [hS.ne']
    have hd4 : (divFloor (U.1 * U.1 * U.1 * U.1) (24 * S * S * S) : ℝ) / (S : ℝ) ≤ x1 ^ 4 / 24 := by
      have h := divFloor_le (a := U.1 * U.1 * U.1 * U.1) (b := 24 * S * S * S) (by decide)
      calc (divFloor (U.1 * U.1 * U.1 * U.1) (24 * S * S * S) : ℝ) / (S : ℝ)
          ≤ (((U.1 * U.1 * U.1 * U.1 : ℤ) : ℝ) / ((24 * S * S * S : ℤ) : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right h hS.le
        _ = x1 ^ 4 / 24 := by simp only [x1]; push_cast; field_simp [hS.ne']
    simp only [expNonnegIv]
    push_cast
    rw [add_div, add_div, add_div, add_div, div_self hS.ne']
    linarith
  · have hpoly : Real.exp x2 ≤ 1 + x2 + x2 ^ 2 / 2 + x2 ^ 3 / 6 + x2 ^ 4 / 24 + x2 ^ 5 / 100 := by
      have h := Real.exp_bound' hx2_nn hx2_le1 (n := 5) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hmon : Real.exp x ≤ Real.exp x2 := Real.exp_le_exp.mpr hU.2
    have hu2 : x2 ^ 2 / 2 ≤ (divCeil (U.2 * U.2) (2 * S) : ℝ) / (S : ℝ) := by
      have h := le_divCeil (a := U.2 * U.2) (b := 2 * S) (by decide)
      calc x2 ^ 2 / 2
          = (((U.2 * U.2 : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ)) / (S : ℝ) := by
            simp only [x2]; push_cast; field_simp [hS.ne']
        _ ≤ (divCeil (U.2 * U.2) (2 * S) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h hS.le
    have hu3 : x2 ^ 3 / 6 ≤ (divCeil (U.2 * U.2 * U.2) (6 * S * S) : ℝ) / (S : ℝ) := by
      have h := le_divCeil (a := U.2 * U.2 * U.2) (b := 6 * S * S) (by decide)
      calc x2 ^ 3 / 6
          = (((U.2 * U.2 * U.2 : ℤ) : ℝ) / ((6 * S * S : ℤ) : ℝ)) / (S : ℝ) := by
            simp only [x2]; push_cast; field_simp [hS.ne']
        _ ≤ (divCeil (U.2 * U.2 * U.2) (6 * S * S) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h hS.le
    have hu4 : x2 ^ 4 / 24 ≤ (divCeil (U.2 * U.2 * U.2 * U.2) (24 * S * S * S) : ℝ) / (S : ℝ) := by
      have h := le_divCeil (a := U.2 * U.2 * U.2 * U.2) (b := 24 * S * S * S) (by decide)
      calc x2 ^ 4 / 24
          = (((U.2 * U.2 * U.2 * U.2 : ℤ) : ℝ) / ((24 * S * S * S : ℤ) : ℝ)) / (S : ℝ) := by
            simp only [x2]; push_cast; field_simp [hS.ne']
        _ ≤ (divCeil (U.2 * U.2 * U.2 * U.2) (24 * S * S * S) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h hS.le
    have hu5 : x2 ^ 5 / 100 ≤ (divCeil (U.2 * U.2 * U.2 * U.2 * U.2) (100 * S * S * S * S) : ℝ) / (S : ℝ) := by
      have h := le_divCeil (a := U.2 * U.2 * U.2 * U.2 * U.2) (b := 100 * S * S * S * S) (by decide)
      calc x2 ^ 5 / 100
          = (((U.2 * U.2 * U.2 * U.2 * U.2 : ℤ) : ℝ) / ((100 * S * S * S * S : ℤ) : ℝ)) / (S : ℝ) := by
            simp only [x2]; push_cast; field_simp [hS.ne']
        _ ≤ (divCeil (U.2 * U.2 * U.2 * U.2 * U.2) (100 * S * S * S * S) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right h hS.le
    simp only [expNonnegIv]
    push_cast
    rw [add_div, add_div, add_div, add_div, add_div, div_self hS.ne']
    linarith

def expLbSigned (x : ℤ) : ℤ :=
  S + x + divFloor (x * x) (2 * S) + divFloor (x * x * x) (6 * S * S)

lemma expLbSigned_sound {x : ℤ} {y : ℝ} (hxy : (x : ℝ) / (S : ℝ) ≤ y) :
    (expLbSigned x : ℝ) / (S : ℝ) ≤ Real.exp y := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  set x0 : ℝ := (x : ℝ) / (S : ℝ)
  have hd2 : (divFloor (x * x) (2 * S) : ℝ) / (S : ℝ) ≤ x0 ^ 2 / 2 := by
    have h := divFloor_le (a := x * x) (b := 2 * S) (by decide)
    calc (divFloor (x * x) (2 * S) : ℝ) / (S : ℝ)
        ≤ (((x * x : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right h hS.le
      _ = x0 ^ 2 / 2 := by simp only [x0]; push_cast; field_simp [hS.ne']
  have hd3 : (divFloor (x * x * x) (6 * S * S) : ℝ) / (S : ℝ) ≤ x0 ^ 3 / 6 := by
    have h := divFloor_le (a := x * x * x) (b := 6 * S * S) (by decide)
    calc (divFloor (x * x * x) (6 * S * S) : ℝ) / (S : ℝ)
        ≤ (((x * x * x : ℤ) : ℝ) / ((6 * S * S : ℤ) : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right h hS.le
      _ = x0 ^ 3 / 6 := by simp only [x0]; push_cast; field_simp [hS.ne']
  have hpoly : 1 + x0 + x0 ^ 2 / 2 + x0 ^ 3 / 6 ≤ Real.exp x0 := exp_ge_poly3 x0
  have hmon : Real.exp x0 ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  simp only [expLbSigned]
  push_cast
  rw [add_div, add_div, add_div, div_self hS.ne']
  linarith

def pow2ShiftIv (T : ℤ × ℤ) : ℤ × ℤ :=
  let m : ℕ := ((T.1 - S) / S).toNat
  let r1 := T.1 - S - (m : ℤ) * S
  let r2 := T.2 - S - (m : ℤ) * S
  let u1 := divFloor (r1 * 693147) S
  let u2 := divCeil (r2 * 693148) S
  let e := expNonnegIv (u1, u2)
  let scale : ℤ := (2 : ℤ) ^ m
  (e.1 * scale, e.2 * scale)

lemma pow2ShiftIv_sound {T : ℤ × ℤ} {t : ℝ} (hT : InIv T t)
    (h1 : S ≤ T.1) (hw : T.2 - T.1 ≤ S / 5) :
    InIv (pow2ShiftIv T) ((2 : ℝ) ^ (t - 1)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  set m : ℕ := ((T.1 - S) / S).toNat
  have hq_nn : 0 ≤ (T.1 - S) / S := Int.ediv_nonneg (by omega) S_pos_int.le
  have hm_eq : (m : ℤ) = (T.1 - S) / S := Int.toNat_of_nonneg hq_nn
  set r1 : ℤ := T.1 - S - (m : ℤ) * S
  set r2 : ℤ := T.2 - S - (m : ℤ) * S
  have hT12 : T.1 ≤ T.2 := by
    have : (T.1 : ℝ) ≤ (T.2 : ℝ) := (div_le_div_iff_of_pos_right hS).mp (hT.1.trans hT.2)
    exact_mod_cast this
  have hr1_nn : 0 ≤ r1 := by
    have hrem := Int.emod_nonneg (T.1 - S) S_pos_int.ne'
    have hdiv := Int.mul_ediv_add_emod (T.1 - S) S
    simp only [r1, hm_eq]; linarith
  have hr1_lt : r1 < S := by
    have hrem := Int.emod_lt_of_pos (T.1 - S) S_pos_int
    have hdiv := Int.mul_ediv_add_emod (T.1 - S) S
    simp only [r1, hm_eq]; linarith
  have hr2_le : r2 ≤ S + S / 5 := by simp only [r2, r1] at *; omega
  set r : ℝ := t - 1 - (m : ℝ)
  have hr_iv : InIv (r1, r2) r := by
    constructor <;> simp only [r1, r2, r] <;> push_cast <;>
      rw [sub_div, sub_div, div_self hS.ne', mul_div_cancel_right₀ _ hS.ne'] <;> linarith [hT.1, hT.2]
  have hlog2_lo : (693147 : ℝ) / (S : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num [S]; linarith
  have hlog2_hi : Real.log 2 ≤ (693148 : ℝ) / (S : ℝ) := by
    have := Real.log_two_lt_d9; norm_num [S]; linarith
  set u1 : ℤ := divFloor (r1 * 693147) S
  set u2 : ℤ := divCeil (r2 * 693148) S
  have hu1_nn : 0 ≤ u1 := Int.ediv_nonneg (by positivity) S_pos_int.le
  have hu2_le : u2 ≤ S := by
    have hr2' : r2 ≤ 1200000 := by simp only [S] at hr2_le; omega
    have hprod : r2 * 693148 ≤ 1200000 * 693148 := by nlinarith
    have hceil : divCeil (r2 * 693148) S ≤ divCeil (1200000 * 693148) S := by
      simp only [divCeil]
      have hneg : -(1200000 * 693148) ≤ -(r2 * 693148) := by omega
      have := Int.ediv_le_ediv S_pos_int hneg
      omega
    have hc : divCeil (1200000 * 693148) S ≤ S := by decide
    exact hceil.trans hc
  have hu_iv : InIv (u1, u2) (r * Real.log 2) := by
    have hr_nn : 0 ≤ r := le_trans (div_nonneg (by exact_mod_cast hr1_nn) hS.le) hr_iv.1
    constructor
    · calc (u1 : ℝ) / (S : ℝ)
          ≤ (((r1 * 693147 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right (divFloor_le S_pos_int) hS.le
        _ = ((r1 : ℝ) / (S : ℝ)) * ((693147 : ℝ) / (S : ℝ)) := by push_cast; ring
        _ ≤ r * Real.log 2 := mul_le_mul hr_iv.1 hlog2_lo (by positivity) hr_nn
    · calc r * Real.log 2
          ≤ ((r2 : ℝ) / (S : ℝ)) * ((693148 : ℝ) / (S : ℝ)) :=
            mul_le_mul hr_iv.2 hlog2_hi (Real.log_pos (by norm_num)).le
              (div_nonneg (by exact_mod_cast (hr1_nn.trans (show r1 ≤ r2 by simp only [r1, r2]; omega))) hS.le)
        _ = (((r2 * 693148 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ (u2 : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (le_divCeil S_pos_int) hS.le
  have he_iv := expNonnegIv_sound hu_iv hu1_nn hu2_le
  have hpow_eq : (2 : ℝ) ^ (t - 1) = Real.exp (r * Real.log 2) * (2 : ℝ) ^ m := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.rpow_natCast (2 : ℝ) m, Real.rpow_def_of_pos two_pos,
      ← Real.exp_add]
    congr 1; simp only [r]; ring
  rw [hpow_eq]
  constructor <;> simp only [pow2ShiftIv] <;> push_cast <;> rw [mul_div_right_comm]
  · exact mul_le_mul_of_nonneg_right he_iv.1 (by positivity)
  · exact mul_le_mul_of_nonneg_right he_iv.2 (by positivity)

def gammaPtUb (t : ℤ) : ℤ :=
  let d := min (t - S) (2 * S - t)
  S - divFloor (2 * d * 113700) S

def gammaUnitIv (T : ℤ × ℤ) : ℤ × ℤ :=
  let y1 := divFloor (-577900 * (T.2 - S)) S
  let lb1 := expLbSigned y1
  let slope2 := if T.1 ≤ 1500000 then (36900 : ℤ) else 35800
  let y2 := divFloor (slope2 * (T.1 - 1500000)) S
  let lb2 := divFloor (886200 * expLbSigned y2) S
  let y3 := divFloor (423100 * (T.1 - 2 * S)) S
  let lb3 := expLbSigned y3
  let lo := max lb1 (max lb2 lb3)
  let hi := max (gammaPtUb T.1) (gammaPtUb T.2)
  (lo, hi)

lemma gammaUnitIv_pos {T : ℤ × ℤ} (h1 : S ≤ T.1) (h12 : T.1 ≤ T.2) (h2 : T.2 ≤ 2 * S) :
    0 < (gammaUnitIv T).1 := by
  simp only [gammaUnitIv]
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  have hd : T.2 - S ≤ S := by omega
  have hy1_ge : -577900 ≤ divFloor (-577900 * (T.2 - S)) S := by
    have hmul : -577900 * S ≤ -577900 * (T.2 - S) := by nlinarith
    have hdiv := Int.ediv_le_ediv S_pos_int hmul
    have hsimp : (-577900 * S) / S = -577900 := by decide
    simp only [divFloor]; linarith
  set y1 := divFloor (-577900 * (T.2 - S)) S
  have hy1_le : y1 ≤ 0 := by
    have hmul : -577900 * (T.2 - S) ≤ 0 := by nlinarith
    have := Int.ediv_le_ediv S_pos_int hmul
    simpa [y1, divFloor] using this
  have hsq_nn : 0 ≤ divFloor (y1 * y1) (2 * S) := Int.ediv_nonneg (mul_self_nonneg y1) (by decide)
  have hcu_ge : -100000 ≤ divFloor (y1 * y1 * y1) (6 * S * S) := by
    have h1 : (-600000 : ℤ) ≤ y1 := by omega
    have hsq : y1 * y1 ≤ 360000000000 := by nlinarith
    have hcu : -216000000000000000 ≤ y1 * y1 * y1 := by nlinarith
    have h2 : -100000 * (6 * S * S) ≤ y1 * y1 * y1 := by simp only [S]; linarith
    have hdiv := Int.ediv_le_ediv (by decide : (0 : ℤ) < 6 * S * S) h2
    have hsimp : (-100000 * (6 * S * S)) / (6 * S * S) = -100000 := by decide
    simp only [divFloor]; linarith
  simp only [expLbSigned, S] at *; omega

lemma gammaUnitIv_sound {T : ℤ × ℤ} {t : ℝ} (hT : InIv T t)
    (h1 : S ≤ T.1) (h2 : T.2 ≤ 2 * S) :
    InIv (gammaUnitIv T) (Real.Gamma t) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have ht1 : 1 ≤ t := le_trans (by rw [le_div_iff₀ hS, one_mul]; exact_mod_cast h1) hT.1
  have ht2 : t ≤ 2 := hT.2.trans (by rw [div_le_iff₀ hS]; exact_mod_cast h2)
  have ht0 : 0 < t := by linarith
  have hγ := γ_bounds
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hG32 := Gamma_three_halves_bounds
  constructor
  · simp only [gammaUnitIv]
    have hlb1 : (expLbSigned (divFloor (-577900 * (T.2 - S)) S) : ℝ) / (S : ℝ) ≤ Real.Gamma t := by
      have hψ1 : -(577900 : ℝ) / (S : ℝ) ≤ ψ 1 := by rw [ψ_one]; norm_num [S]; linarith
      have hy : (divFloor (-577900 * (T.2 - S)) S : ℝ) / (S : ℝ) ≤ ψ 1 * (t - 1) := by
        calc (divFloor (-577900 * (T.2 - S)) S : ℝ) / (S : ℝ)
            ≤ (((-577900 * (T.2 - S) : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
              div_le_div_of_nonneg_right (divFloor_le S_pos_int) hS.le
          _ = (-(577900 : ℝ) / (S : ℝ)) * ((T.2 : ℝ) / (S : ℝ) - 1) := by
              push_cast; field_simp [hS.ne']
          _ ≤ (-(577900 : ℝ) / (S : ℝ)) * (t - 1) :=
              mul_le_mul_of_nonpos_left (by linarith [hT.2]) (by norm_num [S])
          _ ≤ ψ 1 * (t - 1) := mul_le_mul_of_nonneg_right hψ1 (by linarith)
      have htan := Gamma_tangent_le zero_lt_one ht0
      rw [Real.Gamma_one, one_mul] at htan
      exact (expLbSigned_sound hy).trans htan
    have hlb2 : (divFloor (886200 * expLbSigned (divFloor
        ((if T.1 ≤ 1500000 then (36900 : ℤ) else 35800) * (T.1 - 1500000)) S)) S : ℝ) / (S : ℝ) ≤ Real.Gamma t := by
      have hψ32_lo : (35800 : ℝ) / (S : ℝ) ≤ ψ (3 / 2) := by rw [ψ_three_halves]; norm_num [S]; linarith
      have hψ32_hi : ψ (3 / 2) ≤ (36900 : ℝ) / (S : ℝ) := by rw [ψ_three_halves]; norm_num [S]; linarith
      set slope2 : ℤ := if T.1 ≤ 1500000 then 36900 else 35800
      have hy : (divFloor (slope2 * (T.1 - 1500000)) S : ℝ) / (S : ℝ) ≤ ψ (3 / 2) * (t - 3 / 2) := by
        have hstep1 : (divFloor (slope2 * (T.1 - 1500000)) S : ℝ) / (S : ℝ) ≤
            ((slope2 : ℝ) / (S : ℝ)) * ((T.1 : ℝ) / (S : ℝ) - 3 / 2) := by
          calc (divFloor (slope2 * (T.1 - 1500000)) S : ℝ) / (S : ℝ)
              ≤ (((slope2 * (T.1 - 1500000) : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
                div_le_div_of_nonneg_right (divFloor_le S_pos_int) hS.le
            _ = ((slope2 : ℝ) / (S : ℝ)) * ((T.1 : ℝ) / (S : ℝ) - 3 / 2) := by
                push_cast; norm_num [S]; ring
        refine hstep1.trans ?_
        have hψ_pos : 0 ≤ ψ (3 / 2) := le_trans (by positivity) hψ32_lo
        have ht_ge : (T.1 : ℝ) / (S : ℝ) - 3 / 2 ≤ t - 3 / 2 := by linarith [hT.1]
        by_cases hc : T.1 ≤ 1500000
        · have hle0 : (T.1 : ℝ) / (S : ℝ) - 3 / 2 ≤ 0 := by
            have : (T.1 : ℝ) ≤ 1500000 := by exact_mod_cast hc
            norm_num [S]; linarith
          simp only [slope2, hc, ↓reduceIte]
          calc ((36900 : ℤ) : ℝ) / (S : ℝ) * ((T.1 : ℝ) / (S : ℝ) - 3 / 2)
              ≤ ψ (3 / 2) * ((T.1 : ℝ) / (S : ℝ) - 3 / 2) :=
                mul_le_mul_of_nonpos_right (by exact_mod_cast hψ32_hi) hle0
            _ ≤ ψ (3 / 2) * (t - 3 / 2) := mul_le_mul_of_nonneg_left ht_ge hψ_pos
        · have hge0 : 0 ≤ (T.1 : ℝ) / (S : ℝ) - 3 / 2 := by
            have : (1500000 : ℝ) ≤ (T.1 : ℝ) := by exact_mod_cast (le_of_not_ge hc)
            norm_num [S]; linarith
          simp only [slope2, hc, ↓reduceIte]
          calc ((35800 : ℤ) : ℝ) / (S : ℝ) * ((T.1 : ℝ) / (S : ℝ) - 3 / 2)
              ≤ ψ (3 / 2) * ((T.1 : ℝ) / (S : ℝ) - 3 / 2) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hψ32_lo) hge0
            _ ≤ ψ (3 / 2) * (t - 3 / 2) := mul_le_mul_of_nonneg_left ht_ge hψ_pos
      have hexp := expLbSigned_sound hy
      have htan := Gamma_tangent_le (by norm_num : (0 : ℝ) < 3 / 2) ht0
      have hG_lo : (886200 : ℝ) / (S : ℝ) ≤ Real.Gamma (3 / 2) := by norm_num [S]; linarith [hG32.1]
      calc (divFloor (886200 * expLbSigned (divFloor (slope2 * (T.1 - 1500000)) S)) S : ℝ) / (S : ℝ)
          ≤ (((886200 * expLbSigned (divFloor (slope2 * (T.1 - 1500000)) S) : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right (divFloor_le S_pos_int) hS.le
        _ = ((886200 : ℝ) / (S : ℝ)) * ((expLbSigned (divFloor (slope2 * (T.1 - 1500000)) S) : ℝ) / (S : ℝ)) := by
            push_cast; ring
        _ ≤ ((886200 : ℝ) / (S : ℝ)) * Real.exp (ψ (3 / 2) * (t - 3 / 2)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ Real.Gamma (3 / 2) * Real.exp (ψ (3 / 2) * (t - 3 / 2)) :=
            mul_le_mul_of_nonneg_right hG_lo (Real.exp_pos _).le
        _ ≤ Real.Gamma t := htan
    have hlb3 : (expLbSigned (divFloor (423100 * (T.1 - 2 * S)) S) : ℝ) / (S : ℝ) ≤ Real.Gamma t := by
      have hψ2 : ψ 2 ≤ (423100 : ℝ) / (S : ℝ) := by rw [ψ_two]; norm_num [S]; linarith
      have hψ2_nn : 0 ≤ ψ 2 := by rw [ψ_two]; linarith
      have hy : (divFloor (423100 * (T.1 - 2 * S)) S : ℝ) / (S : ℝ) ≤ ψ 2 * (t - 2) := by
        calc (divFloor (423100 * (T.1 - 2 * S)) S : ℝ) / (S : ℝ)
            ≤ (((423100 * (T.1 - 2 * S) : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
              div_le_div_of_nonneg_right (divFloor_le S_pos_int) hS.le
          _ = ((423100 : ℝ) / (S : ℝ)) * ((T.1 : ℝ) / (S : ℝ) - 2) := by
              push_cast; field_simp [hS.ne']
          _ ≤ ((423100 : ℝ) / (S : ℝ)) * (t - 2) := by nlinarith [hT.1]
          _ ≤ ψ 2 * (t - 2) := mul_le_mul_of_nonpos_right hψ2 (by linarith)
      have htan := Gamma_tangent_le two_pos ht0
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      rw [hG2, one_mul] at htan
      exact (expLbSigned_sound hy).trans htan
    push_cast
    rw [max_div_pos hS, max_div_pos hS]
    exact max_le hlb1 (max_le hlb2 hlb3)
  · simp only [gammaUnitIv]
    set t1 : ℝ := (T.1 : ℝ) / (S : ℝ)
    set t2 : ℝ := (T.2 : ℝ) / (S : ℝ)
    have hpt_ub : ∀ z : ℤ, S ≤ z → z ≤ 2 * S → Real.Gamma ((z : ℝ) / (S : ℝ)) ≤ (gammaPtUb z : ℝ) / (S : ℝ) := by
      intro z hz1 hz2
      have hzr1 : 1 ≤ (z : ℝ) / (S : ℝ) := by rw [le_div_iff₀ hS, one_mul]; exact_mod_cast hz1
      have hzr2 : (z : ℝ) / (S : ℝ) ≤ 2 := by rw [div_le_iff₀ hS]; exact_mod_cast hz2
      have htent := Gamma_le_tent hzr1 hzr2
      set d : ℤ := min (z - S) (2 * S - z)
      have hd_eq : (d : ℝ) / (S : ℝ) = min ((z : ℝ) / (S : ℝ) - 1) (2 - (z : ℝ) / (S : ℝ)) := by
        simp only [d]; push_cast
        rw [min_div_pos hS, sub_div, sub_div, div_self hS.ne', mul_div_cancel_right₀ _ hS.ne']
      have hfl := divFloor_le (a := 2 * d * 113700) (b := S) S_pos_int
      have h1 : (divFloor (2 * d * 113700) S : ℝ) / (S : ℝ) ≤ 2 * ((d : ℝ) / (S : ℝ)) * (1137 / 10000 : ℝ) := by
        calc (divFloor (2 * d * 113700) S : ℝ) / (S : ℝ)
            ≤ (((2 * d * 113700 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hfl hS.le
          _ = 2 * ((d : ℝ) / (S : ℝ)) * (1137 / 10000 : ℝ) := by push_cast; norm_num [S]; ring
      simp only [gammaPtUb]
      push_cast
      rw [sub_div, div_self hS.ne']
      linarith [htent, hd_eq]
    have hG_le_max : Real.Gamma t ≤ max (Real.Gamma t1) (Real.Gamma t2) := by
      by_cases heq : t1 = t2
      · have : t = t1 := le_antisymm (heq ▸ hT.2) hT.1
        rw [this]; exact le_max_left _ _
      · have hlt : t1 < t2 := lt_of_le_of_ne (hT.1.trans hT.2) heq
        set lam : ℝ := (t2 - t) / (t2 - t1)
        set mu : ℝ := (t - t1) / (t2 - t1)
        have hlam : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hT.2) (sub_pos.mpr hlt).le
        have hmu : 0 ≤ mu := div_nonneg (sub_nonneg.mpr hT.1) (sub_pos.mpr hlt).le
        have hsum : lam + mu = 1 := by simp only [lam, mu]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have hpt : lam • t1 + mu • t2 = t := by
          simp only [lam, mu, smul_eq_mul]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have ht1_pos : 0 < t1 := lt_of_lt_of_le zero_lt_one (by rw [le_div_iff₀ hS, one_mul]; exact_mod_cast h1)
        have ht2_pos : 0 < t2 := ht1_pos.trans hlt
        have hcv := Real.convexOn_Gamma.2 ht1_pos ht2_pos hlam hmu hsum
        rw [hpt, smul_eq_mul, smul_eq_mul] at hcv
        calc Real.Gamma t
            ≤ lam * Real.Gamma t1 + mu * Real.Gamma t2 := hcv
          _ ≤ lam * max (Real.Gamma t1) (Real.Gamma t2) + mu * max (Real.Gamma t1) (Real.Gamma t2) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hmu)
          _ = max (Real.Gamma t1) (Real.Gamma t2) := by rw [← add_mul, hsum, one_mul]
    have hT1_le : T.1 ≤ 2 * S := by
      have : t1 ≤ t2 := hT.1.trans hT.2
      have h12 : T.1 ≤ T.2 := by
        have : (T.1 : ℝ) ≤ (T.2 : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
        exact_mod_cast this
      exact h12.trans h2
    have hT2_ge : S ≤ T.2 := by
      have : t1 ≤ t2 := hT.1.trans hT.2
      have h12 : T.1 ≤ T.2 := by
        have : (T.1 : ℝ) ≤ (T.2 : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
        exact_mod_cast this
      exact h1.trans h12
    push_cast
    rw [max_div_pos hS]
    exact hG_le_max.trans (max_le_max (hpt_ub T.1 h1 hT1_le) (hpt_ub T.2 hT2_ge h2))

def mulPosIv (A B : ℤ × ℤ) : ℤ × ℤ :=
  (divFloor (A.1 * B.1) S, divCeil (A.2 * B.2) S)

lemma mulPosIv_sound {A B : ℤ × ℤ} {u v : ℝ} (hA : InIv A u) (hB : InIv B v)
    (hA0 : 0 ≤ A.1) (hB0 : 0 ≤ B.1) :
    InIv (mulPosIv A B) (u * v) := by
  have hS := S_pos_real
  have hA1 : (0 : ℝ) ≤ (A.1 : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hA0) hS.le
  have hB1 : (0 : ℝ) ≤ (B.1 : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hB0) hS.le
  have hu0 : 0 ≤ u := hA1.trans hA.1
  have hv0 : 0 ≤ v := hB1.trans hB.1
  have hB2 : (0 : ℝ) ≤ (B.2 : ℝ) / (S : ℝ) := hv0.trans hB.2
  constructor
  · simp only [mulPosIv]
    calc (divFloor (A.1 * B.1) S : ℝ) / (S : ℝ)
        ≤ (((A.1 * B.1 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right (divFloor_le S_pos_int) hS.le
      _ = ((A.1 : ℝ) / (S : ℝ)) * ((B.1 : ℝ) / (S : ℝ)) := by push_cast; ring
      _ ≤ u * v := mul_le_mul hA.1 hB.1 hB1 hu0
  · simp only [mulPosIv]
    calc u * v
        ≤ ((A.2 : ℝ) / (S : ℝ)) * ((B.2 : ℝ) / (S : ℝ)) := mul_le_mul hA.2 hB.2 hv0 (hu0.trans hA.2)
      _ = (((A.2 * B.2 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ (divCeil (A.2 * B.2) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (le_divCeil S_pos_int) hS.le

def gammaWithinUnit (a1 a2 : ℤ) : ℕ → ℤ × ℤ
  | 0 => gammaUnitIv (a1, a2)
  | k + 1 => mulPosIv (gammaWithinUnit (a1 - S) (a2 - S) k) (a1 - S, a2 - S)

lemma gammaWithinUnit_spec (k : ℕ) : ∀ (a1 a2 : ℤ) (t : ℝ),
    ((k : ℤ) + 1) * S ≤ a1 → a2 ≤ ((k : ℤ) + 2) * S → InIv (a1, a2) t →
    InIv (gammaWithinUnit a1 a2 k) (Real.Gamma t) ∧ 0 < (gammaWithinUnit a1 a2 k).1 := by
  induction k with
  | zero =>
      intro a1 a2 t h1 h2 hT
      have h12 : a1 ≤ a2 := by
        have : (a1 : ℝ) / (S : ℝ) ≤ (a2 : ℝ) / (S : ℝ) := hT.1.trans hT.2
        have : (a1 : ℝ) ≤ (a2 : ℝ) := (div_le_div_iff_of_pos_right S_pos_real).mp this
        exact_mod_cast this
      simp only [Nat.cast_zero, zero_add, one_mul] at h1 h2
      simp only [gammaWithinUnit]
      exact ⟨gammaUnitIv_sound hT h1 h2, gammaUnitIv_pos h1 h12 h2⟩
  | succ k ih =>
      intro a1 a2 t h1 h2 hT
      have hS := S_pos_real
      have ht_sub : InIv (a1 - S, a2 - S) (t - 1) := by
        constructor <;> push_cast <;> rw [sub_div, div_self hS.ne'] <;> linarith [hT.1, hT.2]
      have hih := ih (a1 - S) (a2 - S) (t - 1)
        (by push_cast at h1; linarith) (by push_cast at h2; linarith) ht_sub
      have ha1_ge : S ≤ a1 - S := by
        have : ((k : ℤ) + 1) * S ≤ a1 - S := by push_cast at h1; linarith
        nlinarith [S_pos_int]
      have ht1_pos : 0 < t - 1 := by
        have : 1 ≤ ((a1 - S : ℤ) : ℝ) / (S : ℝ) := by
          rw [le_div_iff₀ hS, one_mul]; exact_mod_cast ha1_ge
        linarith [ht_sub.1]
      have hG_eq : Real.Gamma t = Real.Gamma (t - 1) * (t - 1) := by
        calc Real.Gamma t = Real.Gamma ((t - 1) + 1) := by congr 1; ring
          _ = (t - 1) * Real.Gamma (t - 1) := Real.Gamma_add_one ht1_pos.ne'
          _ = Real.Gamma (t - 1) * (t - 1) := mul_comm _ _
      have hmul := mulPosIv_sound hih.1 ht_sub hih.2.le (le_trans S_pos_int.le ha1_ge)
      rw [← hG_eq] at hmul
      refine ⟨hmul, ?_⟩
      simp only [gammaWithinUnit, mulPosIv]
      set G := gammaWithinUnit (a1 - S) (a2 - S) k
      have hG1_pos : 0 < G.1 := hih.2
      have hprod_ge : S ≤ G.1 * (a1 - S) := by nlinarith [S_pos_int]
      have hdiv := Int.ediv_le_ediv S_pos_int hprod_ge
      have h1_eq : S / S = 1 := Int.ediv_self S_pos_int.ne'
      simp only [divFloor]; linarith

def gammaIv (T : ℤ × ℤ) : ℤ × ℤ :=
  let m : ℕ := ((T.1 - S) / S).toNat
  let boundary := ((m : ℤ) + 2) * S
  if T.2 ≤ boundary then
    gammaWithinUnit T.1 T.2 m
  else
    let g1 := gammaWithinUnit T.1 boundary m
    let g2 := gammaWithinUnit boundary T.2 (m + 1)
    (min g1.1 g2.1, max g1.2 g2.2)

lemma gammaIv_spec {T : ℤ × ℤ} {t : ℝ} (hT : InIv T t)
    (h1 : S ≤ T.1) (hw : T.2 - T.1 ≤ S) :
    InIv (gammaIv T) (Real.Gamma t) ∧ 0 < (gammaIv T).1 := by
  have hS := S_pos_real
  set m : ℕ := ((T.1 - S) / S).toNat
  have hq_nn : 0 ≤ (T.1 - S) / S := Int.ediv_nonneg (by omega) S_pos_int.le
  have hm_eq : (m : ℤ) = (T.1 - S) / S := Int.toNat_of_nonneg hq_nn
  have hlo : ((m : ℤ) + 1) * S ≤ T.1 := by
    have hdiv := Int.mul_ediv_add_emod (T.1 - S) S
    have hrem := Int.emod_nonneg (T.1 - S) S_pos_int.ne'
    rw [← hm_eq] at hdiv; linarith
  have hhi : T.1 < ((m : ℤ) + 2) * S := by
    have hdiv := Int.mul_ediv_add_emod (T.1 - S) S
    have hrem := Int.emod_lt_of_pos (T.1 - S) S_pos_int
    rw [← hm_eq] at hdiv; linarith
  set boundary := ((m : ℤ) + 2) * S
  simp only [gammaIv]
  split_ifs with hle
  · exact gammaWithinUnit_spec m T.1 T.2 t hlo hle hT
  · have hgt : boundary < T.2 := lt_of_not_ge hle
    have hT2_le : T.2 ≤ (((m + 1 : ℕ) : ℤ) + 2) * S := by push_cast; linarith
    have hsp1 := gammaWithinUnit_spec m T.1 boundary ((T.1 : ℝ) / (S : ℝ)) hlo le_rfl
      ⟨le_rfl, (div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast hhi.le)⟩
    have hsp2 := gammaWithinUnit_spec (m + 1) boundary T.2 ((T.2 : ℝ) / (S : ℝ))
      (by push_cast; linarith) hT2_le
      ⟨(div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast hgt.le), le_rfl⟩
    refine ⟨?_, lt_min hsp1.2 hsp2.2⟩
    by_cases htb : t ≤ (boundary : ℝ) / (S : ℝ)
    · have h := (gammaWithinUnit_spec m T.1 boundary t hlo le_rfl ⟨hT.1, htb⟩).1
      constructor
      · push_cast; rw [min_div_pos hS]; exact (min_le_left _ _).trans h.1
      · push_cast; rw [max_div_pos hS]; exact h.2.trans (le_max_left _ _)
    · have htb' : (boundary : ℝ) / (S : ℝ) ≤ t := le_of_not_ge htb
      have h := (gammaWithinUnit_spec (m + 1) boundary T.2 t (by push_cast; linarith) hT2_le ⟨htb', hT.2⟩).1
      constructor
      · push_cast; rw [min_div_pos hS]; exact (min_le_right _ _).trans h.1
      · push_cast; rw [max_div_pos hS]; exact h.2.trans (le_max_right _ _)

def psiSumLo (t1 : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => psiSumLo t1 k + divFloor ((t1 - S) * S) (((k : ℤ) + 1) * (t1 + (k : ℤ) * S))

def psiSumHi (t2 : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => psiSumHi t2 k + divCeil ((t2 - S) * S) (((k : ℤ) + 1) * (t2 + (k : ℤ) * S))

def psiIv (T : ℤ × ℤ) : ℤ × ℤ :=
  let lo := -577900 + psiSumLo T.1 12 + divFloor ((T.1 - S) * S) (T.1 + 12 * S)
  let hi := -576900 + psiSumHi T.2 12 + divCeil (T.2 - S) 12
  (lo, hi)

lemma psiIv_sound {T : ℤ × ℤ} {t : ℝ} (hT : InIv T t) (h1 : S ≤ T.1) :
    InIv (psiIv T) (ψ t) := by
  have hS := S_pos_real
  set t1 : ℝ := (T.1 : ℝ) / (S : ℝ)
  set t2 : ℝ := (T.2 : ℝ) / (S : ℝ)
  have ht1_ge : 1 ≤ t1 := by rw [le_div_iff₀ hS, one_mul]; exact_mod_cast h1
  have ht2_ge : 1 ≤ t2 := ht1_ge.trans (hT.1.trans hT.2)
  have hγ := γ_bounds
  have hsplit : ∀ s : ℝ, 1 ≤ s →
      ψ s = -Real.eulerMascheroniConstant +
        (∑ k ∈ Finset.range 12, (s - 1) / (((k : ℝ) + 1) * (s + (k : ℝ)))) +
        (∑' j : ℕ, (s - 1) / (((j + 12 : ℕ) : ℝ) + 1) / (s + ((j + 12 : ℕ) : ℝ))) := by
    intro s hs
    have hs0 : 0 < s := by linarith
    rw [ψ_eq_tsum hs0, ← (summable_ψ_term hs0).sum_add_tsum_nat_add 12, add_assoc]
    congr 1; congr 1
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      have h1' : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2' : s + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp [h1', h2']; ring
    · congr 1; ext j
      have h1' : ((j + 12 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have h2' : s + ((j + 12 : ℕ) : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (j + 12)]
      field_simp [h1', h2']; ring
  constructor
  · have hmono : ψ t1 ≤ ψ t := ψ_mono (show (0 : ℝ) < t1 by linarith) (show (0 : ℝ) < t by linarith [hT.1]) hT.1
    refine le_trans ?_ hmono
    rw [hsplit t1 ht1_ge]
    have hsum_lo : ∀ K : ℕ, (psiSumLo T.1 K : ℝ) / (S : ℝ) ≤
        ∑ k ∈ Finset.range K, (t1 - 1) / (((k : ℝ) + 1) * (t1 + (k : ℝ))) := by
      intro K
      induction K with
      | zero => simp [psiSumLo]
      | succ K ih =>
          rw [Finset.sum_range_succ, psiSumLo]; push_cast; rw [add_div]
          refine add_le_add ih ?_
          have hden_pos : (0 : ℤ) < ((K : ℤ) + 1) * (T.1 + (K : ℤ) * S) := by
            have hT1_pos : (0 : ℤ) < T.1 := lt_of_lt_of_le S_pos_int h1
            have : (0 : ℤ) < T.1 + (K : ℤ) * S := by nlinarith [S_pos_int]
            exact mul_pos (by omega) this
          have hfl := divFloor_le (a := (T.1 - S) * S) (b := ((K : ℤ) + 1) * (T.1 + (K : ℤ) * S)) hden_pos
          calc (divFloor ((T.1 - S) * S) (((K : ℤ) + 1) * (T.1 + (K : ℤ) * S)) : ℝ) / (S : ℝ)
              ≤ ((((T.1 - S) * S : ℤ) : ℝ) / ((((K : ℤ) + 1) * (T.1 + (K : ℤ) * S) : ℤ) : ℝ)) / (S : ℝ) :=
                div_le_div_of_nonneg_right hfl hS.le
            _ = (t1 - 1) / (((K : ℝ) + 1) * (t1 + (K : ℝ))) := by
                simp only [t1]; push_cast
                have hne1 : (K : ℝ) + 1 ≠ 0 := by positivity
                have hne2 : (T.1 : ℝ) + (K : ℝ) * (S : ℝ) ≠ 0 := by
                  have : (0 : ℝ) < (T.1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le S_pos_int h1)
                  positivity
                field_simp [hS.ne', hne1, hne2]
    have htail_lo : (divFloor ((T.1 - S) * S) (T.1 + 12 * S) : ℝ) / (S : ℝ) ≤
        ∑' j : ℕ, (t1 - 1) / (((j + 12 : ℕ) : ℝ) + 1) / (t1 + ((j + 12 : ℕ) : ℝ)) := by
      have hden_pos : (0 : ℤ) < T.1 + 12 * S := by linarith [S_pos_int]
      have hfl := divFloor_le (a := (T.1 - S) * S) (b := T.1 + 12 * S) hden_pos
      have h1' : (divFloor ((T.1 - S) * S) (T.1 + 12 * S) : ℝ) / (S : ℝ) ≤ (t1 - 1) * (1 / (t1 + 12)) := by
        calc (divFloor ((T.1 - S) * S) (T.1 + 12 * S) : ℝ) / (S : ℝ)
            ≤ ((((T.1 - S) * S : ℤ) : ℝ) / (((T.1 + 12 * S : ℤ) : ℝ))) / (S : ℝ) :=
              div_le_div_of_nonneg_right hfl hS.le
          _ = (t1 - 1) * (1 / (t1 + 12)) := by
              simp only [t1]; push_cast
              have hne : (T.1 : ℝ) + 12 * (S : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
              field_simp [hS.ne', hne]
      refine h1'.trans ?_
      have htele := hasSum_tele2 (c := t1 + 12) (by linarith)
      rw [← htele.tsum_eq, ← tsum_mul_left]
      have hsum_rhs : Summable (fun j : ℕ => (t1 - 1) / (((j + 12 : ℕ) : ℝ) + 1) / (t1 + ((j + 12 : ℕ) : ℝ))) := by
        have h := (summable_ψ_term (by linarith : 0 < t1)).comp_injective (add_left_injective 12)
        refine h.congr (fun j => ?_)
        simp only [Function.comp_apply]
        have h1'' : ((j + 12 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have h2'' : t1 + ((j + 12 : ℕ) : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (j + 12)]
        field_simp [h1'', h2'']; ring
      refine Summable.tsum_le_tsum (fun j => ?_) (htele.summable.mul_left _) hsum_rhs
      have hrew : (t1 - 1) / (((j + 12 : ℕ) : ℝ) + 1) / (t1 + ((j + 12 : ℕ) : ℝ)) =
          (t1 - 1) * (1 / ((((j + 12 : ℕ) : ℝ) + 1) * (t1 + ((j + 12 : ℕ) : ℝ)))) := by
        rw [div_div, div_eq_mul_inv, one_div]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    simp only [psiIv]; push_cast at htail_lo ⊢; rw [add_div, add_div]
    have hγ_hi : -(577900 : ℝ) / (S : ℝ) ≤ -Real.eulerMascheroniConstant := by norm_num [S]; linarith
    linarith [hsum_lo 12, htail_lo]
  · have hmono : ψ t ≤ ψ t2 := ψ_mono (show (0 : ℝ) < t by linarith [hT.1]) (show (0 : ℝ) < t2 by linarith) hT.2
    refine hmono.trans ?_
    rw [hsplit t2 ht2_ge]
    have hsum_hi : ∀ K : ℕ, ∑ k ∈ Finset.range K, (t2 - 1) / (((k : ℝ) + 1) * (t2 + (k : ℝ))) ≤
        (psiSumHi T.2 K : ℝ) / (S : ℝ) := by
      intro K
      induction K with
      | zero => simp [psiSumHi]
      | succ K ih =>
          rw [Finset.sum_range_succ, psiSumHi]; push_cast; rw [add_div]
          refine add_le_add ih ?_
          have hT2_ge : S ≤ T.2 := by
            have : (1 : ℝ) ≤ t2 := ht2_ge
            have : (S : ℝ) ≤ (T.2 : ℝ) := by rwa [le_div_iff₀ hS, one_mul] at this
            exact_mod_cast this
          have hden_pos : (0 : ℤ) < ((K : ℤ) + 1) * (T.2 + (K : ℤ) * S) := by
            have hT2_pos : (0 : ℤ) < T.2 := lt_of_lt_of_le S_pos_int hT2_ge
            exact mul_pos (by omega) (by nlinarith [S_pos_int])
          have hcl := le_divCeil (a := (T.2 - S) * S) (b := ((K : ℤ) + 1) * (T.2 + (K : ℤ) * S)) hden_pos
          calc (t2 - 1) / (((K : ℝ) + 1) * (t2 + (K : ℝ)))
              = ((((T.2 - S) * S : ℤ) : ℝ) / ((((K : ℤ) + 1) * (T.2 + (K : ℤ) * S) : ℤ) : ℝ)) / (S : ℝ) := by
                simp only [t2]; push_cast
                have hne1 : (K : ℝ) + 1 ≠ 0 := by positivity
                have hne2 : (T.2 : ℝ) + (K : ℝ) * (S : ℝ) ≠ 0 := by
                  have : (0 : ℝ) < (T.2 : ℝ) := by exact_mod_cast (lt_of_lt_of_le S_pos_int hT2_ge)
                  positivity
                field_simp [hS.ne', hne1, hne2]
            _ ≤ (divCeil ((T.2 - S) * S) (((K : ℤ) + 1) * (T.2 + (K : ℤ) * S)) : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right hcl hS.le
    have htail_hi : ∑' j : ℕ, (t2 - 1) / (((j + 12 : ℕ) : ℝ) + 1) / (t2 + ((j + 12 : ℕ) : ℝ)) ≤
        (divCeil (T.2 - S) 12 : ℝ) / (S : ℝ) := by
      have htele := hasSum_tele2 (c := 12) (by norm_num)
      have hsum_lhs : Summable (fun j : ℕ => (t2 - 1) / (((j + 12 : ℕ) : ℝ) + 1) / (t2 + ((j + 12 : ℕ) : ℝ))) := by
        have h := (summable_ψ_term (by linarith : 0 < t2)).comp_injective (add_left_injective 12)
        refine h.congr (fun j => ?_)
        simp only [Function.comp_apply]
        have h1'' : ((j + 12 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have h2'' : t2 + ((j + 12 : ℕ) : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (j + 12)]
        field_simp [h1'', h2'']; ring
      have hle : ∑' j : ℕ, (t2 - 1) / (((j + 12 : ℕ) : ℝ) + 1) / (t2 + ((j + 12 : ℕ) : ℝ)) ≤ (t2 - 1) * (1 / 12) := by
        rw [← htele.tsum_eq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun j => ?_) hsum_lhs (htele.summable.mul_left _)
        have hrew : (t2 - 1) / (((j + 12 : ℕ) : ℝ) + 1) / (t2 + ((j + 12 : ℕ) : ℝ)) =
            (t2 - 1) * (1 / ((((j + 12 : ℕ) : ℝ) + 1) * (t2 + ((j + 12 : ℕ) : ℝ)))) := by
          rw [div_div, div_eq_mul_inv, one_div]
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      refine hle.trans ?_
      have hcl := le_divCeil (a := T.2 - S) (b := 12) (by decide)
      calc (t2 - 1) * (1 / 12)
          = (((T.2 - S : ℤ) : ℝ) / 12) / (S : ℝ) := by simp only [t2]; push_cast; field_simp [hS.ne']
        _ ≤ (divCeil (T.2 - S) 12 : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (by simpa using hcl) hS.le
    simp only [psiIv]; push_cast at htail_hi ⊢; rw [add_div, add_div]
    have hγ_lo : -Real.eulerMascheroniConstant ≤ -(576900 : ℝ) / (S : ℝ) := by norm_num [S]; linarith
    linarith [hsum_hi 12, htail_hi]

def psi1SumLo (t2 : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      let d := t2 + (k : ℤ) * S
      psi1SumLo t2 k + divFloor (S * S * S) (d * d)

def psi1SumHi (t1 : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      let d := t1 + (k : ℤ) * S
      psi1SumHi t1 k + divCeil (S * S * S) (d * d)

def psi1Iv (T : ℤ × ℤ) : ℤ × ℤ :=
  let lo := psi1SumLo T.2 12 + divFloor (S * S) (T.2 + 12 * S)
  let hi := psi1SumHi T.1 12 + divCeil (S * S) (T.1 + 11 * S)
  (lo, hi)

lemma psi1Iv_sound {T : ℤ × ℤ} {t : ℝ} (hT : InIv T t) (h1 : S ≤ T.1) :
    InIv (psi1Iv T) (ψ₁ t) := by
  have hS := S_pos_real
  set t1 : ℝ := (T.1 : ℝ) / (S : ℝ)
  set t2 : ℝ := (T.2 : ℝ) / (S : ℝ)
  have ht1_ge : 1 ≤ t1 := by rw [le_div_iff₀ hS, one_mul]; exact_mod_cast h1
  have ht2_ge : 1 ≤ t2 := ht1_ge.trans (hT.1.trans hT.2)
  have hT2_ge : S ≤ T.2 := by
    have : (S : ℝ) ≤ (T.2 : ℝ) := by rwa [le_div_iff₀ hS, one_mul] at ht2_ge
    exact_mod_cast this
  constructor
  · have hanti : ψ₁ t2 ≤ ψ₁ t := ψ₁_anti (show (0 : ℝ) < t by linarith [hT.1]) (show (0 : ℝ) < t2 by linarith) hT.2
    refine le_trans ?_ hanti
    unfold ψ₁
    rw [← (summable_inv_add_sq (by linarith : 0 < t2)).sum_add_tsum_nat_add 12]
    have hsum_lo : ∀ K : ℕ, (psi1SumLo T.2 K : ℝ) / (S : ℝ) ≤ ∑ k ∈ Finset.range K, 1 / (t2 + (k : ℝ)) ^ 2 := by
      intro K
      induction K with
      | zero => simp [psi1SumLo]
      | succ K ih =>
          rw [Finset.sum_range_succ, psi1SumLo]; push_cast; rw [add_div]
          refine add_le_add ih ?_
          set d := T.2 + (K : ℤ) * S
          have hd_pos : (0 : ℤ) < d := by nlinarith [S_pos_int, Int.natCast_nonneg K]
          have hfl := divFloor_le (a := S * S * S) (b := d * d) (mul_pos hd_pos hd_pos)
          calc (divFloor (S * S * S) (d * d) : ℝ) / (S : ℝ)
              ≤ (((S * S * S : ℤ) : ℝ) / ((d * d : ℤ) : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hfl hS.le
            _ = 1 / (t2 + (K : ℝ)) ^ 2 := by
                simp only [d, t2]; push_cast
                have hne : (T.2 : ℝ) + (K : ℝ) * (S : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
                field_simp [hS.ne', hne]
    have htail_lo : (divFloor (S * S) (T.2 + 12 * S) : ℝ) / (S : ℝ) ≤
        ∑' j : ℕ, 1 / (t2 + ((j + 12 : ℕ) : ℝ)) ^ 2 := by
      have hd_pos : (0 : ℤ) < T.2 + 12 * S := by linarith [S_pos_int]
      have hfl := divFloor_le (a := S * S) (b := T.2 + 12 * S) hd_pos
      have h1' : (divFloor (S * S) (T.2 + 12 * S) : ℝ) / (S : ℝ) ≤ 1 / (t2 + 12) := by
        calc (divFloor (S * S) (T.2 + 12 * S) : ℝ) / (S : ℝ)
            ≤ (((S * S : ℤ) : ℝ) / ((T.2 + 12 * S : ℤ) : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hfl hS.le
          _ = 1 / (t2 + 12) := by
              simp only [t2]; push_cast
              have hne : (T.2 : ℝ) + 12 * (S : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
              field_simp [hS.ne', hne]
      refine h1'.trans ?_
      have htele := hasSum_tele2 (c := t2 + 12) (by linarith)
      rw [← htele.tsum_eq]
      refine Summable.tsum_le_tsum (fun j => ?_) htele.summable
        ((summable_inv_add_sq (by linarith : 0 < t2)).comp_injective (add_left_injective 12))
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    simp only [psi1Iv]; push_cast at htail_lo ⊢; rw [add_div]
    exact add_le_add (hsum_lo 12) htail_lo
  · have hanti : ψ₁ t ≤ ψ₁ t1 := ψ₁_anti (show (0 : ℝ) < t1 by linarith) (show (0 : ℝ) < t by linarith [hT.1]) hT.1
    refine hanti.trans ?_
    unfold ψ₁
    rw [← (summable_inv_add_sq (by linarith : 0 < t1)).sum_add_tsum_nat_add 12]
    have hsum_hi : ∀ K : ℕ, ∑ k ∈ Finset.range K, 1 / (t1 + (k : ℝ)) ^ 2 ≤ (psi1SumHi T.1 K : ℝ) / (S : ℝ) := by
      intro K
      induction K with
      | zero => simp [psi1SumHi]
      | succ K ih =>
          rw [Finset.sum_range_succ, psi1SumHi]; push_cast; rw [add_div]
          refine add_le_add ih ?_
          set d := T.1 + (K : ℤ) * S
          have hd_pos : (0 : ℤ) < d := by nlinarith [S_pos_int, Int.natCast_nonneg K]
          have hcl := le_divCeil (a := S * S * S) (b := d * d) (mul_pos hd_pos hd_pos)
          calc 1 / (t1 + (K : ℝ)) ^ 2
              = (((S * S * S : ℤ) : ℝ) / ((d * d : ℤ) : ℝ)) / (S : ℝ) := by
                simp only [d, t1]; push_cast
                have hne : (T.1 : ℝ) + (K : ℝ) * (S : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
                field_simp [hS.ne', hne]
            _ ≤ (divCeil (S * S * S) (d * d) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcl hS.le
    have htail_hi : ∑' j : ℕ, 1 / (t1 + ((j + 12 : ℕ) : ℝ)) ^ 2 ≤
        (divCeil (S * S) (T.1 + 11 * S) : ℝ) / (S : ℝ) := by
      have htele := hasSum_tele2 (c := t1 + 11) (by linarith)
      have hle : ∑' j : ℕ, 1 / (t1 + ((j + 12 : ℕ) : ℝ)) ^ 2 ≤ 1 / (t1 + 11) := by
        rw [← htele.tsum_eq]
        refine Summable.tsum_le_tsum (fun j => ?_)
          ((summable_inv_add_sq (by linarith : 0 < t1)).comp_injective (add_left_injective 12)) htele.summable
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      refine hle.trans ?_
      have hd_pos : (0 : ℤ) < T.1 + 11 * S := by linarith [S_pos_int]
      have hcl := le_divCeil (a := S * S) (b := T.1 + 11 * S) hd_pos
      calc 1 / (t1 + 11)
          = (((S * S : ℤ) : ℝ) / ((T.1 + 11 * S : ℤ) : ℝ)) / (S : ℝ) := by
            simp only [t1]; push_cast
            have hne : (T.1 : ℝ) + 11 * (S : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            field_simp [hS.ne', hne]
        _ ≤ (divCeil (S * S) (T.1 + 11 * S) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcl hS.le
    simp only [psi1Iv]; push_cast at htail_hi ⊢; rw [add_div]
    exact add_le_add (hsum_hi 12) htail_hi

def psi2SumHi (t1 : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      let d := t1 + (k : ℤ) * S
      psi2SumHi t1 k + divCeil (2 * S * S * S * S) (d * d * d)

def psi2SumLo (t2 : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      let d := t2 + (k : ℤ) * S
      psi2SumLo t2 k + divFloor (2 * S * S * S * S) (d * d * d)

def psi2Iv (T : ℤ × ℤ) : ℤ × ℤ :=
  let s3Hi := psi2SumHi T.1 10 + divCeil (S * S * S) ((T.1 + 9 * S) * (T.1 + 10 * S))
  let s3Lo := psi2SumLo T.2 10 + divFloor (S * S * S) ((T.2 + 10 * S) * (T.2 + 11 * S))
  (-s3Hi, -s3Lo)

lemma psi2Iv_sound {T : ℤ × ℤ} {t : ℝ} (hT : InIv T t) (h1 : S ≤ T.1) :
    InIv (psi2Iv T) (ψ₂ t) := by
  have hS := S_pos_real
  set t1 : ℝ := (T.1 : ℝ) / (S : ℝ)
  set t2 : ℝ := (T.2 : ℝ) / (S : ℝ)
  have ht1_ge : 1 ≤ t1 := by rw [le_div_iff₀ hS, one_mul]; exact_mod_cast h1
  have ht2_ge : 1 ≤ t2 := ht1_ge.trans (hT.1.trans hT.2)
  have hT2_ge : S ≤ T.2 := by
    have : (S : ℝ) ≤ (T.2 : ℝ) := by rwa [le_div_iff₀ hS, one_mul] at ht2_ge
    exact_mod_cast this
  constructor
  · have hmono : ψ₂ t1 ≤ ψ₂ t := ψ₂_mono (show (0 : ℝ) < t1 by linarith) (show (0 : ℝ) < t by linarith [hT.1]) hT.1
    refine le_trans ?_ hmono
    unfold ψ₂
    rw [← (summable_inv_add_cube (by linarith : 0 < t1)).sum_add_tsum_nat_add 10]
    have hsum_hi : ∀ K : ℕ, 2 * ∑ k ∈ Finset.range K, 1 / (t1 + (k : ℝ)) ^ 3 ≤ (psi2SumHi T.1 K : ℝ) / (S : ℝ) := by
      intro K
      induction K with
      | zero => simp [psi2SumHi]
      | succ K ih =>
          rw [Finset.sum_range_succ, mul_add, psi2SumHi]; push_cast; rw [add_div]
          refine add_le_add ih ?_
          set d := T.1 + (K : ℤ) * S
          have hd_pos : (0 : ℤ) < d := by nlinarith [S_pos_int, Int.natCast_nonneg K]
          have hcl := le_divCeil (a := 2 * S * S * S * S) (b := d * d * d) (mul_pos (mul_pos hd_pos hd_pos) hd_pos)
          calc 2 * (1 / (t1 + (K : ℝ)) ^ 3)
              = (((2 * S * S * S * S : ℤ) : ℝ) / ((d * d * d : ℤ) : ℝ)) / (S : ℝ) := by
                simp only [d, t1]; push_cast
                have hne : (T.1 : ℝ) + (K : ℝ) * (S : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
                field_simp [hS.ne', hne]
            _ ≤ (divCeil (2 * S * S * S * S) (d * d * d) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcl hS.le
    have htail_hi : 2 * ∑' j : ℕ, 1 / (t1 + ((j + 10 : ℕ) : ℝ)) ^ 3 ≤
        (divCeil (S * S * S) ((T.1 + 9 * S) * (T.1 + 10 * S)) : ℝ) / (S : ℝ) := by
      have htele := hasSum_tele3 (c := t1 + 9) (by linarith)
      have hle : ∑' j : ℕ, 1 / (t1 + ((j + 10 : ℕ) : ℝ)) ^ 3 ≤ 1 / (2 * (t1 + 9) * (t1 + 10)) := by
        have hval := htele.tsum_eq
        rw [show t1 + 9 + 1 = t1 + 10 by ring] at hval
        rw [← hval]
        refine Summable.tsum_le_tsum (fun j => ?_)
          ((summable_inv_add_cube (by linarith : 0 < t1)).comp_injective (add_left_injective 10)) htele.summable
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast
        set u : ℝ := t1 + (j : ℝ) + 10
        have hu : 1 ≤ u := by simp only [u]; linarith [Nat.cast_nonneg (α := ℝ) j]
        have he1 : t1 + 9 + (j : ℝ) = u - 1 := by simp only [u]; ring
        have he4 : t1 + ((j : ℝ) + 10) = u := by simp only [u]; ring
        rw [he1, he4]
        nlinarith [sq_nonneg u]
      have h2le : 2 * ∑' j : ℕ, 1 / (t1 + ((j + 10 : ℕ) : ℝ)) ^ 3 ≤ 1 / ((t1 + 9) * (t1 + 10)) := by
        have h := mul_le_mul_of_nonneg_left hle two_pos.le
        have heq : 2 * (1 / (2 * (t1 + 9) * (t1 + 10))) = 1 / ((t1 + 9) * (t1 + 10)) := by
          field_simp [show t1 + 9 ≠ 0 by linarith, show t1 + 10 ≠ 0 by linarith]
        linarith
      refine h2le.trans ?_
      have hd1 : (0 : ℤ) < T.1 + 9 * S := by linarith [S_pos_int]
      have hd2 : (0 : ℤ) < T.1 + 10 * S := by linarith [S_pos_int]
      have hd_pos : (0 : ℤ) < (T.1 + 9 * S) * (T.1 + 10 * S) := mul_pos hd1 hd2
      have hcl := le_divCeil (a := S * S * S) (b := (T.1 + 9 * S) * (T.1 + 10 * S)) hd_pos
      calc 1 / ((t1 + 9) * (t1 + 10))
          = (((S * S * S : ℤ) : ℝ) / (((T.1 + 9 * S) * (T.1 + 10 * S) : ℤ) : ℝ)) / (S : ℝ) := by
            simp only [t1]; push_cast
            have hne1 : (T.1 : ℝ) + 9 * (S : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
            have hne2 : (T.1 : ℝ) + 10 * (S : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
            field_simp [hS.ne', hne1, hne2]
        _ ≤ (divCeil (S * S * S) ((T.1 + 9 * S) * (T.1 + 10 * S)) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right hcl hS.le
    simp only [psi2Iv]; push_cast at htail_hi ⊢; rw [neg_div, add_div]
    linarith [hsum_hi 10, htail_hi]
  · have hmono : ψ₂ t ≤ ψ₂ t2 := ψ₂_mono (show (0 : ℝ) < t by linarith [hT.1]) (show (0 : ℝ) < t2 by linarith) hT.2
    refine hmono.trans ?_
    unfold ψ₂
    rw [← (summable_inv_add_cube (by linarith : 0 < t2)).sum_add_tsum_nat_add 10]
    have hsum_lo : ∀ K : ℕ, (psi2SumLo T.2 K : ℝ) / (S : ℝ) ≤ 2 * ∑ k ∈ Finset.range K, 1 / (t2 + (k : ℝ)) ^ 3 := by
      intro K
      induction K with
      | zero => simp [psi2SumLo]
      | succ K ih =>
          rw [Finset.sum_range_succ, mul_add, psi2SumLo]; push_cast; rw [add_div]
          refine add_le_add ih ?_
          set d := T.2 + (K : ℤ) * S
          have hd_pos : (0 : ℤ) < d := by nlinarith [S_pos_int, Int.natCast_nonneg K]
          have hfl := divFloor_le (a := 2 * S * S * S * S) (b := d * d * d) (mul_pos (mul_pos hd_pos hd_pos) hd_pos)
          calc (divFloor (2 * S * S * S * S) (d * d * d) : ℝ) / (S : ℝ)
              ≤ (((2 * S * S * S * S : ℤ) : ℝ) / ((d * d * d : ℤ) : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hfl hS.le
            _ = 2 * (1 / (t2 + (K : ℝ)) ^ 3) := by
                simp only [d, t2]; push_cast
                have hne : (T.2 : ℝ) + (K : ℝ) * (S : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
                field_simp [hS.ne', hne]
    have htail_lo : (divFloor (S * S * S) ((T.2 + 10 * S) * (T.2 + 11 * S)) : ℝ) / (S : ℝ) ≤
        2 * ∑' j : ℕ, 1 / (t2 + ((j + 10 : ℕ) : ℝ)) ^ 3 := by
      have hd1 : (0 : ℤ) < T.2 + 10 * S := by linarith [S_pos_int]
      have hd2 : (0 : ℤ) < T.2 + 11 * S := by linarith [S_pos_int]
      have hd_pos : (0 : ℤ) < (T.2 + 10 * S) * (T.2 + 11 * S) := mul_pos hd1 hd2
      have hfl := divFloor_le (a := S * S * S) (b := (T.2 + 10 * S) * (T.2 + 11 * S)) hd_pos
      have h1' : (divFloor (S * S * S) ((T.2 + 10 * S) * (T.2 + 11 * S)) : ℝ) / (S : ℝ) ≤
          1 / ((t2 + 10) * (t2 + 11)) := by
        calc (divFloor (S * S * S) ((T.2 + 10 * S) * (T.2 + 11 * S)) : ℝ) / (S : ℝ)
            ≤ (((S * S * S : ℤ) : ℝ) / (((T.2 + 10 * S) * (T.2 + 11 * S) : ℤ) : ℝ)) / (S : ℝ) :=
              div_le_div_of_nonneg_right hfl hS.le
          _ = 1 / ((t2 + 10) * (t2 + 11)) := by
              simp only [t2]; push_cast
              have hne1 : (T.2 : ℝ) + 10 * (S : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
              have hne2 : (T.2 : ℝ) + 11 * (S : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
              field_simp [hS.ne', hne1, hne2]
      refine h1'.trans ?_
      have htele := hasSum_tele3 (c := t2 + 10) (by linarith)
      have hle : 1 / (2 * (t2 + 10) * (t2 + 11)) ≤ ∑' j : ℕ, 1 / (t2 + ((j + 10 : ℕ) : ℝ)) ^ 3 := by
        have hval := htele.tsum_eq
        rw [show t2 + 10 + 1 = t2 + 11 by ring] at hval
        rw [← hval]
        refine Summable.tsum_le_tsum (fun j => ?_) htele.summable
          ((summable_inv_add_cube (by linarith : 0 < t2)).comp_injective (add_left_injective 10))
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast
        set u : ℝ := t2 + (j : ℝ) + 10
        have hu : 1 ≤ u := by simp only [u]; linarith [Nat.cast_nonneg (α := ℝ) j]
        have he1 : t2 + 10 + (j : ℝ) = u := by simp only [u]; ring
        have he4 : t2 + ((j : ℝ) + 10) = u := by simp only [u]; ring
        rw [he1, he4]
        nlinarith [sq_nonneg u]
      have h2le := mul_le_mul_of_nonneg_left hle two_pos.le
      have heq : 2 * (1 / (2 * (t2 + 10) * (t2 + 11))) = 1 / ((t2 + 10) * (t2 + 11)) := by
        field_simp [show t2 + 10 ≠ 0 by linarith, show t2 + 11 ≠ 0 by linarith]
      linarith
    simp only [psi2Iv]; push_cast at htail_lo ⊢; rw [neg_div, add_div]
    linarith [hsum_lo 10, htail_lo]

def dphiIv (T : ℤ × ℤ) : ℤ × ℤ :=
  let h := divPosIv (pow2ShiftIv T) (gammaIv T)
  let p := psiIv T
  let w := subIv (693147, 693148) p
  let p1 := psi1Iv T
  let p2 := psi2Iv T
  let w2 := mulIv w w
  let w3 := mulIv w2 w
  let wp1 := mulIv w p1
  let t1 := (3 * wp1.1, 3 * wp1.2)
  let inner := addIv (subIv t1 w3) p2
  mulIv h inner

lemma dphiIv_sound {T : ℤ × ℤ} {t : ℝ} (hT : InIv T t)
    (h1 : S ≤ T.1) (hw : T.2 - T.1 ≤ S / 5) :
    InIv (dphiIv T) (dφML t) := by
  have hh_num := pow2ShiftIv_sound hT h1 hw
  have hG_sp := gammaIv_spec hT h1 (hw.trans (by decide))
  have hh := divPosIv_sound hh_num hG_sp.1 hG_sp.2
  have hp := psiIv_sound hT h1
  have hlog2 : InIv (693147, 693148) (Real.log 2) := by
    constructor <;> norm_num [S] <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hw_iv := subIv_sound hlog2 hp
  have hp1 := psi1Iv_sound hT h1
  have hp2 := psi2Iv_sound hT h1
  have hw2 := mulIv_sound hw_iv hw_iv
  have hw3 := mulIv_sound hw2 hw_iv
  have hwp1 := mulIv_sound hw_iv hp1
  have ht1 : InIv (3 * (mulIv (subIv (693147, 693148) (psiIv T)) (psi1Iv T)).1,
      3 * (mulIv (subIv (693147, 693148) (psiIv T)) (psi1Iv T)).2) (3 * ((Real.log 2 - ψ t) * ψ₁ t)) := by
    constructor <;> push_cast <;> rw [mul_div_assoc]
    · exact mul_le_mul_of_nonneg_left hwp1.1 (by norm_num)
    · exact mul_le_mul_of_nonneg_left hwp1.2 (by norm_num)
  have hinner := addIv_sound (subIv_sound ht1 hw3) hp2
  have hres := mulIv_sound hh hinner
  have heq : hML t * (3 * ((Real.log 2 - ψ t) * ψ₁ t) - ((Real.log 2 - ψ t) * (Real.log 2 - ψ t) * (Real.log 2 - ψ t)) + ψ₂ t) =
      dφML t := by
    unfold dφML; ring
  have hres' : InIv (dphiIv T) (hML t * (3 * ((Real.log 2 - ψ t) * ψ₁ t) -
      ((Real.log 2 - ψ t) * (Real.log 2 - ψ t) * (Real.log 2 - ψ t)) + ψ₂ t)) := hres
  rwa [heq] at hres'

def f3LbOn (x1 x2 : ℤ) : ℤ :=
  let d1 := dphiIv (x1 + S, x2 + S)
  let d2 := dphiIv (2 * x1 + S, 2 * x2 + S)
  let d3 := dphiIv (3 * x1 + S, 3 * x2 + S)
  let d4 := dphiIv (4 * x1 + S, 4 * x2 + S)
  let d5 := dphiIv (5 * x1 + S, 5 * x2 + S)
  let d6 := dphiIv (6 * x1 + S, 6 * x2 + S)
  let d7 := dphiIv (7 * x1 + S, 7 * x2 + S)
  divFloor (1 * d1.1) 10
    - divCeil (8 * d2.2) 100
    + divFloor (27 * d3.1) 1000
    - divCeil (64 * d4.2) 10000
    + divFloor (125 * d5.1) 100000
    - divCeil (216 * d6.2) 1000000
    + divFloor (343 * d7.1) 10000000
    - 6000

lemma f3LbOn_sound {x1 x2 : ℤ} {x : ℝ} (hX : InIv (x1, x2) x)
    (h0 : 0 ≤ x1) (hw : x2 - x1 ≤ 10000) :
    (f3LbOn x1 x2 : ℝ) / (S : ℝ) ≤ F₃ x := by
  have hS := S_pos_real
  have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast h0) hS.le) hX.1
  have ha0 : 0 ≤ a := a_pos.le
  have hsum : Summable (fun n : ℕ => (-a) ^ n * (n : ℝ) ^ 3 * (-dφML ((n : ℝ) * x + 1))) := by
    refine Summable.of_norm_bounded ((summable_nat_pow_mul_a_pow 3 (by norm_num)).mul_left 900) (fun n => ?_)
    have ht1 : 1 ≤ (n : ℝ) * x + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hx0]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3), abs_neg]
    calc a ^ n * (n : ℝ) ^ 3 * |dφML ((n : ℝ) * x + 1)|
        ≤ a ^ n * (n : ℝ) ^ 3 * 900 := mul_le_mul_of_nonneg_left (global_ML_bounds ht1).2.2 (by positivity)
      _ = 900 * ((n : ℝ) ^ 3 * a ^ n) := by ring
  unfold F₃
  rw [← hsum.sum_add_tsum_nat_add 8]
  have hpow_bd : ∀ m : ℕ, (1 / 10 : ℝ) ^ (m + 8) * ((m + 8 : ℕ) : ℝ) ^ 3 ≤ (512 / 100000000 : ℝ) * (1 / 5 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        have hm8 : (8 : ℝ) ≤ ((m + 8 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ m + 8 by omega)
        have hstep : (((m + 8 : ℕ) : ℝ) + 1) ^ 3 ≤ 2 * ((m + 8 : ℕ) : ℝ) ^ 3 := by
          nlinarith [sq_nonneg (((m + 8 : ℕ) : ℝ) - 8)]
        rw [show m + 1 + 8 = (m + 8) + 1 by omega, pow_succ (1 / 10 : ℝ), pow_succ (1 / 5 : ℝ)]
        have hcast : (((m + 8) + 1 : ℕ) : ℝ) = ((m + 8 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        calc ((1 / 10 : ℝ) ^ (m + 8) * (1 / 10)) * (((m + 8 : ℕ) : ℝ) + 1) ^ 3
            ≤ ((1 / 10 : ℝ) ^ (m + 8) * (1 / 10)) * (2 * ((m + 8 : ℕ) : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = ((1 / 10 : ℝ) ^ (m + 8) * ((m + 8 : ℕ) : ℝ) ^ 3) * (1 / 5) := by ring
          _ ≤ ((512 / 100000000 : ℝ) * (1 / 5 : ℝ) ^ m) * (1 / 5) :=
              mul_le_mul_of_nonneg_right ih (by norm_num)
          _ = (512 / 100000000 : ℝ) * ((1 / 5 : ℝ) ^ m * (1 / 5)) := by ring
  have htail_bd : ∀ m : ℕ, ‖(-a) ^ (m + 8) * ((m + 8 : ℕ) : ℝ) ^ 3 * (-dφML (((m + 8 : ℕ) : ℝ) * x + 1))‖ ≤
      (900 * 512 / 100000000 : ℝ) * (1 / 5 : ℝ) ^ m := by
    intro m
    have ht1 : 1 ≤ ((m + 8 : ℕ) : ℝ) * x + 1 := by linarith [mul_nonneg (Nat.cast_nonneg (m + 8)) hx0]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos a_pos,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3), abs_neg, a_eq]
    calc (1 / 10 : ℝ) ^ (m + 8) * ((m + 8 : ℕ) : ℝ) ^ 3 * |dφML (((m + 8 : ℕ) : ℝ) * x + 1)|
        ≤ (1 / 10 : ℝ) ^ (m + 8) * ((m + 8 : ℕ) : ℝ) ^ 3 * 900 :=
          mul_le_mul_of_nonneg_left (global_ML_bounds ht1).2.2 (by positivity)
      _ ≤ ((512 / 100000000 : ℝ) * (1 / 5 : ℝ) ^ m) * 900 :=
          mul_le_mul_of_nonneg_right (hpow_bd m) (by norm_num)
      _ = (900 * 512 / 100000000 : ℝ) * (1 / 5 : ℝ) ^ m := by ring
  have hgeom : Summable (fun m : ℕ => (900 * 512 / 100000000 : ℝ) * (1 / 5 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_ge : -((6000 : ℝ) / (S : ℝ)) ≤
      ∑' m : ℕ, (-a) ^ (m + 8) * ((m + 8 : ℕ) : ℝ) ^ 3 * (-dφML (((m + 8 : ℕ) : ℝ) * x + 1)) := by
    have hsum_t : Summable (fun m : ℕ => (-a) ^ (m + 8) * ((m + 8 : ℕ) : ℝ) ^ 3 * (-dφML (((m + 8 : ℕ) : ℝ) * x + 1))) :=
      Summable.of_norm_bounded hgeom htail_bd
    have h1 : ‖∑' m : ℕ, (-a) ^ (m + 8) * ((m + 8 : ℕ) : ℝ) ^ 3 * (-dφML (((m + 8 : ℕ) : ℝ) * x + 1))‖ ≤
        ∑' m : ℕ, (900 * 512 / 100000000 : ℝ) * (1 / 5 : ℝ) ^ m :=
      (norm_tsum_le_tsum_norm hsum_t.norm).trans (Summable.tsum_le_tsum htail_bd hsum_t.norm hgeom)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), Real.norm_eq_abs] at h1
    have hnum : (900 * 512 / 100000000 : ℝ) * (1 - 1 / 5 : ℝ)⁻¹ ≤ (6000 : ℝ) / (S : ℝ) := by norm_num [S]
    have hle_abs : |∑' m : ℕ, (-a) ^ (m + 8) * ((m + 8 : ℕ) : ℝ) ^ 3 * (-dφML (((m + 8 : ℕ) : ℝ) * x + 1))| ≤
        (6000 : ℝ) / (S : ℝ) := h1.trans hnum
    exact (neg_le_neg hle_abs).trans (neg_abs_le _)
  -- Helper for n * x + 1
  have hterm_iv : ∀ n : ℕ, n ≤ 7 → InIv (dphiIv ((n : ℤ) * x1 + S, (n : ℤ) * x2 + S)) (dφML ((n : ℝ) * x + 1)) := by
    intro n hn
    have hT : InIv ((n : ℤ) * x1 + S, (n : ℤ) * x2 + S) ((n : ℝ) * x + 1) := by
      constructor <;> push_cast <;> rw [add_div, div_self hS.ne', mul_div_assoc]
      · exact add_le_add (mul_le_mul_of_nonneg_left hX.1 (Nat.cast_nonneg n)) le_rfl
      · exact add_le_add (mul_le_mul_of_nonneg_left hX.2 (Nat.cast_nonneg n)) le_rfl
    have h1' : S ≤ (n : ℤ) * x1 + S := by nlinarith
    have hw' : ((n : ℤ) * x2 + S) - ((n : ℤ) * x1 + S) ≤ S / 5 := by
      have hn7 : (n : ℤ) ≤ 7 := by exact_mod_cast hn
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      have hdiv5 : S / 5 = 200000 := by decide
      rw [hdiv5]
      have hdiff : ((n : ℤ) * x2 + S) - ((n : ℤ) * x1 + S) = (n : ℤ) * (x2 - x1) := by ring
      rw [hdiff]
      nlinarith
    exact dphiIv_sound hT h1' hw'
  have hd1 := hterm_iv 1 (by omega)
  have hd2 := hterm_iv 2 (by omega)
  have hd3 := hterm_iv 3 (by omega)
  have hd4 := hterm_iv 4 (by omega)
  have hd5 := hterm_iv 5 (by omega)
  have hd6 := hterm_iv 6 (by omega)
  have hd7 := hterm_iv 7 (by omega)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hd1 hd2 hd3 hd4 hd5 hd6 hd7
  have hodd : ∀ (c d : ℤ) (I : ℤ × ℤ) (v : ℝ), 0 < c → 0 < d → InIv I v →
      (divFloor (c * I.1) d : ℝ) / (S : ℝ) ≤ ((c : ℝ) / (d : ℝ)) * v := by
    intro c d I v hc hd hI
    have hfl := divFloor_le (a := c * I.1) (b := d) hd
    calc (divFloor (c * I.1) d : ℝ) / (S : ℝ)
        ≤ (((c * I.1 : ℤ) : ℝ) / (d : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hfl hS.le
      _ = ((c : ℝ) / (d : ℝ)) * ((I.1 : ℝ) / (S : ℝ)) := by push_cast; ring
      _ ≤ ((c : ℝ) / (d : ℝ)) * v := mul_le_mul_of_nonneg_left hI.1 (div_nonneg (by exact_mod_cast hc.le) (by exact_mod_cast hd.le))
  have heven : ∀ (c d : ℤ) (I : ℤ × ℤ) (v : ℝ), 0 < c → 0 < d → InIv I v →
      -((divCeil (c * I.2) d : ℝ) / (S : ℝ)) ≤ -(((c : ℝ) / (d : ℝ)) * v) := by
    intro c d I v hc hd hI
    have hcl := le_divCeil (a := c * I.2) (b := d) hd
    have hle : ((c : ℝ) / (d : ℝ)) * v ≤ (divCeil (c * I.2) d : ℝ) / (S : ℝ) := by
      calc ((c : ℝ) / (d : ℝ)) * v
          ≤ ((c : ℝ) / (d : ℝ)) * ((I.2 : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left hI.2 (div_nonneg (by exact_mod_cast hc.le) (by exact_mod_cast hd.le))
        _ = (((c * I.2 : ℤ) : ℝ) / (d : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ (divCeil (c * I.2) d : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcl hS.le
    linarith
  have h1_le := hodd 1 10 _ _ (by decide) (by decide) hd1
  have h2_le := heven 8 100 _ _ (by decide) (by decide) hd2
  have h3_le := hodd 27 1000 _ _ (by decide) (by decide) hd3
  have h4_le := heven 64 10000 _ _ (by decide) (by decide) hd4
  have h5_le := hodd 125 100000 _ _ (by decide) (by decide) hd5
  have h6_le := heven 216 1000000 _ _ (by decide) (by decide) hd6
  have h7_le := hodd 343 10000000 _ _ (by decide) (by decide) hd7
  have hsum8 : ∑ n ∈ Finset.range 8, (-a) ^ n * (n : ℝ) ^ 3 * (-dφML ((n : ℝ) * x + 1)) =
      (1 / 10 : ℝ) * dφML (x + 1)
      - (8 / 100 : ℝ) * dφML (2 * x + 1)
      + (27 / 1000 : ℝ) * dφML (3 * x + 1)
      - (64 / 10000 : ℝ) * dφML (4 * x + 1)
      + (125 / 100000 : ℝ) * dφML (5 * x + 1)
      - (216 / 1000000 : ℝ) * dφML (6 * x + 1)
      + (343 / 10000000 : ℝ) * dφML (7 * x + 1) := by
    simp [Finset.sum_range_succ, a_eq]
    ring
  rw [hsum8]
  simp only [f3LbOn]
  push_cast at h1_le h2_le h3_le h4_le h5_le h6_le h7_le htail_ge ⊢
  simp only [sub_div, add_div]
  linarith

def checkTree (step : ℤ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => decide (0 < f3LbOn ((lo : ℤ) * step) (((lo + 1 : ℕ) : ℤ) * step))
  | d + 1, lo, n =>
      if n ≤ 1 then decide (0 < f3LbOn ((lo : ℤ) * step) (((lo + 1 : ℕ) : ℤ) * step))
      else
        let half := n / 2
        checkTree step d lo half && checkTree step d (lo + half) (n - half)

lemma checkTree_sound {step : ℤ} : ∀ (d lo n : ℕ), 1 ≤ n → n ≤ 2 ^ d →
    checkTree step d lo n = true →
    ∀ j : ℕ, lo ≤ j → j < lo + n → 0 < f3LbOn ((j : ℤ) * step) (((j + 1 : ℕ) : ℤ) * step) := by
  intro d
  induction d with
  | zero =>
      intro lo n hn1 hn2 h j hj1 hj2
      have hn_eq : n = 1 := by omega
      have hj_eq : j = lo := by omega
      subst hj_eq
      simpa [checkTree] using h
  | succ d ih =>
      intro lo n hn1 hn2 h j hj1 hj2
      simp only [checkTree] at h
      split_ifs at h with hle1
      · have hj_eq : j = lo := by omega
        subst hj_eq
        simpa using h
      · rw [Bool.and_eq_true] at h
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have hhalf1 : 1 ≤ n / 2 := by omega
        have hhalf2 : n / 2 ≤ 2 ^ d := by omega
        have hrem1 : 1 ≤ n - n / 2 := by omega
        have hrem2 : n - n / 2 ≤ 2 ^ d := by omega
        by_cases hlt : j < lo + n / 2
        · exact ih lo (n / 2) hhalf1 hhalf2 h.1 j hj1 hlt
        · exact ih (lo + n / 2) (n - n / 2) hrem1 hrem2 h.2 j (by omega) (by omega)

lemma checkChunk0 : checkTree 10000 5 0 25 = true := by decide
lemma checkChunk1 : checkTree 10000 5 25 25 = true := by decide
lemma checkChunk2 : checkTree 10000 5 50 25 = true := by decide
lemma checkChunk3a : checkTree 10000 3 75 7 = true := by decide
lemma checkChunk3b : checkTree 10000 3 82 6 = true := by decide
lemma checkChunk3c : checkTree 10000 3 88 6 = true := by decide
lemma checkChunk3d : checkTree 10000 3 94 6 = true := by decide

lemma checkAll_sound {j : ℕ} (hj : j < 100) :
    0 < f3LbOn ((j : ℤ) * 10000) (((j + 1 : ℕ) : ℤ) * 10000) := by
  by_cases h1 : j < 25
  · exact checkTree_sound 5 0 25 (by norm_num) (by norm_num) checkChunk0 j (Nat.zero_le j) h1
  · by_cases h2 : j < 50
    · exact checkTree_sound 5 25 25 (by norm_num) (by norm_num) checkChunk1 j (by omega) (by omega)
    · by_cases h3 : j < 75
      · exact checkTree_sound 5 50 25 (by norm_num) (by norm_num) checkChunk2 j (by omega) (by omega)
      · by_cases h4 : j < 82
        · exact checkTree_sound 3 75 7 (by norm_num) (by norm_num) checkChunk3a j (by omega) (by omega)
        · by_cases h5 : j < 88
          · exact checkTree_sound 3 82 6 (by norm_num) (by norm_num) checkChunk3b j (by omega) (by omega)
          · by_cases h6 : j < 94
            · exact checkTree_sound 3 88 6 (by norm_num) (by norm_num) checkChunk3c j (by omega) (by omega)
            · exact checkTree_sound 3 94 6 (by norm_num) (by norm_num) checkChunk3d j (by omega) (by omega)

lemma F₃_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < F₃ x := by
  have hS := S_pos_real
  set j : ℕ := ⌊100 * x⌋₊
  have hj_lt : j < 100 := by
    have hlt : 100 * x < 100 := by linarith [hx.2]
    exact (Nat.floor_lt (by linarith [hx.1])).mpr (by exact_mod_cast hlt)
  have hpos_int : 0 < f3LbOn ((j : ℤ) * 10000) (((j + 1 : ℕ) : ℤ) * 10000) :=
    checkAll_sound hj_lt
  have hX : InIv ((j : ℤ) * 10000, ((j + 1 : ℕ) : ℤ) * 10000) x := by
    constructor
    · have hfl : (j : ℝ) ≤ 100 * x := Nat.floor_le (by linarith [hx.1])
      push_cast; norm_num [S]; linarith
    · have hlt : 100 * x < (j : ℝ) + 1 := Nat.lt_floor_add_one (100 * x)
      push_cast; norm_num [S]; linarith
  have hbd := f3LbOn_sound hX (mul_nonneg (Int.natCast_nonneg j) (by decide))
    (show ((j + 1 : ℕ) : ℤ) * 10000 - (j : ℤ) * 10000 ≤ 10000 by push_cast; linarith)
  have hpos_real : (0 : ℝ) < (f3LbOn ((j : ℤ) * 10000) (((j + 1 : ℕ) : ℤ) * 10000) : ℝ) / (S : ℝ) :=
    div_pos (by exact_mod_cast hpos_int) hS
  exact lt_of_lt_of_le hpos_real hbd

lemma F₂_strictMonoOn : StrictMonoOn F₂ (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_F₂ (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(hasDerivAt_F₂ hx.1).deriv]
  exact F₃_pos hx

lemma F₂_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < F₂ x := by
  have h0 := F₂_zero_pos
  have hlt := F₂_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  linarith

lemma F₁_strictMonoOn : StrictMonoOn F₁ (Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx => (hasDerivAt_F₁ hx.1).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_F₁ hx.1).deriv]
  exact F₂_pos hx

lemma strictMonoOn_f : StrictMonoOn f (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [f_eq_pi_div_a_mul_F₁ hx, f_eq_pi_div_a_mul_F₁ hy]
  exact mul_lt_mul_of_pos_left (F₁_strictMonoOn hx hy hxy) (div_pos Real.pi_pos a_pos)

end OMA.Proof_mo_439204

theorem OMA.solution : type_of% @OMA.S_mo_439204.main :=
  ⟨fun _ hx => OMA.Proof_mo_439204.integrableOn_integrand hx, OMA.Proof_mo_439204.strictMonoOn_f⟩



import OMAStatements.S_mo_235506
import Mathlib

namespace MO235506
open Complex Filter Topology

noncomputable abbrev f0 : ℂ → ℂ := fun z => exp (-z) + z * exp (-z / 2)
noncomputable abbrev a0 : ℕ → ℂ := fun n => 1 - 2 * (n : ℂ) * (1 / 2 : ℂ) ^ n

lemma hs1 (w : ℂ) : HasSum (fun n : ℕ => (-w) ^ n / (n.factorial : ℂ)) (exp (-w)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp (-w)

noncomputable def term2 (w : ℂ) (n : ℕ) : ℂ :=
  2 * (n : ℂ) * (1 / 2 : ℂ) ^ n * (-w) ^ n / (n.factorial : ℂ)

lemma hs2 (w : ℂ) : HasSum (term2 w) (-w * exp (-w / 2)) := by
  have h := (hs1 (w / 2)).mul_left (-w)
  have e : (fun n : ℕ => term2 w (n + 1)) = (fun i : ℕ => -w * ((-(w / 2)) ^ i /
      (i.factorial : ℂ))) := by
    funext n
    simp only [term2]
    rw [neg_pow (w / 2), neg_pow w, Nat.factorial_succ]
    simp only [div_pow, one_pow]
    push_cast
    field_simp
    ring
  rw [← e] at h
  have h0 := h.zero_add
  have z : term2 w 0 = 0 := by simp [term2]
  rw [z, zero_add] at h0
  rw [neg_div]
  exact h0

lemma series (w : ℂ) : f0 w = ∑' n, a0 n * (-w) ^ n / (n.factorial : ℂ) := by
  have h := (hs1 w).sub (hs2 w)
  have e1 : exp (-w) - -w * exp (-w / 2) = f0 w := by simp only [f0]; ring
  have e2 : (fun n : ℕ => (-w) ^ n / (n.factorial : ℂ) - term2 w n) =
      (fun n : ℕ => a0 n * (-w) ^ n / (n.factorial : ℂ)) := by
    funext n; simp only [a0, term2]; ring
  rw [e1, e2] at h
  exact h.tsum_eq.symm

lemma tend : Tendsto a0 atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
  rw [Complex.ofReal_zero] at hc
  have := (tendsto_const_nhds (x := (1 : ℂ))).sub (hc.const_mul 2)
  rw [mul_zero, sub_zero] at this
  refine this.congr (fun n => ?_)
  simp only [a0, Function.comp]
  push_cast
  ring

lemma aux (k : ℕ) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun r : ℝ => r ^ k * Real.exp (-(b * r))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hb)
  have h2 := h.const_mul (b ^ k)⁻¹
  rw [mul_zero] at h2
  refine h2.congr (fun r => ?_)
  simp only [Function.comp, id]
  rw [mul_pow]
  field_simp

lemma radial (θ : ℝ) (hθ : |θ| < Real.pi / 2) :
    Tendsto (fun r : ℝ => (r * exp (θ * I)) * f0 (r * exp (θ * I))) atTop (𝓝 0) := by
  have hc : 0 < Real.cos θ := by
    apply Real.cos_pos_of_mem_Ioo
    rw [abs_lt] at hθ
    exact ⟨hθ.1, hθ.2⟩
  set c := Real.cos θ
  have hb : ∀ r : ℝ, 0 < r → ‖(r * exp (θ * I)) * f0 (r * exp (θ * I))‖ ≤
      r ^ 1 * Real.exp (-(c * r)) + r ^ 2 * Real.exp (-((c / 2) * r)) := by
    intro r hr
    set w : ℂ := r * exp (θ * I) with hw
    have hwn : ‖w‖ = r := by
      rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
    have hre : w.re = r * c := by
      rw [hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have e1 : ‖exp (-w)‖ = Real.exp (-(c * r)) := by
      rw [Complex.norm_exp, Complex.neg_re, hre]; ring_nf
    have e2 : ‖exp (-w / 2)‖ = Real.exp (-((c / 2) * r)) := by
      rw [Complex.norm_exp, Complex.div_ofNat_re, Complex.neg_re, hre]; ring_nf
    calc ‖w * f0 w‖ = ‖w‖ * ‖exp (-w) + w * exp (-w / 2)‖ := by rw [norm_mul]
      _ ≤ ‖w‖ * (‖exp (-w)‖ + ‖w‖ * ‖exp (-w / 2)‖) := by
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_mul])
      _ = r ^ 1 * Real.exp (-(c * r)) + r ^ 2 * Real.exp (-((c / 2) * r)) := by
          rw [hwn, e1, e2]; ring
  have hlim := (aux 1 c hc).add (aux 2 (c / 2) (by positivity))
  rw [add_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact hb r hr

lemma unbounded (C : ℝ) (hC : ∀ x : ℝ, 0 < x → ‖f0 (x * I)‖ < C) : False := by
  set x : ℝ := max C 0 + 2
  have hx : 0 < x := by positivity
  have h := hC x hx
  have e1 : ‖exp (-(x * I))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have e2 : ‖(x : ℂ) * I * exp (-(x * I) / 2)‖ = x := by
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hx]
    simp
  have key : ‖(x : ℂ) * I * exp (-(x * I) / 2)‖ ≤ ‖f0 (x * I)‖ + ‖exp (-(x * I))‖ := by
    have : (x : ℂ) * I * exp (-(x * I) / 2) = f0 (x * I) - exp (-(x * I)) := by
      simp only [f0]; ring
    rw [this]
    exact norm_sub_le _ _
  rw [e1, e2] at key
  have : C ≤ max C 0 := le_max_left _ _
  linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_235506.main) := by
  intro h
  obtain ⟨C, hC⟩ := h f0 a0 1 (by fun_prop) series tend radial
  exact unbounded C hC

end MO235506

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235506.main) := MO235506.disproof

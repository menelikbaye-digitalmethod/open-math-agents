import OMAStatements.S_mo_382980
import Mathlib
open OMA.S_mo_382980 Filter MeasureTheory Topology
theorem OMA.solution : type_of% @OMA.S_mo_382980.main := by
  rintro ⟨Φ, H, hU, _⟩
  let φ := fun (f : ℝ → ℂ) => Φ (fun _ => f) false
  have const_eq (a : ℂ) : φ (fun _ => a) = a := congrFun (H.const_eq a) false
  have add_eq (f g : ℝ → ℂ) (hf : B f) (hg : B g) : φ (f+g) = φ f + φ g := congrFun (H.add_eq (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)) false
  have mul_eq (f g : ℝ → ℂ) (hf : B f) (hg : B g) : φ (f*g) = φ f * φ g := congrFun (H.mul_eq (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)) false
  have hu : φ u = 1 := congrFun hU false
  let c : ℂ → ℝ → ℂ := fun a _ => a
  have bc (a : ℂ) : B (c a) := ⟨aestronglyMeasurable_const, ‖a‖, Filter.Eventually.of_forall fun _ => le_rfl⟩
  have un (x : ℝ) : ‖u x‖ = 1 := by simp [u, Complex.norm_exp]
  have cu : Continuous u := by unfold u; fun_prop
  have bu : B u := ⟨cu.aestronglyMeasurable, 1, Filter.Eventually.of_forall fun x => (un x).le⟩
  let v := c (1/2) * (c 1 + u)
  have vs (x : ℝ) : v x = Complex.exp ((x : ℂ) * Complex.I) * Real.cos x := by
    change (1/2 : ℂ) * (1 + Complex.exp ((x : ℂ) * Complex.I)^2) = _
    rw [Complex.ofReal_cos, Complex.cos]
    have He (a : ℂ) : Complex.exp a * Complex.exp (-a) = 1 := by rw [← Complex.exp_add]; simp
    simp only [neg_mul, mul_neg]
    linear_combination -He ((x : ℂ) * Complex.I) / 2
  have vn (x : ℝ) : ‖v x‖ = |Real.cos x| := by rw [vs, norm_mul, Complex.norm_real]; simp [Complex.norm_exp, Real.norm_eq_abs]
  have ba : B (c 1 + u) := ⟨(bc 1).1.add bu.1, 2, Filter.Eventually.of_forall fun x => (norm_add_le _ _).trans (by norm_num [c, un])⟩
  have cv : Continuous v := continuous_const.mul (continuous_const.add cu)
  have bound (n : ℕ) (x : ℝ) : ‖(v^n) x‖ ≤ 1 := by
    change ‖v x ^ n‖ ≤ 1
    rw [norm_pow, vn]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have bpow (n : ℕ) : B (v ^ n) := ⟨(cv.pow n).aestronglyMeasurable, 1, Filter.Eventually.of_forall (bound n)⟩
  have bv : B v := by simpa using bpow 1
  have val : φ v = 1 := by change φ (c _ * (c _ + u)) = _; rw [mul_eq _ _ (bc _) ba, add_eq _ _ (bc _) bu, const_eq, const_eq, hu]; norm_num
  have hp (n : ℕ) : φ (v^n) = 1 := by
    induction n with
    | zero => rw [pow_zero]; exact const_eq 1
    | succ n ih => rw [pow_succ, mul_eq _ _ (bpow n) bv, ih, val, one_mul]
  have lim := H.normal (fun n _ => v^n) (fun n _ => bpow n) ⟨1, fun n _ => Filter.Eventually.of_forall (bound n)⟩ (by
    intro b
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := Real.pi))] with x hx
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [vn, abs_lt]; constructor
    · simpa using Real.strictAntiOn_cos (Set.mem_Icc_of_Ioo hx) (Set.right_mem_Icc.mpr Real.pi_pos.le) hx.2
    · simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) (Set.mem_Icc_of_Ioo hx) hx.1) false
  change Tendsto (fun n => φ (v^n)) atTop (𝓝 0) at lim
  simp [hp] at lim

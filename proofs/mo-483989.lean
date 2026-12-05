import OMAStatements.S_mo_483989
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure of a centered Cauchy–Riemann march on an open interval

For every fixed mesh ratio between zero and `3/32` and every positive target
height, there are a real interval and one fixed holomorphic datum for which
the march is unbounded. The proof tests the marching operators on independent
exponential modes, then applies uniform boundedness on the space of absolutely
summable complex coefficients. The final counterexample has ratio `1/16`,
target `16i`, interval `(-2, 2)`, and sampling window `[-1, 1]`.
-/

namespace CauchyRiemannCounterexample

open Complex Filter Topology OMA.S_mo_483989

noncomputable abbrev Coeff := lp (fun _ : ℕ => ℂ) 1
noncomputable abbrev Functional := Coeff →L[ℂ] ℂ

noncomputable def coord (k : ℕ) : Functional := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 1 k
noncomputable def basisVector (k : ℕ) : Coeff := lp.single 1 k 1
noncomputable def phase (z : ℂ) : ℂ := (1 / 8 : ℂ) * exp (z * (Real.log 2 : ℂ))
noncomputable def kernel (z : ℂ) : Functional := ∑' k : ℕ, phase z ^ k • coord k
noncomputable def field (a : Coeff) (z : ℂ) : ℂ := kernel z a

theorem coord_bound (k : ℕ) : ‖coord k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  change ‖a k‖ ≤ 1 * ‖a‖
  simpa only [one_mul] using (lp.norm_apply_le_norm (p := 1) one_ne_zero a k)

theorem phase_bound (z : ℂ) (hz : z.re < 2) : ‖phase z‖ ≤ 1 / 2 := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hExp : Real.exp (z.re * Real.log 2) ≤ 4 := by
    calc
      _ ≤ Real.exp (2 * Real.log 2) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz.le hLog.le)
      _ = 4 := by rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  unfold phase
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hNorm : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
  rw [hNorm]
  linarith

theorem term_bound (k : ℕ) (z : ℂ) (hz : z.re < 2) :
    ‖phase z ^ k • coord k‖ ≤ (1 / 2 : ℝ) ^ k := by
  rw [norm_smul, norm_pow]
  calc
    _ ≤ (1 / 2 : ℝ)^k * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (phase_bound z hz) _) (coord_bound k) (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem kernel_holomorphic : DifferentiableOn ℂ kernel {z : ℂ | z.re < 2} := by
  apply Complex.differentiableOn_tsum_of_summable_norm (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  · intro k
    unfold phase
    fun_prop
  · exact isOpen_lt Complex.continuous_re continuous_const
  · exact term_bound

theorem field_holomorphic (a : Coeff) : DifferentiableOn ℂ (field a) {z : ℂ | z.re < 2} :=
  kernel_holomorphic.clm_apply (differentiableOn_const a)

theorem field_basis (z : ℂ) (hz : z.re < 2) (N : ℕ) : field (basisVector N) z = phase z ^ N := by
  have hsum : Summable (fun k : ℕ => phase z ^ k • coord k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).of_norm_bounded (fun k => term_bound k z hz)
  let ev := ContinuousLinearMap.apply ℂ ℂ (basisVector N)
  change ev (∑' k : ℕ, phase z ^ k • coord k) = _
  rw [ev.map_tsum hsum, tsum_eq_single N]
  · change phase z ^ N * (lp.single (E := fun _ : ℕ => ℂ) 1 N (1 : ℂ) N) = _
    rw [lp.single_apply_self, mul_one]
  · intro k hk
    change phase z ^ k * (lp.single (E := fun _ : ℕ => ℂ) 1 N (1 : ℂ) k) = 0
    rw [lp.single_apply_ne _ _ _ hk, mul_zero]


/-- The finite stencil at node zero uses only the initial dependency window. -/
theorem steps_local (ratio : ℝ) (u v : ℤ → ℂ) (m : ℕ) (j : ℤ)
    (h : ∀ k : ℤ, j - (m : ℤ) ≤ k → k ≤ j + (m : ℤ) → u k = v k) :
    ((centeredStep ratio)^[m]) u j = ((centeredStep ratio)^[m]) v j := by
  induction m generalizing j with
  | zero => simpa using h j (by simp) (by simp)
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', centeredStep, centeredStep]
    have near (k : ℤ) (hl : j - 1 ≤ k) (hu : k ≤ j + 1) :
        ((centeredStep ratio)^[m]) u k = ((centeredStep ratio)^[m]) v k := by
      apply ih
      intro l hl' hu'
      exact h l (by omega) (by omega)
    rw [near j (by omega) (by omega), near (j+1) (by omega) (by omega),
      near (j-1) (by omega) (by omega)]

noncomputable def evolve (c : ℂ) (row : ℤ → Functional) : ℕ → ℤ → Functional
  | 0 => row
  | m + 1 => fun j => evolve c row m j + c • (evolve c row m (j+1) - evolve c row m (j-1))

theorem evolve_apply (ratio : ℝ) (row : ℤ → Functional) (a : Coeff) (m : ℕ) (j : ℤ) :
    evolve (I / (2 * (ratio : ℂ))) row m j a =
      ((centeredStep ratio)^[m]) (fun k => row k a) j := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    simp only [evolve, Function.iterate_succ_apply', centeredStep, add_apply, sub_apply,
      smul_apply, smul_eq_mul, ih]

noncomputable def mesh (n : ℕ) (j : ℤ) : ℝ := (j : ℝ) / (n + 1 : ℕ)

theorem phase_mesh_pow (n : ℕ) (j : ℤ) :
    phase ((mesh n j : ℝ) : ℂ) ^ (n+1) = (1/8 : ℂ)^(n+1) * (2 : ℂ)^j := by
  have hN : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have he : ((n + 1 : ℕ) : ℂ) * (((mesh n j : ℝ) : ℂ) * (Real.log 2 : ℂ)) =
      (j : ℂ) * (Real.log 2 : ℂ) := by
    unfold mesh
    push_cast at *
    field_simp
  have htwo : exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [phase, mul_pow, ← Complex.exp_nat_mul, he, Complex.exp_int_mul, htwo]

noncomputable def marchOp (ratio : ℝ) (n : ℕ) : Functional :=
  evolve (I / (2 * (ratio : ℂ))) (fun j => kernel ((mesh n j : ℝ) : ℂ)) (n+1) 0

noncomputable def gain (ratio : ℝ) : ℂ := 1 + (I / (2 * (ratio : ℂ))) * (2 - 1/2)

theorem centeredStep_mode (ratio : ℝ) (c : ℂ) :
    centeredStep ratio (fun j : ℤ => c * (2 : ℂ)^j) =
      fun j : ℤ => c * gain ratio * (2 : ℂ)^j := by
  funext j
  simp only [centeredStep, gain, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),
    zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_one]
  ring

theorem centeredSteps_mode (ratio : ℝ) (c : ℂ) (m : ℕ) :
    ((centeredStep ratio)^[m]) (fun j : ℤ => c * (2 : ℂ)^j) =
      fun j : ℤ => c * (gain ratio)^m * (2 : ℂ)^j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, centeredStep_mode]
    funext j
    rw [pow_succ, mul_assoc c]

theorem diagonal (ratio : ℝ) (n : ℕ) :
    marchOp ratio n (basisVector (n+1)) = ((1/8 : ℂ) * gain ratio)^(n+1) := by
  unfold marchOp
  rw [evolve_apply]
  calc
    _ = ((centeredStep ratio)^[n+1]) (fun j : ℤ => (1/8 : ℂ)^(n+1) * (2 : ℂ)^j) 0 := by
      apply steps_local
      intro j _ hu
      have hle : (j : ℝ) ≤ (n + 1 : ℕ) := by
        simp only [zero_add] at hu
        exact_mod_cast hu
      have hz : (((mesh n j : ℝ) : ℂ)).re < 2 := by
        rw [Complex.ofReal_re, mesh]
        have ht := (div_le_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr hle
        linarith
      exact (field_basis _ hz (n+1)).trans (phase_mesh_pow n j)
    _ = _ := by rw [centeredSteps_mode]; simp [mul_pow]

theorem gain_gt_one {ratio : ℝ} (hr : 0 < ratio) (hsmall : ratio < 3/32) :
    1 < ‖(1/8 : ℂ) * gain ratio‖ := by
  have hc : (ratio : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have heq : (1/8 : ℂ) * gain ratio = ((1/8 : ℝ) : ℂ) + ((3 / (32 * ratio) : ℝ) : ℂ) * I := by
    unfold gain
    push_cast
    field_simp [hc]
    ring
  have hIm : ((1/8 : ℂ) * gain ratio).im = 3 / (32 * ratio) := by
    rw [heq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
  have hLower : 1 < 3 / (32 * ratio) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  rw [← hIm] at hLower
  exact hLower.trans_le ((le_abs_self _).trans (abs_im_le_norm _))

theorem exists_unbounded_datum {ratio : ℝ} (hr : 0 < ratio) (hsmall : ratio < 3/32) :
    ∃ a : Coeff, ¬ ∃ C : ℝ, ∀ n, ‖marchOp ratio n a‖ ≤ C := by
  by_contra h
  have pointwise (a : Coeff) : ∃ C : ℝ, ∀ n, ‖marchOp ratio n a‖ ≤ C := by
    by_contra ha
    exact h ⟨a, ha⟩
  obtain ⟨C, hC⟩ := banach_steinhaus pointwise
  have hg := gain_gt_one hr hsmall
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hg
  have hNext : ‖(1/8 : ℂ) * gain ratio‖^m ≤ ‖(1/8 : ℂ) * gain ratio‖^(m+1) :=
    pow_le_pow_right₀ hg.le (Nat.le_succ m)
  have h := (marchOp ratio m).le_opNorm (basisVector (m+1))
  have hOne : ‖basisVector (m+1)‖ = 1 := by
    rw [basisVector, lp.norm_single zero_lt_one, norm_one]
  rw [diagonal, norm_pow, hOne, mul_one] at h
  exact (not_lt_of_ge (hNext.trans (h.trans (hC m)))) hm

/-- Affine change of horizontal origin and of physical length scale. -/
noncomputable def scaledField (a : Coeff) (x width : ℝ) (z : ℂ) : ℂ :=
  field a ((z - (x : ℂ)) / (width : ℂ))

theorem scaled_holomorphic (a : Coeff) (x width : ℝ) (hw : 0 < width) :
    DifferentiableOn ℂ (scaledField a x width) {z : ℂ | z.re < x + 2 * width} := by
  change DifferentiableOn ℂ ((field a) ∘ fun z : ℂ => (z - (x : ℂ)) / (width : ℂ)) _
  apply (field_holomorphic a).comp (by fun_prop)
  intro z hz
  change ((z - (x : ℂ)) / (width : ℂ)).re < 2
  rw [div_ofReal_re, sub_re, ofReal_re, div_lt_iff₀ hw]
  change z.re < x + 2 * width at hz
  linarith

theorem marchOp_apply (n : ℕ) (a : Coeff) (x y ratio : ℝ) (hy : 0 < y) (hr : 0 < ratio) :
    marchOp ratio n a = march (fun t : ℝ => scaledField a x (ratio * y) (t : ℂ)) x y ratio n := by
  unfold marchOp march
  rw [evolve_apply]
  have hRow (j : ℤ) : scaledField a x (ratio * y)
      ((x + (j : ℝ) * (ratio * (y / (n+1 : ℕ))) : ℝ) : ℂ) = kernel ((mesh n j : ℝ) : ℂ) a := by
    unfold scaledField field mesh
    congr 2
    push_cast
    have hN : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    have hr' : (ratio : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    field_simp [hN, hy', hr']
    ring
  simp only [hRow]

/-- At any positive height and any real center, sufficiently narrow fixed-ratio
meshes can have unbounded output on exact data holomorphic on a whole half-plane. -/
theorem unbounded_at_every_height (x y ratio : ℝ) (hy : 0 < y) (hr : 0 < ratio)
    (hsmall : ratio < 3/32) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | z.re < x + 2 * (ratio * y)} ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, ‖march (fun t : ℝ => F (t : ℂ)) x y ratio n‖ ≤ C := by
  obtain ⟨a, ha⟩ := exists_unbounded_datum hr hsmall
  refine ⟨scaledField a x (ratio*y), scaled_holomorphic a x _ (mul_pos hr hy), ?_⟩
  rintro ⟨C, hC⟩
  exact ha ⟨C, fun n => by rw [marchOp_apply n a x y ratio hy hr]; exact hC n⟩

end CauchyRiemannCounterexample

open CauchyRiemannCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483989.main) := by
  intro hAll
  obtain ⟨F, hF, hu⟩ := unbounded_at_every_height 0 16 (1/16) (by norm_num) (by norm_num) (by norm_num)
  have hHalf : DifferentiableOn ℂ F {z : ℂ | z.re < 2} := by
    norm_num at hF
    exact hF
  have hTrace : AnalyticOnNhd ℝ (fun t : ℝ => F (t : ℂ)) (Set.Ioo (-2) 2) := by
    intro x hx
    have h := hHalf.analyticOnNhd (isOpen_lt Complex.continuous_re continuous_const) (x : ℂ) hx.2
    exact (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x)
  have hWindow : Set.Icc ((0 : ℝ) - (1/16) * |16|) (0 + (1/16) * |16|) ⊆ Set.Ioo (-2) 2 := by
    intro t ht
    obtain ⟨hl, hr⟩ := ht
    change -2 < t ∧ t < 2
    norm_num at hl hr
    constructor <;> linarith
  have hConv := hAll (Set.Ioo (-2) 2) isOpen_Ioo Set.ordConnected_Ioo 17 (by norm_num)
    (fun t : ℝ => F (t : ℂ)) hTrace F (hHalf.mono (fun _ hz => hz.1.2)) (fun _ _ => rfl)
    0 16 (by constructor <;> norm_num) (by norm_num) (1/16) (by norm_num) hWindow
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hConv)
  exact hu ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

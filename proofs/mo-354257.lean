import OMAStatements.S_mo_354257

-- Disproof of MathOverflow 354257 (strong L^p convergence of zero-set indicators in H^1_0(Ω))
-- Counterexample on Ω = (-1, 1) ⊆ ℝ^1:
-- u_n(x) = (n + 1)^(-2) * expNegInvGlue(1 - 4x^2) * expNegInvGlue(sin((n + 1)πx)) ∈ C^∞_c(Ω).

namespace OMA.P354257

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1}

lemma mem_Ω₁_iff {x : Fin 1 → ℝ} : x ∈ Ω₁ ↔ -1 < x 0 ∧ x 0 < 1 := Iff.rfl

lemma Ω₁_isSmoothBoundedDomain : OMA.S_mo_354257.IsSmoothBoundedDomain Ω₁ := by
  refine ⟨?_, ?_, ?_, fun x => (x 0) ^ 2 - 1, ?_, ?_, ?_⟩
  · exact (continuous_apply 0).isOpen_preimage _ isOpen_Ioo
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hx.1.le, hx.2.le⟩
  · refine Convex.isConnected ?_ ⟨0, by simp [Ω₁]⟩
    have hconv : Convex ℝ (Set.Ioo (-1 : ℝ) 1) := convex_Ioo (-1) 1
    exact hconv.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
  · fun_prop
  · ext x
    change (x 0 ∈ Set.Ioo (-1 : ℝ) 1) ↔ ((x 0) ^ 2 - 1 < 0)
    rw [Set.mem_Ioo]
    constructor
    · intro h; nlinarith
    · intro h; constructor <;> nlinarith
  · intro x hx hzero
    have hx2 : (x 0) ^ 2 = 1 := by linarith
    have hxne : x 0 ≠ 0 := by intro h0; rw [h0] at hx2; norm_num at hx2
    have hd : HasFDerivAt (fun y : Fin 1 → ℝ => (y 0) ^ 2 - 1)
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) x := by
      have hp : HasFDerivAt (fun y : Fin 1 → ℝ => y 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
      simpa [two_mul] using (hp.pow 2).sub_const 1
    have hf : fderiv ℝ (fun y : Fin 1 → ℝ => (y 0) ^ 2 - 1) x =
        (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 :=
      hd.fderiv
    rw [hf] at hzero
    have h1 := congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L (fun _ => 1)) hzero
    simp at h1
    exact hxne h1

lemma expNegInvGlue_nonneg (t : ℝ) : 0 ≤ expNegInvGlue t := by
  unfold expNegInvGlue
  split_ifs
  · exact le_rfl
  · positivity

lemma expNegInvGlue_le_one (t : ℝ) : expNegInvGlue t ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · rw [Real.exp_le_one_iff, neg_nonpos, inv_nonneg]
    linarith

lemma abs_deriv_expNegInvGlue_le (t : ℝ) : |deriv expNegInvGlue t| ≤ 2 := by
  have hcont : Continuous (deriv expNegInvGlue) :=
    (expNegInvGlue.contDiff (n := 1)).continuous_deriv (by simp)
  have hneg : ∀ s < (0 : ℝ), deriv expNegInvGlue s = 0 := by
    intro s hs
    have hev : expNegInvGlue =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun y hy =>
        expNegInvGlue.zero_of_nonpos (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [hneg t ht, abs_zero]
    norm_num
  · have hlim : Tendsto (deriv expNegInvGlue) (𝓝[<] 0) (𝓝 0) :=
      Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => (hneg s hs).symm)
        tendsto_const_nhds
    have hlim' : Tendsto (deriv expNegInvGlue) (𝓝[<] 0) (𝓝 (deriv expNegInvGlue 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : deriv expNegInvGlue 0 = 0 := tendsto_nhds_unique hlim' hlim
    rw [h0, abs_zero]
    norm_num
  · have hev : expNegInvGlue =ᶠ[𝓝 t] fun s => Real.exp (-s⁻¹) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y hy => by
        change 0 < y at hy
        unfold expNegInvGlue
        rw [if_neg (not_le.2 hy)]
    have hd : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (t ^ (-2 : ℤ) * Real.exp (-t⁻¹)) t := by
      have hinv : HasDerivAt (fun s : ℝ => -s⁻¹) (-( -(t ^ 2)⁻¹ )) t :=
        (hasDerivAt_inv ht.ne').neg
      have := hinv.exp
      convert this using 1
      rw [neg_neg, zpow_neg, zpow_two, mul_comm]
      ring
    rw [hev.deriv_eq, hd.deriv]
    have hpos : 0 < t ^ (-2 : ℤ) * Real.exp (-t⁻¹) := by positivity
    rw [abs_of_pos hpos]
    set y : ℝ := t⁻¹
    have hy : 0 < y := inv_pos.2 ht
    have hsum := Real.sum_le_exp_of_nonneg hy.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hy2 : y ^ 2 ≤ 2 * Real.exp y := by linarith
    have hexp : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    calc
      t ^ (-2 : ℤ) * Real.exp (-t⁻¹) = y ^ 2 * Real.exp (-y) := by
        simp [y, zpow_neg, inv_pow]
      _ = y ^ 2 / Real.exp y := by rw [hexp, div_eq_mul_inv]
      _ ≤ 2 := (div_le_iff₀ (Real.exp_pos y)).2 hy2

noncomputable def η (t : ℝ) : ℝ := expNegInvGlue (1 - 4 * t ^ 2)

lemma η_contDiff : ContDiff ℝ (⊤ : ℕ∞) η :=
  expNegInvGlue.contDiff.comp (by fun_prop)

lemma η_nonneg (t : ℝ) : 0 ≤ η t := expNegInvGlue_nonneg _

lemma η_le_one (t : ℝ) : η t ≤ 1 := expNegInvGlue_le_one _

lemma η_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 2 ≤ |t|) : η t = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have hsq : 1 / 4 ≤ t ^ 2 := by
    nlinarith [sq_abs t]
  linarith

lemma abs_deriv_η_le (t : ℝ) : |deriv η t| ≤ 16 := by
  by_cases ht : |t| ≤ 1
  · have hd : HasDerivAt η (deriv expNegInvGlue (1 - 4 * t ^ 2) * (-8 * t)) t := by
      have h1 : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 - 4 * t ^ 2)) (1 - 4 * t ^ 2) :=
        ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => 1 - 4 * s ^ 2) (-8 * t) t := by
        have hp := ((hasDerivAt_pow 2 t).const_mul 4).const_sub 1
        have heq : (-(4 * (((2 : ℕ) : ℝ) * t ^ (2 - 1))) : ℝ) = -8 * t := by norm_num; ring
        rwa [heq] at hp
      exact h1.comp t h2
    rw [hd.deriv, abs_mul]
    have h1 := abs_deriv_expNegInvGlue_le (1 - 4 * t ^ 2)
    have h2 : |-8 * t| ≤ 8 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
      linarith
    nlinarith [abs_nonneg (deriv expNegInvGlue (1 - 4 * t ^ 2)), abs_nonneg (-8 * t)]
  · push Not at ht
    have hev : η =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      refine Filter.eventually_of_mem (isOpen_lt continuous_const continuous_abs |>.mem_nhds ht) ?_
      intro s hs
      change 1 < |s| at hs
      exact η_eq_zero_of_abs_ge (by linarith)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    norm_num

noncomputable def fSeq (n : ℕ) (t : ℝ) : ℝ :=
  ((n + 1 : ℝ) ^ (-2 : ℤ)) * η t * expNegInvGlue (Real.sin ((n + 1 : ℝ) * Real.pi * t))

noncomputable def uSeq (n : ℕ) (x : Fin 1 → ℝ) : ℝ := fSeq n (x 0)

lemma fSeq_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fSeq n) := by
  unfold fSeq
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (n + 1 : ℝ) * Real.pi * t) := by fun_prop
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sin ((n + 1 : ℝ) * Real.pi * t)) :=
    Real.contDiff_sin.comp h1
  have h3 : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => expNegInvGlue (Real.sin ((n + 1 : ℝ) * Real.pi * t))) :=
    expNegInvGlue.contDiff.comp h2
  exact (contDiff_const.mul η_contDiff).mul h3

lemma uSeq_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (uSeq n) :=
  (fSeq_contDiff n).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff

lemma uSeq_support_subset (n : ℕ) :
    Function.support (uSeq n) ⊆ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
  intro x hx
  simp only [Function.mem_support, uSeq, fSeq, ne_eq] at hx
  by_contra hnot
  change ¬ (-1 / 2 ≤ x 0 ∧ x 0 ≤ 1 / 2) at hnot
  rw [not_and_or, not_le, not_le] at hnot
  have habs : 1 / 2 ≤ |x 0| := by
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  apply hx
  rw [η_eq_zero_of_abs_ge habs, mul_zero, zero_mul]

lemma uSeq_compactSupport_and_tsupport (n : ℕ) :
    HasCompactSupport (uSeq n) ∧ tsupport (uSeq n) ⊆ Ω₁ := by
  let K : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
  have hKeq : K = Set.pi Set.univ (fun _ => Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x
    simp only [K, Set.mem_univ_pi, Fin.forall_fin_one]
    rfl
  have hKcomp : IsCompact K := by
    rw [hKeq]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hKsub : K ⊆ Ω₁ := by
    intro x hx
    change -1 / 2 ≤ x 0 ∧ x 0 ≤ 1 / 2 at hx
    change -1 < x 0 ∧ x 0 < 1
    constructor <;> linarith
  have hsup := uSeq_support_subset n
  refine ⟨HasCompactSupport.of_support_subset_isCompact hKcomp hsup, ?_⟩
  exact (closure_minimal hsup hKcomp.isClosed).trans hKsub

lemma norm_uSeq_le (n : ℕ) (x : Fin 1 → ℝ) : ‖uSeq n x‖ ≤ ((n + 1 : ℝ) ^ 2)⁻¹ := by
  simp only [uSeq, fSeq, Real.norm_eq_abs]
  have hη : |η (x 0)| ≤ 1 := by
    rw [abs_of_nonneg (η_nonneg _)]
    exact η_le_one _
  have hψ : |expNegInvGlue (Real.sin ((n + 1 : ℝ) * Real.pi * x 0))| ≤ 1 := by
    rw [abs_of_nonneg (expNegInvGlue_nonneg _)]
    exact expNegInvGlue_le_one _
  have hinv_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (-2 : ℤ) := by positivity
  rw [abs_mul, abs_mul, abs_of_pos hinv_pos, zpow_neg]
  calc
    ((n + 1 : ℝ) ^ 2)⁻¹ * |η (x 0)| * |expNegInvGlue (Real.sin ((n + 1 : ℝ) * Real.pi * x 0))|
      ≤ ((n + 1 : ℝ) ^ 2)⁻¹ * 1 * 1 := by gcongr
    _ = ((n + 1 : ℝ) ^ 2)⁻¹ := by ring

lemma norm_fderiv_uSeq_le (n : ℕ) (x : Fin 1 → ℝ) :
    ‖fderiv ℝ (uSeq n) x‖ ≤ (16 + 2 * Real.pi) / (n + 1 : ℝ) := by
  let e : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have he : ‖e‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa [e] using norm_le_pi_norm v 0
  have hfd : fderiv ℝ (uSeq n) x = (deriv (fSeq n) (x 0)) • e := by
    have hf : DifferentiableAt ℝ (fSeq n) (x 0) :=
      (fSeq_contDiff n).differentiable (by simp) _
    have hcomp : HasFDerivAt (fSeq n ∘ e) ((deriv (fSeq n) (x 0)) • e) x :=
      hf.hasDerivAt.comp_hasFDerivAt x e.hasFDerivAt
    exact hcomp.fderiv
  rw [hfd, norm_smul, Real.norm_eq_abs]
  have hderiv : |deriv (fSeq n) (x 0)| ≤ (16 + 2 * Real.pi) / (n + 1 : ℝ) := by
    set t := x 0
    set c : ℝ := (n + 1 : ℝ) ^ (-2 : ℤ)
    have hc_nonneg : 0 ≤ c := by positivity
    let ψ : ℝ → ℝ := fun s => expNegInvGlue (Real.sin ((n + 1 : ℝ) * Real.pi * s))
    have hηd : DifferentiableAt ℝ η t :=
      η_contDiff.differentiable (by simp) t
    have hψd : DifferentiableAt ℝ ψ t := by
      have hsin : DifferentiableAt ℝ (fun s : ℝ => Real.sin ((n + 1 : ℝ) * Real.pi * s)) t :=
        (Real.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)) t
      exact ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).comp t hsin
    have hmul : HasDerivAt (fun s => c * η s * ψ s)
        (c * deriv η t * ψ t + c * η t * deriv ψ t) t := by
      have hA : HasDerivAt (fun s => c * η s) (c * deriv η t) t := hηd.hasDerivAt.const_mul c
      exact hA.mul hψd.hasDerivAt
    have hfeq : fSeq n = fun s => c * η s * ψ s := rfl
    rw [hfeq, hmul.deriv]
    have hψ_bound : |ψ t| ≤ 1 := by
      rw [abs_of_nonneg (expNegInvGlue_nonneg _)]
      exact expNegInvGlue_le_one _
    have hη_bound : |η t| ≤ 1 := by
      rw [abs_of_nonneg (η_nonneg _)]
      exact η_le_one _
    have hψ'_bound : |deriv ψ t| ≤ 2 * (n + 1 : ℝ) * Real.pi := by
      have hlin : HasDerivAt (fun s : ℝ => (n + 1 : ℝ) * Real.pi * s) ((n + 1 : ℝ) * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul ((n + 1 : ℝ) * Real.pi)
      have hsin : HasDerivAt (fun s : ℝ => Real.sin ((n + 1 : ℝ) * Real.pi * s))
          (Real.cos ((n + 1 : ℝ) * Real.pi * t) * ((n + 1 : ℝ) * Real.pi)) t :=
        (Real.hasDerivAt_sin _).comp t hlin
      have hglue : HasDerivAt expNegInvGlue
          (deriv expNegInvGlue (Real.sin ((n + 1 : ℝ) * Real.pi * t)))
          (Real.sin ((n + 1 : ℝ) * Real.pi * t)) :=
        ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      have hcomp := hglue.comp t hsin
      have hψ' : deriv ψ t =
          deriv expNegInvGlue (Real.sin ((n + 1 : ℝ) * Real.pi * t)) *
            (Real.cos ((n + 1 : ℝ) * Real.pi * t) * ((n + 1 : ℝ) * Real.pi)) := hcomp.deriv
      rw [hψ', abs_mul, abs_mul]
      have h1 := abs_deriv_expNegInvGlue_le (Real.sin ((n + 1 : ℝ) * Real.pi * t))
      have h2 := Real.abs_cos_le_one ((n + 1 : ℝ) * Real.pi * t)
      have h3 : |(n + 1 : ℝ) * Real.pi| = (n + 1 : ℝ) * Real.pi :=
        abs_of_pos (by positivity)
      rw [h3]
      calc
        |deriv expNegInvGlue (Real.sin ((n + 1 : ℝ) * Real.pi * t))| *
            (|Real.cos ((n + 1 : ℝ) * Real.pi * t)| * ((n + 1 : ℝ) * Real.pi))
          ≤ 2 * (1 * ((n + 1 : ℝ) * Real.pi)) := by gcongr
        _ = 2 * (n + 1 : ℝ) * Real.pi := by ring
    have hη' := abs_deriv_η_le t
    have hc_eq : c = ((n + 1 : ℝ) ^ 2)⁻¹ := by simp [c, zpow_neg]
    calc
      |c * deriv η t * ψ t + c * η t * deriv ψ t|
        ≤ |c * deriv η t * ψ t| + |c * η t * deriv ψ t| := abs_add_le _ _
      _ = c * |deriv η t| * |ψ t| + c * |η t| * |deriv ψ t| := by
          simp only [abs_mul, abs_of_nonneg hc_nonneg]
      _ ≤ c * 16 * 1 + c * 1 * (2 * (n + 1 : ℝ) * Real.pi) := by gcongr
      _ = (16 + 2 * (n + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) ^ 2 := by rw [hc_eq]; ring
      _ ≤ (16 * (n + 1 : ℝ) + 2 * (n + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) ^ 2 := by
          gcongr
          have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
          linarith
      _ = (16 + 2 * Real.pi) / (n + 1 : ℝ) := by
          have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp
  calc
    |deriv (fSeq n) (x 0)| * ‖e‖ ≤ |deriv (fSeq n) (x 0)| * 1 := by gcongr
    _ = |deriv (fSeq n) (x 0)| := mul_one _
    _ ≤ (16 + 2 * Real.pi) / (n + 1 : ℝ) := hderiv

lemma volume_Ω₁_lt_top : volume Ω₁ < ⊤ := by
  have hsub : Ω₁ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (-1 : ℝ) 1) := by
    intro x hx; simp [Ω₁] at hx ⊢; exact hx
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Real.volume_pi_Ioo]
  simp

lemma tendstoH1Zero_uSeq :
    OMA.S_mo_354257.TendstoH1Zero Ω₁ uSeq (fun n x => fderiv ℝ (uSeq n) x) 0 0 := by
  have hμ : (volume.restrict Ω₁) Set.univ < ⊤ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact volume_Ω₁_lt_top
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, fun _ => uSeq n, fun _ => ⟨uSeq_contDiff n, uSeq_compactSupport_and_tsupport n⟩, ?_, ?_⟩
    · exact ((uSeq_contDiff n).continuous.aestronglyMeasurable).restrict
    · exact (((uSeq_contDiff n).continuous_fderiv (by simp)).aestronglyMeasurable).restrict
    · dsimp only
      have h0 : eLpNorm (fun x : Fin 1 → ℝ => uSeq n x - uSeq n x) 2 (volume.restrict Ω₁) = 0 :=
        le_antisymm (le_trans (eLpNorm_le_of_ae_bound (C := 0)
          (Filter.Eventually.of_forall fun _ => by simp)) (by simp)) bot_le
      simp only [h0, tendsto_const_nhds]
    · dsimp only
      have h0 : eLpNorm (fun x : Fin 1 → ℝ => fderiv ℝ (uSeq n) x - fderiv ℝ (uSeq n) x) 2
          (volume.restrict Ω₁) = 0 :=
        le_antisymm (le_trans (eLpNorm_le_of_ae_bound (C := 0)
          (Filter.Eventually.of_forall fun _ => by simp)) (by simp)) bot_le
      simp only [h0, tendsto_const_nhds]
  · refine ⟨aestronglyMeasurable_zero, aestronglyMeasurable_zero, fun _ => 0,
        fun _ => ⟨contDiff_zero_fun, HasCompactSupport.zero, by simp [tsupport]⟩, ?_, ?_⟩
    · dsimp only
      have h0 : eLpNorm (fun x : Fin 1 → ℝ => (0 : (Fin 1 → ℝ) → ℝ) x - (0 : (Fin 1 → ℝ) → ℝ) x) 2
          (volume.restrict Ω₁) = 0 :=
        le_antisymm (le_trans (eLpNorm_le_of_ae_bound (C := 0)
          (Filter.Eventually.of_forall fun _ => by simp)) (by simp)) bot_le
      simp only [h0, tendsto_const_nhds]
    · dsimp only
      have h0 : eLpNorm (fun x : Fin 1 → ℝ =>
          fderiv ℝ (0 : (Fin 1 → ℝ) → ℝ) x - (0 : (Fin 1 → ℝ) → ((Fin 1 → ℝ) →L[ℝ] ℝ)) x) 2
          (volume.restrict Ω₁) = 0 :=
        le_antisymm (le_trans (eLpNorm_le_of_ae_bound (C := 0)
          (Filter.Eventually.of_forall fun _ => by simp)) (by simp)) bot_le
      simp only [h0, tendsto_const_nhds]
  · have hbound : ∀ n, eLpNorm (fun x => uSeq n x - (0 : (Fin 1 → ℝ) → ℝ) x) 2 (volume.restrict Ω₁) ≤
        ((volume.restrict Ω₁) Set.univ) ^ ((2 : ENNReal).toReal⁻¹) * ENNReal.ofReal (((n + 1 : ℝ) ^ 2)⁻¹) := by
      intro n
      refine eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall fun x => ?_)
      simpa using norm_uSeq_le n x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbound
    have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
        simpa [Function.comp_def] using
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1 |>.inv_tendsto_atTop
    have hlim' : Tendsto (fun n : ℕ => ENNReal.ofReal (((n + 1 : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    have hpow_ne : ((volume.restrict Ω₁) Set.univ) ^ ((2 : ENNReal).toReal⁻¹) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ.ne
    simpa using ENNReal.Tendsto.const_mul hlim' (Or.inr hpow_ne)
  · have hbound : ∀ n, eLpNorm (fun x => fderiv ℝ (uSeq n) x - (0 : (Fin 1 → ℝ) → ((Fin 1 → ℝ) →L[ℝ] ℝ)) x) 2
        (volume.restrict Ω₁) ≤
        ((volume.restrict Ω₁) Set.univ) ^ ((2 : ENNReal).toReal⁻¹) *
          ENNReal.ofReal ((16 + 2 * Real.pi) / (n + 1 : ℝ)) := by
      intro n
      refine eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall fun x => ?_)
      simpa using norm_fderiv_uSeq_le n x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbound
    have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
      simpa [Function.comp_def] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun n : ℕ => (16 + 2 * Real.pi) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    have hlim' : Tendsto (fun n : ℕ => ENNReal.ofReal ((16 + 2 * Real.pi) / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    have hpow_ne : ((volume.restrict Ω₁) Set.univ) ^ ((2 : ENNReal).toReal⁻¹) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ.ne
    simpa using ENNReal.Tendsto.const_mul hlim' (Or.inr hpow_ne)

noncomputable def χ (m : ℕ) (t : ℝ) : ℝ :=
  if Real.sin ((m + 1 : ℝ) * Real.pi * t) ≤ 0 then 1 else 0

lemma measurable_χ (m : ℕ) : Measurable (χ m) := by
  unfold χ
  exact Measurable.ite (measurableSet_le (Real.continuous_sin.measurable.comp (by fun_prop)) measurable_const)
    measurable_const measurable_const

lemma χ_mem_zero_one (m : ℕ) (t : ℝ) : χ m t = 0 ∨ χ m t = 1 := by
  unfold χ
  split_ifs <;> simp

lemma χ_nonneg (m : ℕ) (t : ℝ) : 0 ≤ χ m t := by
  rcases χ_mem_zero_one m t with h | h
  · rw [h]
  · rw [h]; norm_num

lemma χ_le_one (m : ℕ) (t : ℝ) : χ m t ≤ 1 := by
  rcases χ_mem_zero_one m t with h | h
  · rw [h]; norm_num
  · rw [h]

lemma zeroIndicator_uSeq_eq_χ (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    OMA.S_mo_354257.zeroIndicator (uSeq m) (fun _ => t) = χ m t := by
  unfold OMA.S_mo_354257.zeroIndicator χ uSeq fSeq
  have h1 : (0 : ℝ) < (m + 1 : ℝ) ^ (-2 : ℤ) := by positivity
  have h2 : 0 < η t := by
    apply expNegInvGlue.pos_of_pos
    have : t ^ 2 < 1 / 4 := by nlinarith [ht.1, ht.2]
    linarith
  have hiff : ((m + 1 : ℝ) ^ (-2 : ℤ) * η t * expNegInvGlue (Real.sin ((m + 1 : ℝ) * Real.pi * t)) = 0) ↔
      Real.sin ((m + 1 : ℝ) * Real.pi * t) ≤ 0 := by
    rw [mul_eq_zero, mul_eq_zero]
    simp only [h1.ne', h2.ne', false_or]
    constructor
    · intro h
      by_contra hpos
      push Not at hpos
      exact (expNegInvGlue.pos_of_pos hpos).ne' h
    · exact expNegInvGlue.zero_of_nonpos
  simp only [hiff]

lemma intervalIntegral_χ_tendsto (a b : ℝ) (_hab : a ≤ b) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    Tendsto (fun k => ∫ t in a..b, χ (φ k) t) atTop (𝓝 ((b - a) / 2)) := by
  have hbound : ∀ m : ℕ, |(∫ t in a..b, χ m t) - (b - a) / 2| ≤ 1 / (m + 1 : ℝ) := by
    intro m
    let c : ℝ := 1 / (m + 1 : ℝ)
    have hc : 0 < c := by positivity
    have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hzero : volume {t : ℝ | Real.sin ((m + 1 : ℝ) * Real.pi * t) = 0} = 0 := by
      have hsub : {t : ℝ | Real.sin ((m + 1 : ℝ) * Real.pi * t) = 0} ⊆
          Set.range (fun z : ℤ => (z : ℝ) / (m + 1 : ℝ)) := by
        intro t ht
        change Real.sin ((m + 1 : ℝ) * Real.pi * t) = 0 at ht
        rw [Real.sin_eq_zero_iff] at ht
        rcases ht with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hm0, hpi] at hz ⊢
        linarith
      exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
    have hae : ∀ᵐ t ∂volume, χ m t + χ m (t + c) = 1 := by
      rw [ae_iff]
      refine measure_mono_null (fun t ht => ?_) hzero
      change ¬ (χ m t + χ m (t + c) = 1) at ht
      by_contra hne
      change Real.sin ((m + 1 : ℝ) * Real.pi * t) ≠ 0 at hne
      apply ht
      have hsin : Real.sin ((m + 1 : ℝ) * Real.pi * (t + c)) = -Real.sin ((m + 1 : ℝ) * Real.pi * t) := by
        have harg : (m + 1 : ℝ) * Real.pi * (t + c) = (m + 1 : ℝ) * Real.pi * t + Real.pi := by
          simp only [c]; field_simp [hm0]
        rw [harg, Real.sin_add_pi]
      unfold χ
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgt' : 0 < Real.sin ((m + 1 : ℝ) * Real.pi * (t + c)) := by linarith
        simp [hlt.le, not_le.2 hgt']
      · have hlt' : Real.sin ((m + 1 : ℝ) * Real.pi * (t + c)) < 0 := by linarith
        simp [not_le.2 hgt, hlt'.le]
    have hint1 : IntervalIntegrable (χ m) volume a b := by
      refine IntervalIntegrable.mono_fun' (f := χ m) (g := fun _ => (1 : ℝ))
        intervalIntegrable_const (measurable_χ m).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (χ_nonneg m t)]
      exact χ_le_one m t
    have hint2 : IntervalIntegrable (fun t => χ m (t + c)) volume a b := by
      refine IntervalIntegrable.mono_fun' (f := fun t => χ m (t + c)) (g := fun _ => (1 : ℝ))
        intervalIntegrable_const ((measurable_χ m).comp (measurable_id.add_const c)).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (χ_nonneg m (t + c))]
      exact χ_le_one m (t + c)
    have hsum : (∫ t in a..b, χ m t) + (∫ t in a..b, χ m (t + c)) = b - a := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      have hae' : ∀ᵐ t ∂volume, χ m t + χ m (t + c) = (fun _ => (1 : ℝ)) t := hae
      rw [intervalIntegral.integral_congr_ae (hae'.mono fun t ht _ => ht)]
      simp
    have hshift : (∫ t in a..b, χ m (t + c)) = ∫ t in (a + c)..(b + c), χ m t :=
      intervalIntegral.integral_comp_add_right (χ m) c
    have hint_all : ∀ x y : ℝ, IntervalIntegrable (χ m) volume x y := fun x y => by
      refine IntervalIntegrable.mono_fun' (f := χ m) (g := fun _ => (1 : ℝ))
        intervalIntegrable_const (measurable_χ m).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (χ_nonneg m t)]
      exact χ_le_one m t
    have hdiff : (∫ t in (a + c)..(b + c), χ m t) - (∫ t in a..b, χ m t) =
        (∫ t in b..(b + c), χ m t) - (∫ t in a..(a + c), χ m t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_all a (a + c)) (hint_all (a + c) (b + c))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_all a b) (hint_all b (b + c))
      linarith
    have htail : ∀ z : ℝ, |∫ t in z..(z + c), χ m t| ≤ c := fun z => by
      calc
        |∫ t in z..(z + c), χ m t| = ‖∫ t in z..(z + c), χ m t‖ := (Real.norm_eq_abs _).symm
        _ ≤ 1 * |z + c - z| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (χ_nonneg m t)]
            exact χ_le_one m t
        _ = c := by rw [one_mul, add_sub_cancel_left, abs_of_pos hc]
    have h2 : |(∫ t in (a + c)..(b + c), χ m t) - (∫ t in a..b, χ m t)| ≤ 2 * c := by
      rw [hdiff]
      calc
        |(∫ t in b..(b + c), χ m t) - (∫ t in a..(a + c), χ m t)|
          ≤ |∫ t in b..(b + c), χ m t| + |∫ t in a..(a + c), χ m t| := abs_sub _ _
        _ ≤ c + c := add_le_add (htail b) (htail a)
        _ = 2 * c := by ring
    rw [← hshift] at h2
    have heq : 2 * ((∫ t in a..b, χ m t) - (b - a) / 2) =
        (∫ t in a..b, χ m t) - (∫ t in a..b, χ m (t + c)) := by linarith
    have habs2 : 2 * |(∫ t in a..b, χ m t) - (b - a) / 2| ≤ 2 * c := by
      calc
        2 * |(∫ t in a..b, χ m t) - (b - a) / 2|
          = |2| * |(∫ t in a..b, χ m t) - (b - a) / 2| := by norm_num
        _ = |2 * ((∫ t in a..b, χ m t) - (b - a) / 2)| := (abs_mul _ _).symm
        _ = |(∫ t in a..b, χ m t) - (∫ t in a..b, χ m (t + c))| := by rw [heq]
        _ = |(∫ t in a..b, χ m (t + c)) - (∫ t in a..b, χ m t)| := abs_sub_comm _ _
        _ ≤ 2 * c := h2
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs] using hbound (φ k)) ?_
  have hφ_top : Tendsto (fun k : ℕ => (φ k + 1 : ℝ)) atTop atTop := by
    have hnat : Tendsto (fun k : ℕ => φ k + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp hnat
  exact hφ_top.inv_tendsto_atTop

end OMA.P354257

open OMA.P354257 MeasureTheory Filter
open scoped Topology ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354257.main) := by
  intro hmain
  have hres := hmain 1 (le_refl 1) Ω₁ Ω₁_isSmoothBoundedDomain uSeq (fun n x => fderiv ℝ (uSeq n) x) 0 0
    tendstoH1Zero_uSeq
  rcases hres with ⟨p, hp, g, φ, hφ, hg_meas, hconv⟩
  let I : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  let I₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ I}
  have hI₁_sub : I₁ ⊆ Ω₁ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsymm : ∀ t : ℝ, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t = fun _ => t := fun t => by
    funext i; fin_cases i; rfl
  let g₁ : ℝ → ℝ := fun t => g ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)
  have he : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have he_I : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm) ⁻¹' I₁ = I := by
    ext t
    simp [I₁]
  have hI₁_meas : MeasurableSet I₁ := measurableSet_Ioo.preimage (measurable_pi_apply 0)
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      (volume.restrict I) (volume.restrict I₁) := by
    rw [← he_I]
    exact he.restrict_preimage (hs := hI₁_meas)
  have hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict I) := by
    have hm1 : AEStronglyMeasurable g (volume.restrict I₁) :=
      hg_meas.mono_measure (Measure.restrict_mono hI₁_sub le_rfl)
    exact hm1.comp_measurePreserving hmp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hμI : (volume.restrict I) Set.univ < ⊤ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hconv_L1 : Tendsto (fun k => eLpNorm (fun t => χ (φ k) t - g₁ t) 1 (volume.restrict I))
      atTop (𝓝 0) := by
    have hle : ∀ k, eLpNorm (fun t => χ (φ k) t - g₁ t) 1 (volume.restrict I) ≤
        eLpNorm (fun x => OMA.S_mo_354257.zeroIndicator (uSeq (φ k)) x - g x)
          (ENNReal.ofReal p) (volume.restrict Ω₁) * (volume.restrict I Set.univ) ^ (1 - 1 / p) := by
      intro k
      have hmeas_k : AEStronglyMeasurable (fun t => χ (φ k) t - g₁ t) (volume.restrict I) :=
        (measurable_χ (φ k)).aestronglyMeasurable.sub hg₁_meas
      have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hmeas_k
      have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal = 1 - 1 / p := by
        rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (by linarith)]
      rw [hexp] at hholder
      have heq_I : eLpNorm (fun t => χ (φ k) t - g₁ t) (ENNReal.ofReal p) (volume.restrict I) =
          eLpNorm (fun x => OMA.S_mo_354257.zeroIndicator (uSeq (φ k)) x - g x)
            (ENNReal.ofReal p) (volume.restrict I₁) := by
        have hcongr : (fun t => χ (φ k) t - g₁ t) =ᵐ[volume.restrict I]
            fun t => OMA.S_mo_354257.zeroIndicator (uSeq (φ k)) ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t) -
              g ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          simp only [g₁]
          rw [hsymm t, zeroIndicator_uSeq_eq_χ (φ k) ht]
        rw [eLpNorm_congr_ae hcongr]
        have hmeas_rhs : AEStronglyMeasurable
            (fun x => OMA.S_mo_354257.zeroIndicator (uSeq (φ k)) x - g x) (volume.restrict I₁) := by
          have hu_meas : AEStronglyMeasurable (OMA.S_mo_354257.zeroIndicator (uSeq (φ k)))
              (volume.restrict I₁) := by
            have hm : Measurable (OMA.S_mo_354257.zeroIndicator (uSeq (φ k))) := by
              unfold OMA.S_mo_354257.zeroIndicator
              exact Measurable.ite (measurableSet_eq_fun (uSeq_contDiff (φ k)).continuous.measurable measurable_const)
                measurable_const measurable_const
            exact hm.aestronglyMeasurable
          exact hu_meas.sub (hg_meas.mono_measure (Measure.restrict_mono hI₁_sub le_rfl))
        exact eLpNorm_comp_measurePreserving
          (g := fun x => OMA.S_mo_354257.zeroIndicator (uSeq (φ k)) x - g x) hmeas_rhs hmp
      have hmono : eLpNorm (fun x => OMA.S_mo_354257.zeroIndicator (uSeq (φ k)) x - g x)
          (ENNReal.ofReal p) (volume.restrict I₁) ≤
          eLpNorm (fun x => OMA.S_mo_354257.zeroIndicator (uSeq (φ k)) x - g x)
            (ENNReal.ofReal p) (volume.restrict Ω₁) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hI₁_sub le_rfl)
      calc
        eLpNorm (fun t => χ (φ k) t - g₁ t) 1 (volume.restrict I)
          ≤ eLpNorm (fun t => χ (φ k) t - g₁ t) (ENNReal.ofReal p) (volume.restrict I) *
              (volume.restrict I Set.univ) ^ (1 - 1 / p) := hholder
        _ = eLpNorm (fun x => OMA.S_mo_354257.zeroIndicator (uSeq (φ k)) x - g x)
              (ENNReal.ofReal p) (volume.restrict I₁) *
              (volume.restrict I Set.univ) ^ (1 - 1 / p) := by rw [heq_I]
        _ ≤ eLpNorm (fun x => OMA.S_mo_354257.zeroIndicator (uSeq (φ k)) x - g x)
              (ENNReal.ofReal p) (volume.restrict Ω₁) *
              (volume.restrict I Set.univ) ^ (1 - 1 / p) := by gcongr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hle
    have hpow_ne_top : (volume.restrict I Set.univ) ^ (1 - 1 / p) ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ hμI.ne
      have : 1 / p ≤ 1 := div_le_self zero_le_one hp
      linarith
    simpa using ENNReal.Tendsto.mul_const hconv (Or.inr hpow_ne_top)
  have hg₁_int : IntegrableOn g₁ I volume := by
    have hk0 := hconv_L1.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    obtain ⟨k, hk⟩ := hk0.exists
    have hdiff : IntegrableOn (fun t => χ (φ k) t - g₁ t) I volume :=
      (memLp_one_iff_integrable.mp
        ⟨(measurable_χ (φ k)).aestronglyMeasurable.sub hg₁_meas, hk.trans ENNReal.one_lt_top⟩)
    have hχ : IntegrableOn (χ (φ k)) I volume := by
      refine Integrable.mono' (integrableOn_const (C := (1 : ℝ))
        (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
        (measurable_χ (φ k)).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (χ_nonneg (φ k) t)]
      exact χ_le_one (φ k) t
    exact (hχ.sub hdiff).congr_fun (fun t _ => by simp [Pi.sub_apply]) (measurableSet_Ioo)
  have hg₁_zero_one : ∀ᵐ t ∂(volume.restrict I), g₁ t = 0 ∨ g₁ t = 1 := by
    let ψ : ℝ → ℝ := fun t => min |g₁ t| |g₁ t - 1|
    have hψ_meas : AEStronglyMeasurable ψ (volume.restrict I) :=
      continuous_min.comp_aestronglyMeasurable
        (hg₁_meas.norm.prodMk (hg₁_meas.sub aestronglyMeasurable_const).norm)
    have hψ_le : ∀ k t, ψ t ≤ ‖χ (φ k) t - g₁ t‖ := fun k t => by
      rcases χ_mem_zero_one (φ k) t with h | h <;> rw [h, Real.norm_eq_abs]
      · simp [ψ, abs_sub_comm]
      · simp [ψ, abs_sub_comm]
    have hψ_eLp : eLpNorm ψ 1 (volume.restrict I) = 0 := by
      refine le_antisymm ?_ bot_le
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hconv_L1 fun k => ?_
      exact eLpNorm_mono fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))]
        exact hψ_le k t
    have hae0 : ψ =ᵐ[volume.restrict I] 0 :=
      (eLpNorm_eq_zero_iff hψ_meas one_ne_zero).1 hψ_eLp
    filter_upwards [hae0] with t ht
    simp only [ψ, Pi.zero_apply, min_eq_iff, abs_eq_zero] at ht
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  let g₂ : ℝ → ℝ := fun t => if t ∈ I then g₁ t else 0
  have hg₂_int : Integrable g₂ volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hg₁_int |>.congr
      (Filter.Eventually.of_forall fun t => by simp [g₂, Set.indicator_apply, I, one_div])
  have hg₂_av : ∀ a b : ℝ, -1 / 2 < a → a < b → b < 1 / 2 →
      ⨍ t in Set.Icc a b, g₂ t ∂volume = 1 / 2 := by
    intro a b ha hab hb
    have hIcc_sub : Set.Icc a b ⊆ I := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hint_diff : ∀ k, |(∫ t in a..b, χ (φ k) t) - (∫ t in a..b, g₁ t)| ≤
        (eLpNorm (fun t => χ (φ k) t - g₁ t) 1 (volume.restrict I)).toReal := by
      intro k
      have hχ_int : IntervalIntegrable (χ (φ k)) volume a b := by
        refine IntervalIntegrable.mono_fun' (f := χ (φ k)) (g := fun _ => (1 : ℝ))
          intervalIntegrable_const (measurable_χ (φ k)).aestronglyMeasurable ?_
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_of_nonneg (χ_nonneg (φ k) t)]
        exact χ_le_one (φ k) t
      have hg₁_int_ab : IntervalIntegrable g₁ volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
          (hg₁_int.mono_set (Set.Ioc_subset_Icc_self.trans hIcc_sub))
      rw [← intervalIntegral.integral_sub hχ_int hg₁_int_ab, intervalIntegral.integral_of_le hab.le]
      calc
        |∫ t in Set.Ioc a b, (χ (φ k) t - g₁ t)| = ‖∫ t in Set.Ioc a b, (χ (φ k) t - g₁ t)‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in Set.Ioc a b, ‖χ (φ k) t - g₁ t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in I, ‖χ (φ k) t - g₁ t‖ := by
            have hχ_I : IntegrableOn (χ (φ k)) I volume := by
              refine Integrable.mono' (integrableOn_const (C := (1 : ℝ))
                (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
                (measurable_χ (φ k)).aestronglyMeasurable ?_
              filter_upwards with t
              rw [Real.norm_eq_abs, abs_of_nonneg (χ_nonneg (φ k) t)]
              exact χ_le_one (φ k) t
            refine setIntegral_mono_set (hχ_I.sub hg₁_int).norm
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (LE.le.eventuallyLE (fun t ht => hIcc_sub ⟨ht.1.le, ht.2⟩))
        _ = (eLpNorm (fun t => χ (φ k) t - g₁ t) 1 (volume.restrict I)).toReal := by
            rw [eLpNorm_one_eq_lintegral_enorm, integral_eq_lintegral_of_nonneg_ae
              (f := fun t => ‖χ (φ k) t - g₁ t‖)
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((measurable_χ (φ k)).aestronglyMeasurable.sub hg₁_meas).norm]
            simp_rw [Real.norm_eq_abs, ← Real.enorm_eq_ofReal_abs]
    have hlim_g1 : Tendsto (fun k => ∫ t in a..b, χ (φ k) t) atTop (𝓝 (∫ t in a..b, g₁ t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => by
        simpa [Real.norm_eq_abs] using hint_diff k) ?_
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv_L1
    have hint_g1 : ∫ t in a..b, g₁ t = (b - a) / 2 :=
      tendsto_nhds_unique hlim_g1 (intervalIntegral_χ_tendsto a b hab.le φ hφ)
    have hint_g2 : ∫ t in Set.Icc a b, g₂ t = (b - a) / 2 := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab.le]
      have hcongr : Set.EqOn g₂ g₁ (Set.uIcc a b) := fun t ht => by
        have ht' : t ∈ I := hIcc_sub (Set.uIcc_of_le hab.le ▸ ht)
        simp [g₂, ht']
      rw [intervalIntegral.integral_congr hcongr, hint_g1]
    rw [setAverage_eq, hint_g2, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    have hba : b - a ≠ 0 := by linarith
    field_simp
  have hae_diff :=
    (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
      hg₂_int.locallyIntegrable
  have hae_I : ∀ᵐ x ∂(volume.restrict I),
      (g₁ x = 0 ∨ g₁ x = 1) ∧
        Tendsto (fun s => ⨍ y in s, g₂ y ∂volume)
          ((IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).filterAt x) (𝓝 (g₂ x)) :=
    hg₁_zero_one.and (ae_restrict_of_ae hae_diff)
  have hI_ne : volume.restrict I ≠ 0 := by
    intro h0
    have h1 : (volume.restrict I) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo] at h1
    norm_num at h1
  have : NeZero (volume.restrict I) := ⟨hI_ne⟩
  obtain ⟨x, ⟨hx01, hxtend⟩, hxI⟩ := (hae_I.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hright : Tendsto (fun y => ⨍ t in Set.Icc x y, g₂ t ∂volume) (𝓝[>] x) (𝓝 (g₂ x)) :=
    hxtend.comp (Real.tendsto_Icc_vitaliFamily_right x)
  have hev : ∀ᶠ y in 𝓝[>] x, ⨍ t in Set.Icc x y, g₂ t ∂volume = 1 / 2 := by
    have hmem : Set.Ioo x (1 / 2 : ℝ) ∈ 𝓝[>] x := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio (1 / 2), isOpen_Iio, hxI.2, fun y hy => ⟨hy.2, hy.1⟩⟩
    filter_upwards [hmem] with y hy
    exact hg₂_av x y hxI.1 hy.1 hy.2
  have hg2_eq : g₂ x = 1 / 2 :=
    tendsto_nhds_unique hright (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hg1_eq : g₁ x = 1 / 2 := by simpa [g₂, hxI] using hg2_eq
  rcases hx01 with h | h <;> linarith

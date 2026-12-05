import OMAStatements.S_mo_270389
import Mathlib

namespace Port270389
open Filter Topology
open scoped RealInnerProductSpace

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

section BLsec
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

lemma BL (m : E → H) (δ : E → H) (δ' : E →L[ℝ] H) (x₀ : E) (hm : ContinuousAt m x₀)
    (hδ : HasFDerivAt δ δ' x₀) (h0 : δ x₀ = 0) :
    HasFDerivAt (fun y => ⟪m y, δ y⟫) ((innerSL ℝ (m x₀)).comp δ') x₀ := by
  have h1 : HasFDerivAt (fun y => (innerSL ℝ (m x₀)) (δ y)) ((innerSL ℝ (m x₀)).comp δ') x₀ :=
    (innerSL ℝ (m x₀)).hasFDerivAt.comp x₀ hδ
  have h2 : HasFDerivAt (fun y => ⟪m y - m x₀, δ y⟫) (0 : E →L[ℝ] ℝ) x₀ := by
    rw [hasFDerivAt_iff_isLittleO]
    simp only [h0, inner_zero_right, sub_zero, ContinuousLinearMap.zero_apply]
    have hb : (fun y => δ y) =O[𝓝 x₀] fun y => y - x₀ := by
      simpa [h0] using hδ.isBigO_sub
    have ho : (fun y => m y - m x₀) =o[𝓝 x₀] fun _ => (1:ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      have h' : Tendsto (fun y => m y - m x₀) (𝓝 x₀) (𝓝 (m x₀ - m x₀)) :=
        hm.tendsto.sub tendsto_const_nhds
      simpa using h'
    have hmul : (fun y => ‖m y - m x₀‖ * ‖δ y‖) =o[𝓝 x₀] fun y => (1:ℝ) * ‖y - x₀‖ :=
      ho.norm_left.mul_isBigO hb.norm_norm
    have hmul' : (fun y => ‖m y - m x₀‖ * ‖δ y‖) =o[𝓝 x₀] fun y => y - x₀ := by
      simpa using hmul
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)).trans_isLittleO
      hmul'
    rw [one_mul, norm_mul, norm_norm, norm_norm]
    exact norm_inner_le_norm _ _
  have h3 := h1.add h2
  have h4 : HasFDerivAt (fun y => ⟪m y, δ y⟫) (((innerSL ℝ (m x₀)).comp δ') + 0) x₀ := by
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    show ⟪m y, δ y⟫ = ⟪m x₀, δ y⟫ + ⟪m y - m x₀, δ y⟫
    rw [inner_sub_left]
    ring
  exact h4.congr_fderiv (add_zero _)

end BLsec

lemma hD (F : E2 → E3) (hF : ContDiff ℝ 2 F) (x : E2) : HasFDerivAt F (fderiv ℝ F x) x :=
  (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt

lemma hD1 (F : E2 → E3) (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (fderiv ℝ F) :=
  hF.fderiv_right (by norm_num)

lemma hD2 (F : E2 → E3) (hF : ContDiff ℝ 2 F) (x : E2) :
    HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
  ((hD1 F hF).differentiable (by norm_num)).differentiableAt.hasFDerivAt

lemma hD2c (F : E2 → E3) (hF : ContDiff ℝ 2 F) : Continuous (fderiv ℝ (fderiv ℝ F)) :=
  (hD1 F hF).continuous_fderiv (by norm_num)

lemma hsym (F : E2 → E3) (hF : ContDiff ℝ 2 F) (x v w : E2) :
    fderiv ℝ (fderiv ℝ F) x v w = fderiv ℝ (fderiv ℝ F) x w v :=
  (hF.contDiffAt.isSymmSndFDerivAt (by simp)) v w

lemma hDv (F : E2 → E3) (hF : ContDiff ℝ 2 F) (x v : E2) :
    HasFDerivAt (fun t => fderiv ℝ F t v) ((fderiv ℝ (fderiv ℝ F) x).flip v) x := by
  have := (hD2 F hF x).clm_apply (hasFDerivAt_const v x)
  simpa using this

lemma T0 (F : E2 → E3) (hiso : ∀ x v : E2, ‖fderiv ℝ F x v‖ = ‖v‖) (x v w : E2) :
    ⟪fderiv ℝ F x v, fderiv ℝ F x w⟫ = ⟪v, w⟫ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    hiso, hiso, hiso]

lemma T1 (F : E2 → E3) (hF : ContDiff ℝ 2 F) (hiso : ∀ x v : E2, ‖fderiv ℝ F x v‖ = ‖v‖)
    (x y v w : E2) :
    ⟪fderiv ℝ (fderiv ℝ F) x y v, fderiv ℝ F x w⟫ +
      ⟪fderiv ℝ F x v, fderiv ℝ (fderiv ℝ F) x y w⟫ = 0 := by
  have h3 := (hDv F hF x v).inner ℝ (hDv F hF x w)
  have h4 : (fun t => ⟪fderiv ℝ F t v, fderiv ℝ F t w⟫) = fun _ => ⟪v, w⟫ :=
    funext fun t => T0 F hiso t v w
  rw [h4] at h3
  have h5 := h3.unique (hasFDerivAt_const _ x)
  have h6 := congrArg (fun L : E2 →L[ℝ] ℝ => L y) h5
  simp [fderivInnerCLM_apply] at h6
  linarith

lemma T2 (F : E2 → E3) (hF : ContDiff ℝ 2 F) (hiso : ∀ x v : E2, ‖fderiv ℝ F x v‖ = ‖v‖)
    (x y v w : E2) : ⟪fderiv ℝ (fderiv ℝ F) x y v, fderiv ℝ F x w⟫ = 0 := by
  have a1 := T1 F hF hiso x y v w
  have a2 := T1 F hF hiso x w y v
  have a3 := T1 F hF hiso x v w y
  rw [real_inner_comm (fderiv ℝ (fderiv ℝ F) x y w) (fderiv ℝ F x v), hsym F hF x y w] at a1
  rw [real_inner_comm (fderiv ℝ (fderiv ℝ F) x w v) (fderiv ℝ F x y), hsym F hF x w v] at a2
  rw [real_inner_comm (fderiv ℝ (fderiv ℝ F) x v y) (fderiv ℝ F x w), hsym F hF x v y] at a3
  linarith

lemma clm_decomp (φ : E2 →L[ℝ] ℝ) :
    φ = ∑ i : Fin 2, φ (EuclideanSpace.single i (1:ℝ)) • (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.ext fun u => ?_
  have hu : u = ∑ i : Fin 2, u i • EuclideanSpace.single i (1:ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two]
  conv_lhs => rw [hu]
  simp [Fin.sum_univ_two, mul_comm]

lemma T3 (F : E2 → E3) (hF : ContDiff ℝ 2 F) (hiso : ∀ x v : E2, ‖fderiv ℝ F x v‖ = ‖v‖)
    (x₀ : E2) :
    ⟪fderiv ℝ (fderiv ℝ F) x₀ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
      fderiv ℝ (fderiv ℝ F) x₀ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)⟫ =
    ⟪fderiv ℝ (fderiv ℝ F) x₀ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1),
      fderiv ℝ (fderiv ℝ F) x₀ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)⟫ := by
  set a : E2 := EuclideanSpace.single 0 1 with ha
  set b : E2 := EuclideanSpace.single 1 1 with hb
  set c : E3 := fderiv ℝ F x₀ b with hc
  let e : Fin 2 → E2 := fun i => EuclideanSpace.single i (1:ℝ)
  let P : Fin 2 → (E2 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  let ψ : E2 → (E2 →L[ℝ] ℝ) := fun y => (innerSL ℝ c).comp ((fderiv ℝ (fderiv ℝ F) y).flip a)
  have hΦ : ∀ y, HasFDerivAt (fun t => (innerSL ℝ c) (fderiv ℝ F t a)) (ψ y) y := fun y =>
    (innerSL ℝ c).hasFDerivAt.comp y (hDv F hF y a)
  let Dd : Fin 2 → (E2 →L[ℝ] ℝ) := fun i =>
    (innerSL ℝ (fderiv ℝ (fderiv ℝ F) x₀ (e i) a)).comp (0 - (fderiv ℝ (fderiv ℝ F) x₀).flip b)
  have hscal : ∀ i, HasFDerivAt (fun y => ψ y (e i)) (Dd i) x₀ := by
    intro i
    have hδ : HasFDerivAt (fun y => c - fderiv ℝ F y b)
        (0 - (fderiv ℝ (fderiv ℝ F) x₀).flip b) x₀ :=
      (hasFDerivAt_const c x₀).sub (hDv F hF x₀ b)
    have hm : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ F) y (e i) a) x₀ :=
      (((hD2c F hF).clm_apply continuous_const).clm_apply continuous_const).continuousAt
    have h := BL (fun y => fderiv ℝ (fderiv ℝ F) y (e i) a) (fun y => c - fderiv ℝ F y b)
      _ x₀ hm hδ (by simp [hc])
    have hfun : (fun y => ψ y (e i)) =
        fun y => ⟪fderiv ℝ (fderiv ℝ F) y (e i) a, c - fderiv ℝ F y b⟫ := by
      funext y
      rw [inner_sub_right, T2 F hF hiso y (e i) a b, sub_zero, real_inner_comm]
      rfl
    rw [hfun]
    exact h
  have hψ : HasFDerivAt ψ (∑ i, (Dd i).smulRight (P i)) x₀ := by
    have hψe : ψ = fun y => ∑ i, ψ y (e i) • P i := funext fun y => clm_decomp (ψ y)
    rw [hψe]
    exact HasFDerivAt.fun_sum fun i _ => (hscal i).smul_const (P i)
  have hs := second_derivative_symmetric_of_eventually_of_real (Eventually.of_forall hΦ) hψ a b
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    Fin.sum_univ_two, Dd, P, e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.flip_apply, zero_sub, innerSL_apply_apply,
    inner_neg_right, ContinuousLinearMap.smul_apply] at hs
  simp [ha, hb] at hs
  rw [hsym F hF x₀ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)] at hs
  linarith

lemma second_order (F : E2 → E3) (hF : ContDiff ℝ 2 F)
    (hiso : ∀ x v : E2, ‖fderiv ℝ F x v‖ = ‖v‖) (p : E2)
    (hmax : ∀ x, ⟪F x, F x⟫ ≤ ⟪F p, F p⟫) (v : E2) :
    ⟪F p, fderiv ℝ (fderiv ℝ F) p v v⟫ + ⟪v, v⟫ ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p + s • v) v t := fun t => by
    have := ((hasDerivAt_id t).smul_const v).const_add p
    simpa using this
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => F (p + s • v)) (fderiv ℝ F (p + t • v) v) t :=
    fun t => (hD F hF (p + t • v)).comp_hasDerivAt t (hγ t)
  have h2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ F (p + s • v) v)
      (fderiv ℝ (fderiv ℝ F) (p + t • v) v v) t := fun t => by
    exact (hDv F hF (p + t • v) v).comp_hasDerivAt t (hγ t)
  have h3 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪F (p + s • v), F (p + s • v)⟫)
      (2 * ⟪F (p + t • v), fderiv ℝ F (p + t • v) v⟫) t := fun t => by
    have h := (h1 t).inner ℝ (h1 t)
    have he : 2 * ⟪F (p + t • v), fderiv ℝ F (p + t • v) v⟫ =
        ⟪F (p + t • v), fderiv ℝ F (p + t • v) v⟫ + ⟪fderiv ℝ F (p + t • v) v, F (p + t • v)⟫ := by
      rw [real_inner_comm (F (p + t • v)) (fderiv ℝ F (p + t • v) v)]
      ring
    rw [he]
    exact h
  have h4 : deriv (fun s : ℝ => ⟪F (p + s • v), F (p + s • v)⟫) =
      fun t => 2 * ⟪F (p + t • v), fderiv ℝ F (p + t • v) v⟫ := funext fun t => (h3 t).deriv
  have h5 : HasDerivAt (fun t : ℝ => 2 * ⟪F (p + t • v), fderiv ℝ F (p + t • v) v⟫)
      (2 * (⟪F (p + (0:ℝ) • v), fderiv ℝ (fderiv ℝ F) (p + (0:ℝ) • v) v v⟫ +
        ⟪fderiv ℝ F (p + (0:ℝ) • v) v, fderiv ℝ F (p + (0:ℝ) • v) v⟫)) 0 :=
    ((h1 0).inner ℝ (h2 0)).const_mul 2
  have h6 : deriv (deriv (fun s : ℝ => ⟪F (p + s • v), F (p + s • v)⟫)) 0 =
      2 * (⟪F p, fderiv ℝ (fderiv ℝ F) p v v⟫ + ⟪v, v⟫) := by
    rw [h4, h5.deriv, T0 F hiso]
    simp
  have hmax' : IsLocalMax (fun s : ℝ => ⟪F (p + s • v), F (p + s • v)⟫) 0 :=
    Eventually.of_forall fun t => by
      have := hmax (p + t • v)
      simpa using this
  have hd0 := hmax'.deriv_eq_zero
  have hmin : IsLocalMin (fun s : ℝ => ⟪F (p + s • v), F (p + s • v)⟫) 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [h6]; linarith) hd0 (h3 0).continuousAt
  have hconst : (fun s : ℝ => ⟪F (p + s • v), F (p + s • v)⟫) =ᶠ[𝓝 0]
      fun _ => ⟪F p, F p⟫ := by
    filter_upwards [hmin] with t ht
    refine le_antisymm (hmax (p + t • v)) ?_
    have ht' : ⟪F (p + (0:ℝ) • v), F (p + (0:ℝ) • v)⟫ ≤ ⟪F (p + t • v), F (p + t • v)⟫ := ht
    simpa using ht'
  have h7 : deriv (deriv (fun s : ℝ => ⟪F (p + s • v), F (p + s • v)⟫)) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  rw [h6] at h7
  linarith

lemma exists_max (F : E2 → E3) (hF : Continuous F) (L : E2 ≃L[ℝ] E2)
    (hper : ∀ x y : E2, F x = F y ↔ ∀ i : Fin 2, ∃ k : ℤ, (L.symm (x - y)) i = (k : ℝ)) :
    ∃ p : E2, ∀ x, ⟪F x, F x⟫ ≤ ⟪F p, F p⟫ := by
  have hK : IsCompact (L '' Metric.closedBall (0 : E2) 2) :=
    (isCompact_closedBall 0 2).image L.continuous
  have hne : (L '' Metric.closedBall (0 : E2) 2).Nonempty :=
    ⟨L 0, 0, Metric.mem_closedBall_self (by norm_num), rfl⟩
  have hg : Continuous fun x : E2 => ⟪F x, F x⟫ := hF.inner hF
  obtain ⟨p, -, hp⟩ := hK.exists_isMaxOn hne hg.continuousOn
  refine ⟨p, fun x => ?_⟩
  let z' : E2 := WithLp.toLp 2 (fun i => Int.fract ((L.symm x) i))
  have hz' : ∀ i, z' i = Int.fract ((L.symm x) i) := fun i => rfl
  have hFx : F x = F (L z') := by
    rw [hper]
    intro i
    refine ⟨⌊(L.symm x) i⌋, ?_⟩
    rw [map_sub, L.symm_apply_apply]
    show (L.symm x) i - z' i = _
    rw [hz', Int.self_sub_fract]
  rw [hFx]
  apply hp
  refine ⟨z', ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_le_left (by norm_num), Fin.sum_univ_two, hz', hz', Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [Int.fract_nonneg ((L.symm x) 0), Int.fract_lt_one ((L.symm x) 0),
    Int.fract_nonneg ((L.symm x) 1), Int.fract_lt_one ((L.symm x) 1)]

end Port270389

open Port270389
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_270389.main := by
  rintro L ⟨F, hF, hper, hiso⟩
  obtain ⟨p, hp⟩ := exists_max F hF.continuous L hper
  have S := second_order F hF hiso p hp
  have hG := T3 F hF hiso p
  have hT2 := T2 F hF hiso p
  have hs := hsym F hF p
  have h00 : ⟪(EuclideanSpace.single 0 1 : E2), (EuclideanSpace.single 0 1 : E2)⟫ = 1 := by simp
  have h11 : ⟪(EuclideanSpace.single 1 1 : E2), (EuclideanSpace.single 1 1 : E2)⟫ = 1 := by simp
  have h01 : ⟪(EuclideanSpace.single 0 1 : E2), (EuclideanSpace.single 1 1 : E2)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single_apply]
  generalize (EuclideanSpace.single 0 1 : E2) = e0 at *
  generalize (EuclideanSpace.single 1 1 : E2) = e1 at *
  have hu0 : ⟪fderiv ℝ F p e0, fderiv ℝ F p e0⟫ = 1 := by rw [T0 F hiso, h00]
  have hu1 : ⟪fderiv ℝ F p e1, fderiv ℝ F p e1⟫ = 1 := by rw [T0 F hiso, h11]
  have hu01 : ⟪fderiv ℝ F p e0, fderiv ℝ F p e1⟫ = 0 := by rw [T0 F hiso, h01]
  have hli : LinearIndependent ℝ ![fderiv ℝ F p e0, fderiv ℝ F p e1] := by
    apply Orthonormal.linearIndependent
    rw [orthonormal_iff_ite]
    intro i j
    have hu10 : ⟪fderiv ℝ F p e1, fderiv ℝ F p e0⟫ = 0 := by rw [real_inner_comm]; exact hu01
    fin_cases i <;> fin_cases j
    · simpa using hu0
    · simpa using hu01
    · simpa using hu10
    · simpa using hu1
  have hW : Module.finrank ℝ (Submodule.span ℝ (Set.range ![fderiv ℝ F p e0, fderiv ℝ F p e1]))
      = 2 := by
    rw [finrank_span_eq_card hli]
    simp
  have hWo : Module.finrank ℝ
      (Submodule.span ℝ (Set.range ![fderiv ℝ F p e0, fderiv ℝ F p e1]))ᗮ = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (Set.range ![fderiv ℝ F p e0, fderiv ℝ F p e1]))
    rw [hW, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨n, hn0, hn⟩ := finrank_eq_one_iff'.1 hWo
  have memW : ∀ X : E3, ⟪X, fderiv ℝ F p e0⟫ = 0 → ⟪X, fderiv ℝ F p e1⟫ = 0 →
      X ∈ (Submodule.span ℝ (Set.range ![fderiv ℝ F p e0, fderiv ℝ F p e1]))ᗮ := by
    intro X hX0 hX1
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      fin_cases i
      · simpa [real_inner_comm] using hX0
      · simpa [real_inner_comm] using hX1
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  obtain ⟨α, hα⟩ := hn ⟨_, memW (fderiv ℝ (fderiv ℝ F) p e0 e0) (hT2 e0 e0 e0) (hT2 e0 e0 e1)⟩
  obtain ⟨β, hβ⟩ := hn ⟨_, memW (fderiv ℝ (fderiv ℝ F) p e0 e1) (hT2 e0 e1 e0) (hT2 e0 e1 e1)⟩
  obtain ⟨γ, hγ⟩ := hn ⟨_, memW (fderiv ℝ (fderiv ℝ F) p e1 e1) (hT2 e1 e1 e0) (hT2 e1 e1 e1)⟩
  have hP : fderiv ℝ (fderiv ℝ F) p e0 e0 = α • (n : E3) := (congrArg Subtype.val hα).symm
  have hR : fderiv ℝ (fderiv ℝ F) p e0 e1 = β • (n : E3) := (congrArg Subtype.val hβ).symm
  have hQ : fderiv ℝ (fderiv ℝ F) p e1 e1 = γ • (n : E3) := (congrArg Subtype.val hγ).symm
  have hR' : fderiv ℝ (fderiv ℝ F) p e1 e0 = β • (n : E3) := by rw [hs e1 e0, hR]
  have hnn : 0 < ⟪(n : E3), (n : E3)⟫ := by
    apply real_inner_self_pos.2
    intro h
    exact hn0 (Subtype.ext h)
  rw [hP, hQ, hR] at hG
  simp only [inner_smul_left, inner_smul_right, conj_trivial] at hG
  have hαγ : α * γ = β * β := by
    have h : (α * γ - β * β) * ⟪(n : E3), (n : E3)⟫ = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  have Sv := S (β • e0 - α • e1)
  have hvv : fderiv ℝ (fderiv ℝ F) p (β • e0 - α • e1) (β • e0 - α • e1) = 0 := by
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      hP, hQ, hR, hR', smul_smul, ← sub_smul]
    have hc : β * (β * α - α * β) - α * (β * β - α * γ) = 0 := by
      rw [← hαγ]
      ring
    rw [hc, zero_smul]
  rw [hvv, inner_zero_right, zero_add] at Sv
  have hv0 : β • e0 - α • e1 = 0 := real_inner_self_nonpos.1 Sv
  have hα0 : α = 0 := by
    have h := congrArg (fun w => ⟪w, e1⟫) hv0
    simp only [inner_sub_left, inner_smul_left, conj_trivial, h01, h11, inner_zero_left] at h
    linarith
  have S0 := S e0
  rw [hP, hα0, zero_smul, inner_zero_right, h00] at S0
  linarith

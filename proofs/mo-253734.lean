import OMAStatements.S_mo_253734

-- Problem: Null controllability of the heat equation with an interior control, keeping the state nonnegative
-- Upstream: statements/mo-253734.lean (declaration OMA.S_mo_253734.main)
-- Credit: @tyluh
--
-- Disproof. Counterexample in dimension 1: Ω = (0,1), control region ω = (0,1/2), T = 1, y₀ = 1.
-- Test the equation against φ(t,x) = e^{160 t} ψ(x), ψ(x) = max((x - 1/2)(1 - x), 0)³, a C² function
-- that vanishes on ω and on ∂Ω and satisfies ψ'' + 160 ψ ≥ 0. Then the control term drops out, the
-- interior term ∫∫ y (∂ₜφ + Δφ) is ≥ 0 because y ≥ 0, and the identity at the final time gives
-- 0 - ∫ y₀ ψ ≥ 0, impossible since ∫_Ω ψ > 0. So the heat that starts outside the heated region
-- cannot be removed exactly without the state going negative somewhere.
--
-- Scope: this file proves the single counterexample above and nothing more general. The same test function
-- has ψ'(1) = 0, so the example also rules out the Neumann reading the source mentions.
-- Prior work: a 2016 comment on the MathOverflow question (Fan Zheng) already suspects a negative answer.
-- Related papers on positivity constraints (Lohéac, Trélat, Zuazua, M3AS 27 (2017); Pighin, Zuazua,
-- arXiv:1711.07678) were not read in full by us. The obstruction follows from the maximum principle, so this
-- is a machine-checked answer to an unanswered question and should not be read as a new theorem.

section PartM1

open MeasureTheory Set OMA.S_mo_253734
open scoped Topology

namespace MO253734

noncomputable def cub (t : ℝ) : ℝ := (max t 0) ^ 3
noncomputable def pp (u : ℝ) : ℝ := (u - 1 / 2) * (1 - u)
noncomputable def psi (u : ℝ) : ℝ := cub (pp u)
noncomputable def dpsi (u : ℝ) : ℝ := 3 * (max (pp u) 0) ^ 2 * (3 / 2 - 2 * u)
noncomputable def ddpsi (u : ℝ) : ℝ :=
  6 * max (pp u) 0 * (3 / 2 - 2 * u) * (3 / 2 - 2 * u) + 3 * (max (pp u) 0) ^ 2 * (-2)

lemma hasDerivAt_zero_of_le_sq {f : ℝ → ℝ} {C : ℝ} (h0 : f 0 = 0)
    (hf : ∀ h : ℝ, |h| < 1 → |f h| ≤ C * h ^ 2) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, h0, sub_zero, smul_zero]
  have hO : (fun h : ℝ => f h) =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
    have : |h| < 1 := by simpa [Real.dist_eq] using hh
    simpa [Real.norm_eq_abs, abs_pow] using hf h this
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)

lemma max_le_abs' (h : ℝ) : max h 0 ≤ |h| := max_le (le_abs_self h) (abs_nonneg h)

lemma cub_hasDerivAt (t : ℝ) : HasDerivAt cub (3 * (max t 0) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have e : cub =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [cub, max_eq_right (le_of_lt (show s < 0 from hs))]
    have := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e
    simpa [max_eq_right ht.le] using this
  · subst ht
    have := hasDerivAt_zero_of_le_sq (f := cub) (C := 1) (by simp [cub]) (fun h hh => by
      have h1 := max_le_abs' h
      have h0 : 0 ≤ max h 0 := le_max_right _ _
      have habs : 0 ≤ |h| := abs_nonneg h
      rw [cub, abs_of_nonneg (pow_nonneg h0 3), one_mul, ← sq_abs]
      nlinarith [pow_le_pow_left₀ h0 h1 3, mul_nonneg habs habs])
    simpa using this
  · have e : cub =ᶠ[𝓝 t] fun s => s ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [cub, max_eq_left (le_of_lt (show 0 < s from hs))]
    have := (hasDerivAt_pow 3 t).congr_of_eventuallyEq e
    simpa [max_eq_left ht.le] using this

lemma sq_hasDerivAt (t : ℝ) : HasDerivAt (fun s : ℝ => 3 * (max s 0) ^ 2) (6 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have e : (fun s : ℝ => 3 * (max s 0) ^ 2) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [max_eq_right (le_of_lt (show s < 0 from hs))]
    have := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e
    simpa [max_eq_right ht.le] using this
  · subst ht
    have := hasDerivAt_zero_of_le_sq (f := fun s : ℝ => 3 * (max s 0) ^ 2) (C := 3) (by simp)
      (fun h _ => by
        have h1 := max_le_abs' h
        have h0 : 0 ≤ max h 0 := le_max_right _ _
        rw [abs_of_nonneg (by positivity), ← sq_abs h]
        nlinarith [pow_le_pow_left₀ h0 h1 2])
    simpa using this
  · have e : (fun s : ℝ => 3 * (max s 0) ^ 2) =ᶠ[𝓝 t] fun s => 3 * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [max_eq_left (le_of_lt (show 0 < s from hs))]
    have := ((hasDerivAt_pow 2 t).const_mul 3).congr_of_eventuallyEq e
    refine this.congr_deriv ?_
    rw [max_eq_left ht.le]; norm_num; ring

lemma cub_contDiff : ContDiff ℝ 2 cub := by
  have hd : deriv cub = fun t => 3 * (max t 0) ^ 2 := funext fun t => (cub_hasDerivAt t).deriv
  have hd2 : deriv (fun t : ℝ => 3 * (max t 0) ^ 2) = fun t => 6 * max t 0 :=
    funext fun t => (sq_hasDerivAt t).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (cub_hasDerivAt t).differentiableAt, by simp, ?_⟩
  rw [hd, show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiff_succ_iff_deriv]
  refine ⟨fun t => (sq_hasDerivAt t).differentiableAt, by simp, ?_⟩
  rw [hd2, contDiff_zero]
  fun_prop

lemma pp_hasDerivAt (u : ℝ) : HasDerivAt pp (3 / 2 - 2 * u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
  have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := (hasDerivAt_id u).const_sub _
  refine (h1.mul h2).congr_deriv ?_
  ring

lemma psi_hasDerivAt (u : ℝ) : HasDerivAt psi (dpsi u) u :=
  (cub_hasDerivAt (pp u)).comp u (pp_hasDerivAt u)

lemma dpsi_hasDerivAt (u : ℝ) : HasDerivAt dpsi (ddpsi u) u := by
  have h1 : HasDerivAt (fun u => 3 * (max (pp u) 0) ^ 2) (6 * max (pp u) 0 * (3 / 2 - 2 * u)) u :=
    (sq_hasDerivAt (pp u)).comp u (pp_hasDerivAt u)
  have h2 : HasDerivAt (fun u : ℝ => 3 / 2 - 2 * u) (-2) u := by
    simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub (3 / 2)
  exact h1.mul h2

lemma key_ineq (u : ℝ) : 0 ≤ 160 * psi u + ddpsi u := by
  unfold psi cub ddpsi
  by_cases hp : pp u ≤ 0
  · simp [max_eq_right hp]
  · rw [not_le] at hp
    rw [max_eq_left hp.le]
    have e : (3 / 2 - 2 * u) * (3 / 2 - 2 * u) = 1 / 4 - 4 * pp u := by unfold pp; ring
    have : 160 * pp u ^ 3 + (6 * pp u * (3 / 2 - 2 * u) * (3 / 2 - 2 * u) + 3 * pp u ^ 2 * -2)
        = pp u * (160 * pp u ^ 2 - 30 * pp u + 3 / 2) := by
      rw [mul_assoc (6 * pp u), e]; ring
    rw [this]
    exact mul_nonneg hp.le (by nlinarith [sq_nonneg (pp u - 3 / 32)])

end MO253734

end PartM1

section PartM2

open MeasureTheory Set OMA.S_mo_253734
open scoped Topology

namespace MO253734

abbrev E1 := E 1

def Om : Set E1 := {x | x 0 * (x 0 - 1) < 0}
def om : Set E1 := {x | 0 < x 0 ∧ x 0 < 1 / 2}
noncomputable def phi (t : ℝ) (x : E1) : ℝ := Real.exp (160 * t) * psi (x 0)

lemma coord_contDiff : ContDiff ℝ 2 (fun x : E1 => x 0) :=
  (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).contDiff

lemma coord_continuous : Continuous (fun x : E1 => x 0) := coord_contDiff.continuous

lemma norm_E1 (x : E1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma Om_mem {x : E1} : x ∈ Om ↔ 0 < x 0 ∧ x 0 < 1 := by
  show x 0 * (x 0 - 1) < 0 ↔ _
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; nlinarith

lemma Om_bounded : Bornology.IsBounded Om := by
  refine (Metric.isBounded_closedBall (x := (0 : E1)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, norm_E1, abs_le]
  have := Om_mem.1 hx
  constructor <;> linarith

lemma add_smul_single (x : E1) (r : ℝ) :
    (x + r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = x 0 + r := by
  simp

lemma Om_regular : IsRegularDomain Om := by
  refine ⟨Om_bounded, fun x => x 0 * (x 0 - 1), ?_, rfl, ?_⟩
  · exact coord_contDiff.mul (coord_contDiff.sub contDiff_const)
  · intro x hx hf
    have hρ : DifferentiableAt ℝ (fun x : E1 => x 0 * (x 0 - 1)) x :=
      ((coord_contDiff.mul (coord_contDiff.sub contDiff_const)).differentiable (by norm_num)) x
    have hline : HasDerivAt (fun r : ℝ => x + r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).const_add x
    have h1 := hρ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    rw [hf] at h1
    have h2 : HasDerivAt (fun r : ℝ => (x 0 + r) * (x 0 + r - 1)) (2 * x 0 - 1) 0 := by
      have a : HasDerivAt (fun r : ℝ => x 0 + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      have b : HasDerivAt (fun r : ℝ => x 0 + r - 1) 1 0 := a.sub_const 1
      refine (a.mul b).congr_deriv ?_
      simp; ring
    have e : (fun r : ℝ => (fun x : E1 => x 0 * (x 0 - 1)) (x + r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
        = fun r : ℝ => (x 0 + r) * (x 0 + r - 1) := by
      funext r; simp only [add_smul_single]
    rw [Function.comp_def, e] at h1
    have := h1.unique h2
    simp at this
    have hx' : x 0 * (x 0 - 1) = 0 := hx
    rcases mul_eq_zero.1 hx' with h0 | h0 <;> nlinarith

lemma psi_eq_zero_of_le {u : ℝ} (h : pp u ≤ 0) : psi u = 0 := by
  simp [psi, cub, max_eq_right h]

lemma phi_test (T : ℝ) : IsTest Om T phi := by
  constructor
  · have hx : ContDiff ℝ 2 (fun p : ℝ × E1 => p.2 0) := coord_contDiff.comp contDiff_snd
    have hpp : ContDiff ℝ 2 (fun p : ℝ × E1 => pp (p.2 0)) :=
      (hx.sub contDiff_const).mul (contDiff_const.sub hx)
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul (cub_contDiff.comp hpp)
  · intro t _ x hx
    have hsub := frontier_lt_subset_eq (coord_continuous.mul (coord_continuous.sub continuous_const))
      (continuous_const (y := (0 : ℝ))) hx
    have hx' : x 0 * (x 0 - 1) = 0 := hsub
    have : pp (x 0) ≤ 0 := by
      unfold pp
      rcases mul_eq_zero.1 hx' with h0 | h0
      · rw [h0]; norm_num
      · have : x 0 = 1 := by linarith
        rw [this]; norm_num
    simp [phi, psi_eq_zero_of_le this]

lemma phi_deriv_t (t : ℝ) (x : E1) :
    deriv (fun τ => phi τ x) t = 160 * Real.exp (160 * t) * psi (x 0) := by
  have h : HasDerivAt (fun τ : ℝ => Real.exp (160 * τ) * psi (x 0))
      (Real.exp (160 * t) * 160 * psi (x 0)) t := by
    have := ((hasDerivAt_id t).const_mul (160 : ℝ)).exp
    simpa using this.mul_const (psi (x 0))
  rw [show (fun τ => phi τ x) = fun τ : ℝ => Real.exp (160 * τ) * psi (x 0) from rfl, h.deriv]
  ring

lemma phi_laplacian (t : ℝ) (x : E1) :
    laplacian (phi t) x = Real.exp (160 * t) * ddpsi (x 0) := by
  unfold laplacian
  rw [Fin.sum_univ_one]
  have e : (fun r : ℝ => phi t (x + r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      = fun r : ℝ => Real.exp (160 * t) * psi (x 0 + r) := by
    funext r; simp only [phi, add_smul_single]
  rw [e, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun r : ℝ => Real.exp (160 * t) * psi (x 0 + r))
      = fun r : ℝ => Real.exp (160 * t) * dpsi (x 0 + r) := by
    funext r
    have := ((psi_hasDerivAt (x 0 + r)).comp r ((hasDerivAt_id r).const_add (x 0))).const_mul
      (Real.exp (160 * t))
    simpa using this.deriv
  rw [h1]
  have := ((dpsi_hasDerivAt (x 0 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 0))).const_mul
    (Real.exp (160 * t))
  simpa using this.deriv

end MO253734

end PartM2

section PartM3

open MeasureTheory Set OMA.S_mo_253734
open scoped Topology

namespace MO253734

lemma psi_nonneg (u : ℝ) : 0 ≤ psi u := by
  unfold psi cub; positivity

lemma psi_continuous : Continuous psi :=
  (cub_contDiff.continuous).comp (by unfold pp; fun_prop)

def Vset : Set E1 := {x | 5 / 8 < x 0 ∧ x 0 < 7 / 8}

lemma Vset_open : IsOpen Vset :=
  (isOpen_lt continuous_const coord_continuous).inter (isOpen_lt coord_continuous continuous_const)

lemma Vset_nonempty : Vset.Nonempty := by
  refine ⟨(3 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ?_⟩
  show 5 / 8 < _ ∧ _ < 7 / 8
  simp; norm_num

lemma Vset_sub : Vset ⊆ Om := fun x hx => Om_mem.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma psi_lower {x : E1} (hx : x ∈ Vset) : (1 / 64 : ℝ) ^ 3 ≤ psi (x 0) := by
  have h1 : (1 / 64 : ℝ) ≤ pp (x 0) := by
    unfold pp; nlinarith [hx.1, hx.2]
  unfold psi cub
  rw [max_eq_left (by linarith)]
  exact pow_le_pow_left₀ (by norm_num) h1 3

lemma mass_pos : 0 < ∫ x in Om, psi (x 0) := by
  have hcont : Continuous (fun x : E1 => psi (x 0)) := psi_continuous.comp coord_continuous
  have hOm_meas : MeasurableSet Om :=
    (isOpen_lt (coord_continuous.mul (coord_continuous.sub continuous_const)) continuous_const).measurableSet
  have hint : IntegrableOn (fun x : E1 => psi (x 0)) Om :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E1) 1)).mono_set
      (fun x hx => by
        rw [mem_closedBall_zero_iff, norm_E1, abs_le]
        have := Om_mem.1 hx
        constructor <;> linarith)
  have hVfin : volume Vset < ⊤ := (Om_bounded.subset Vset_sub).measure_lt_top
  have hVpos : 0 < volume Vset := Vset_open.measure_pos volume Vset_nonempty
  have h1 : ∫ x in Vset, psi (x 0) ≤ ∫ x in Om, psi (x 0) :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => psi_nonneg _)
      (Filter.Eventually.of_forall Vset_sub)
  have h2 : ∫ _x in Vset, (1 / 64 : ℝ) ^ 3 ≤ ∫ x in Vset, psi (x 0) :=
    setIntegral_mono_on (integrableOn_const (hs := hVfin.ne)) (hint.mono_set Vset_sub)
      Vset_open.measurableSet (fun x hx => psi_lower hx)
  have h3 : 0 < ∫ _x in Vset, (1 / 64 : ℝ) ^ 3 := by
    rw [setIntegral_const, smul_eq_mul]
    have : 0 < (volume Vset).toReal := ENNReal.toReal_pos hVpos.ne' hVfin.ne
    simp only [Measure.real]
    positivity
  linarith

end MO253734

end PartM3

open MeasureTheory Set OMA.S_mo_253734 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253734.main) := by
  intro hmain
  have : IsFiniteMeasure (volume.restrict MO253734.Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact MO253734.Om_bounded.measure_lt_top⟩
  have hom_open : IsOpen MO253734.om :=
    (isOpen_lt continuous_const MO253734.coord_continuous).inter
      (isOpen_lt MO253734.coord_continuous continuous_const)
  have hom_sub : MO253734.om ⊆ MO253734.Om := fun x hx =>
    MO253734.Om_mem.2 ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨h, y, -, ⟨-, -, hsol⟩, hnonneg, hfinal⟩ := hmain 1 MO253734.Om MO253734.om 1
    (fun _ => 1) le_rfl MO253734.Om_regular hom_open hom_sub one_pos (memLp_const 1)
    (Filter.Eventually.of_forall fun _ => zero_le_one)
  have key := hsol MO253734.phi (MO253734.phi_test 1) 1 (by simp)
  -- final state vanishes
  have t1 : ∫ x in MO253734.Om, y 1 x * MO253734.phi 1 x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hfinal] with x hx
    simp [hx]
  -- the control term vanishes: the test function is zero on the control region
  have t3 : ∫ p in Ioo (0 : ℝ) 1 ×ˢ MO253734.om, h p.1 p.2 * MO253734.phi p.1 p.2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    have hx : p.2 ∈ MO253734.om := hp.2
    have : MO253734.pp (p.2 0) ≤ 0 := by
      unfold MO253734.pp
      nlinarith [hx.1, hx.2]
    simp [MO253734.phi, MO253734.psi_eq_zero_of_le this]
  -- the interior term is nonnegative
  have t2 : 0 ≤ ∫ p in Ioo (0 : ℝ) 1 ×ˢ MO253734.Om,
      y p.1 p.2 * (deriv (fun τ => MO253734.phi τ p.2) p.1 + laplacian (MO253734.phi p.1) p.2) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hnonneg] with p hp
    refine mul_nonneg hp ?_
    rw [MO253734.phi_deriv_t, MO253734.phi_laplacian]
    have := MO253734.key_ineq (p.2 0)
    have he := (Real.exp_pos (160 * p.1)).le
    nlinarith [mul_nonneg he this]
  have t0 : ∫ x in MO253734.Om, (fun _ => (1 : ℝ)) x * MO253734.phi 0 x
      = ∫ x in MO253734.Om, MO253734.psi (x 0) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [MO253734.phi]
  rw [t1, t3, t0] at key
  have := MO253734.mass_pos
  linarith

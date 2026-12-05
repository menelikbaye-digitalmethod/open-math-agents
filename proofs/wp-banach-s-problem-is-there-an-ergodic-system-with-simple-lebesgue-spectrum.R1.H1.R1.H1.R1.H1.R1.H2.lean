import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. Modified packet-pair proof.
/- OpenAI ThreeTorus, openai/math @3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). Port with revised passage mass, joint-torus transfer and signal periodization and direct-shift fast averaging arguments. -/
open _root_ renaming UnitAddCircle → Qaa, ContDiff → Qab, Continuous → Qac, deriv → Qad, WithTop → Qae, Measurable → Qai, HasCompactSupport → Qaj, tsupport → Qak, fourier → Qal, iteratedDeriv → Qam, Fintype → Qan, IsOpen → Qao, subset_tsupport → Qaq, Disjoint → Qar, MeasurableSpace → Qas, sq_nonneg → Qaw, fourierCoeff → Qax, starRingEnd → Qay, IsCompact → Qaz, continuous_fst → QaA, abs_of_nonneg → QaB, norm_mul → QaC, abs_of_pos → QaD, continuous_finsetSum → QaE, mul_le_mul_of_nonneg_left → QaF, iteratedFDeriv → QaG, Pairwise → QaH, abs_nonneg → QaJ, smul_eq_mul → QaK, norm_nonneg → QaL, Summable → QaM, mul_one → QaN, NormedAddCommGroup → QaO, NormedSpace → QaP, sub_zero → QaQ, continuous_id → QaR, mul_comm → QaT, le_max_left → QaU, measurable_fst → QaV, abs_mul → QaW, MeasurableSet → QaX, contDiff_const → QaY, one_mul → QaZ, zero_add → Qba, le_max_right → Qbc, lt_of_le_of_lt → Qbd, le_rfl → Qbf, isClosed_tsupport → Qbh, continuous_snd → Qbi, contDiff_apply → Qbj, abs_div → Qbl, contDiff_id → Qbm, closure_minimal → Qbn, interior_subset → Qbo, mul_pos → Qbp, mul_nonneg → Qbq, isOpen_Ioo → Qbr, HasDerivAt → Qbt, add_le_add → Qbu, continuous_const → Qbv, le_abs_self → Qbx, neg_neg → Qbz, TendstoUniformly → QbA, isCompact_univ → QbB, HasDerivWithinAt → QbC, contDiff_fst → QbE, mul_sub → QbG, mul_pow → QbH, ContinuousOn → QbI, div_pos → QbJ, map_mul → QbO, add_comm → QbR, div_le_iff₀ → QbT, mul_assoc → QbU, mul_le_mul_of_nonneg_right → QbV, convex_Icc → QbW, dist_zero_right → QbX, LipschitzWith → Qca, sub_eq_add_neg → Qcd, add_zero → Qcf, IntervalIntegrable → Qch, mul_ne_zero → Qcj, abs_zero → Qck, dist_eq_norm → Qcl, measurableSet_Ioc → Qcm, ContDiffAt → Qcn, lt_of_not_ge → Qco, congrFun → Qcs, FiniteDimensional → Qcu, intervalIntegrable_const → Qcv, sub_self → Qcw, TopologicalSpace → Qcx, exists_nat_gt → Qcy, contDiff_snd → QcB, Differentiable → QcC, min_le_right → QcE, min_le_left → QcG, ite_true → QcI, add_assoc → QcL, sub_add_cancel → QcM, abs_of_nonpos → QcN, TendstoUniformlyOn → QcO, isClosed_closure → QcP, abs_add_le → QcQ, zsmul_eq_mul → QcR, norm_sub_le → QcT, iteratedDeriv_succ → QcU, continuous_parametric_integral_of_continuous → QcV, continuous_swap → QcW, strictMonoOn_of_deriv_pos → QcY, deriv_const_mul → QcZ, ite_false → Qde, CompleteSpace → Qdh, add_left_comm → Qdi, div_le_div_of_nonneg_right → Qdk, contDiff_iff_contDiffAt → Qdl, measurableSet_Icc → Qdm, div_nonneg → Qdn, iteratedDeriv_one → Qdo, norm_add_le → Qdp, mul_le_mul → Qdq, gt_mem_nhds → Qdr, contDiffAt_const → Qdt, le_of_not_gt → Qdu, nsmul_eq_mul → Qdw, zero_lt_one → Qdx, measurable_const → Qdy, measurable_from_prod_countable_right → QdC, fourier_apply → QdE, isOpen_univ → QdF, mul_left_cancel₀ → QdL, ContinuousAt → QdM, isClosed_univ → QdN, exists_nat_ge → QdO, mul_inv_cancel_left₀ → QdP, tendsto_const_nhds → QdQ, starRingEnd_self_apply → QdR, tsum_eq_sum → QdS, integral_withDensity_eq_integral_toReal_smul → QdW, subset_closure → QdZ, iteratedDeriv_const_mul_field → Qeg, iteratedDeriv_zero → Qeh, contDiffAt_fst → Qej, add_left_cancel → Qek, tendsto_natCast_atTop_atTop → Qex, finsum_eq_sum_of_support_subset → Qey, iteratedDeriv_comp_add_const → QeD, mul_le_of_le_one_left → QeH, le_add_of_nonneg_right → QeI, MeasurableSingletonClass → QeM, mul_le_of_le_one_right → QeN, hasFDerivAt_integral_of_dominated_of_fderiv_le'' → QeP, iteratedDerivWithin_eq_iteratedDeriv → QeU, tendsto_of_tendsto_of_tendsto_of_le_of_le' → QeV
open AddCircle renaming haarAddCircle → Qaf, measurable_mk' → QbD, coe_add → QbS, coe_sub → Qce, equivIoc → Qcq, volume_eq_smul_haarAddCircle → QcS, coe_zsmul → Qdj, measurableEquivIoc → QdT, coe_eq_zero_iff → QdU, continuous_mk' → Qev, integral_preimage → Qez, measurePreserving_mk → QeG
open Real renaming pi → Qag, sqrt → Qat, norm_eq_abs → Qav, sqrt_sq → QdJ, sqrt_nonneg → QdK, volume_real_Icc_of_le → QeJ, norm_exp_I_mul_ofReal_sub_one_le → QeT
open Complex renaming exp → Qah, norm_real → QbQ, ofReal_one → QcK, I → QcX, conj_ofReal → QdA, norm_exp_ofReal_mul_I → QdI, cpow_def_of_ne_zero → Qec, exp_add → Qed
open HasCompactSupport renaming of_compactSpace → Qap, intro → QcD
open ENNReal renaming ofReal → Qau, toReal_ofReal → QbP, ofReal_lt_top → Qet
open Fintype renaming card → QaI, equivFin → Qct, sum_sigma → QdV, sum_sum_type → QeO
open Function renaming support → QaS, Periodic → Qbk, comp_apply → Qbs, comp_def → Qbw, uncurry → QbN, invFunOn → Qds
open Nat renaming cast_nonneg → Qbb
open Filter.Eventually renaming of_forall → Qbe
open Finset renaming sum_congr → Qbg, univ → QbF, sum_le_sum → Qcb, sum_eq_single → Qcc, Icc → Qci, sum_mul → Qcr, mem_Icc → Qcz, measurable_sum → QcF, mul_sum → QcJ, sum_sub_distrib → Qdb, mem_univ → Qdd, sum_const → Qdv, sum_nonneg → Qdz, card_univ → QdB, sum_comm → QdD, abs_sum_le_sum_abs → Qei, mem_insert_of_mem → Qen, sum_coe_sort → Qeo
open Prod renaming fst → Qby, swap → Qcp
open Subtype renaming ext → QbK
open Sum renaming elim → QbL, elim_inl → Qdf, elim_inr → Qdg
open ContinuousLinearMap renaming inl → QbM, inr → Qew
open Circle renaming norm_coe → QbY
open Int renaming cast_neg → QbZ, cast_natCast → Qdc, lt_floor_add_one → QeE
open intervalIntegral renaming integral_const_mul → Qcg, integral_add_adjacent_intervals → QdG, integral_add → QdY, integral_congr → Qef, norm_integral_le_integral_norm → QeA, integral_const → QeB, integral_eq_integral_of_support_subset → QeC, continuous_parametric_intervalIntegral_of_continuous' → QeQ, differentiable_integral_of_continuous → QeR, integral_hasDerivAt_right → QeS
open ContDiff renaming sum → QcA
open Sigma renaming fst → QcH
open Metric renaming mem_closedBall → Qda, ball_mem_nhds → Qea, closedBall_mem_nhds → Qer
open Continuous renaming aestronglyMeasurable → QdH, quotient_lift → Qeb, memLp_of_hasCompactSupport → QeW
open Equiv renaming trans_apply → QdX, symm_apply_apply → Qeu
open ContinuousOn renaming intervalIntegrable → Qee
open Homeomorph renaming prodComm → Qel
open Set renaming disjoint_left → Qem, indicator_of_mem → Qep, indicator_of_notMem → Qeq, indicator_nonneg → QeF, indicator_apply → QeK
open Summable renaming of_nonneg_of_le → Qes
open Quotient renaming mk_surjective → QeL
namespace OAI
section TorusInterface
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace PkT
abbrev sP:=Fin 3→ Qaa
abbrev Cover:=Fin 3→ ℝ
def project (x: Cover) : sP:=fun i=>(x i: Qaa)
def Smooth (T: sP→ sP) : Prop:=
  ∀ x: Cover, ∃ U: Set Cover,Qao U∧ x ∈ U∧
    ∃ F: Cover→ Cover,ContDiffOn ℝ ((⊤:ℕ∞):Qae ℕ∞) F U∧
      ∀ y ∈ U,T (project y) = project (F y)
def μ: Measure sP:=Measure.pi (fun _: Fin 3=>Qaf)
abbrev H: Type:=Lp ℂ 2 μ
end PkT
end
end TorusInterface
end OAI
namespace OAI
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology
open Set Function Filter
open scoped Topology NNReal
open MeasureTheory Filter Set
open MeasureTheory Set Function
open scoped Topology ENNReal
open scoped Topology BigOperators
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PkT
lemma iG
    {E: Type} {G: Type*} [QaO E] [QaP ℝ E] [Qcu ℝ E]
    [QaO G] [QaP ℝ G] [Qdh G]
    {F: E × ℝ→ G} (hF: Qab ℝ 1 F) (a b: ℝ) (x: E) :
    HasFDerivAt (fun y=> ∫ t in a..b,F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (QbM ℝ E ℝ)) x:=by
  let D: E × ℝ→ E →L[ℝ] G:=fun p=>
    (fderiv ℝ F p).comp (QbM ℝ E ℝ)
  have hD: Qac D:=hF.continuous_fderiv (by norm_num) |>.clm_comp Qbv
  obtain ⟨C,hC⟩ :=((isCompact_closedBall x 1).prod (isCompact_uIcc (a:=a) (b:=b))).exists_bound_of_continuousOn hD.continuousOn
  refine QeP
    (F:=fun y t=>F (y,t)) (F' :=fun y t=>D (y,t))
    (bound:=fun _=>C) (Qer x (by norm_num: (0:ℝ)<1)) ?_ ?_ ?_ ?_
    Qcv ?_
  · exact Eventually.of_forall (fun y=>(hF.continuous.comp (continuous_const.prodMk QaR)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk QaR)).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk QaR)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    exact hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall (fun t y _=>by
      simpa [D,Qbw] using ((hF.differentiable one_ne_zero ((QbM ℝ E ℝ) y+(0,t))).hasFDerivAt).comp y
        ((QbM ℝ E ℝ).hasFDerivAt.add_const (0,t)))
lemma lH
    {E: Type} {G: Type*} [QaO E] [QaP ℝ E] [Qcu ℝ E]
    [QaO G] [QaP ℝ G] [Qdh G]
    (n: ℕ) {F: E × ℝ→ G} (hF: Qab ℝ n F) (a b: ℝ) :
    Qab ℝ n (fun y=> ∫ t in a..b,F (y,t)) :=by
  induction n generalizing G with
  | zero=>
    apply contDiff_zero.mpr
    exact QeQ
      (show Qac (QbN (fun y t=>F (y,t))) from hF.continuous) a b
  | succ n ih=>
    let D: E × ℝ→ E →L[ℝ] G:=fun p=>
      (fderiv ℝ F p).comp (QbM ℝ E ℝ)
    have hD: Qab ℝ n D:=(hF.fderiv_right (by simp)).clm_comp QaY
    have hder (x: E) :=iG (hF.of_le (by exact_mod_cast Nat.succ_pos n)) a b x
    rw [show ((n+1: ℕ) : Qae ℕ∞) = (n: Qae ℕ∞)+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(hder x).differentiableAt, ?_, ?_⟩
    · simp
    · have heq: fderiv ℝ (fun y=> ∫ t in a..b,F (y,t)) =
          fun y=> ∫ t in a..b,D (y,t) :=by
        funext y
        exact (hder y).fderiv
      rw [heq]
      exact ih hD
lemma lI
    {E: Type} {G: Type*} [QaO E] [QaP ℝ E] [Qcu ℝ E]
    [QaO G] [QaP ℝ G] [Qdh G]
    {F: E × ℝ→ G} (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (a b: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun y=> ∫ t in a..b,F (y,t)) :=by
  rw [contDiff_infty]
  intro n
  exact lH n (hF.of_le (by exact_mod_cast (le_top: (n: ℕ∞) ≤ ⊤))) a b
open scoped FourierTransform Convolution
open scoped ComplexConjugate
end PkT
end
end
end OAI
namespace OAI
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace PkT
abbrev dA:=Qaa × Qaa × Qaa
abbrev pA: Measure (Qaa × Qaa) :=
  AddCircle.haarAddCircle.prod Qaf
abbrev fA: Measure dA:=AddCircle.haarAddCircle.prod pA
def kA (m: ℤ) (A: Qaa × Qaa→ ℂ) (x: dA) : ℂ:=
  A x.2 * Qal m x.1
def jD (φ: Qaa→ Qaa) (n: ℤ) (x: dA) : dA:=
  (x.1+n • φ x.2.1,x.2)
lemma lV (φ: Qaa→ Qaa) (n m: ℤ)
    (A: Qaa × Qaa→ ℂ) (x: dA) :
    kA m A (jD φ n x) = Qal n (m • φ x.2.1) * kA m A x:=by
  change A x.2 * Qal m (x.1+n • φ x.2.1) =
    Qal n (m • φ x.2.1)*(A x.2*Qal m x.1)
  simp only [QdE,smul_add,AddCircle.toCircle_add,Circle.coe_mul,smul_smul]
  rw [QaT n m]
  ring
lemma eC {m: ℤ} {A: Qaa × Qaa→ ℂ}
    (hA: Qac A) : Qac (kA m A) :=
  (hA.comp Qbi).mul ((Qal m).continuous.comp QaA)
lemma nJ (m k: ℤ) :
    (∫ θ: Qaa,Qay ℂ (Qal m θ)*Qal k θ
      ∂Qaf) = if m= k then 1 else 0:=by
  have hh:=(orthonormal_iff_ite.mp (orthonormal_fourier (T:=(1:ℝ)))) m k
  rw [ContinuousMap.inner_toLp] at hh
  simpa only [RCLike.inner_apply,QaT] using hh
lemma tP {A B: Qaa × Qaa→ ℂ}
    (hA: Qac A) (hB: Qac B) (m k: ℤ) :
    (∫ x: dA,Qay ℂ (kA m A x)*kA k B x ∂fA) =
      if m= k then ∫ ua,Qay ℂ (A ua)*B ua ∂pA else 0:=by
  have hi: Integrable (fun x: dA=>
      Qay ℂ (kA m A x)*kA k B x) fA:=
    ((Complex.continuous_conj.comp (eC hA)).mul
      (eC hB)).integrable_of_hasCompactSupport (Qap _)
  rw [MeasureTheory.integral_prod_symm _ hi]
  have he (ua: Qaa × Qaa) :
      (∫ θ: Qaa,Qay ℂ (kA m A (θ,ua))*kA k B (θ,ua)
        ∂Qaf) =
      (Qay ℂ (A ua)*B ua)*(if m= k then 1 else 0) :=by
    simp only [kA,QbO]
    have hr (θ: Qaa) :
        Qay ℂ (A ua)*Qay ℂ (Qal m θ)*(B ua*Qal k θ) =
        (Qay ℂ (A ua)*B ua)*(Qay ℂ (Qal m θ)*Qal k θ) :=by ring
    simp_rw [hr]
    rw [integral_const_mul,nJ]
  simp_rw [he]
  split_ifs <;> simp
lemma eY (z: ℂ) : Qay ℂ z*z= (‖z‖^2: ℝ) :=by
  simp only [Complex.conj_mul',Complex.ofReal_pow]
lemma ra {A: Qaa × Qaa→ ℂ}
    (hA: Qac A) {φ: Qaa→ Qaa} (hφ: Qac φ)
    (m n: ℤ) :
    (∫ x: dA,Qay ℂ (kA m A x)*
      kA m A (jD φ n x) ∂fA) =
    ∫ ua: Qaa × Qaa,
      Qal n (m • φ ua.1)*(‖A ua‖^2: ℝ) ∂pA:=by
  let B: Qaa × Qaa→ ℂ:=
    fun ua=>Qal n (m • φ ua.1)*A ua
  have hB: Qac B:=((Qal n).continuous.comp
    ((hφ.comp QaA).const_smul m)).mul hA
  have he: ∀ x,kA m A (jD φ n x) = kA m B x:=by
    intro x
    rw [lV]
    dsimp [kA,B]
    ring
  simp_rw [he]
  rw [tP hA hB,if_pos rfl]
  apply integral_congr_ae
  filter_upwards [] with ua
  dsimp only [B]
  rw [show Qay ℂ (A ua)*(Qal n (m • φ ua.1)*A ua) =
    Qal n (m • φ ua.1)*(Qay ℂ (A ua)*A ua) by ring,eY]
def qA (φ: Qaa→ Qaa) (m: ℤ)
    (A: Qaa × Qaa→ ℂ) : Measure Qaa:=
  Measure.map (fun ua: Qaa × Qaa=>m • φ ua.1)
    (pA.withDensity (fun ua=>Qau (‖A ua‖^2)))
lemma iX {φ: Qaa→ Qaa} (hφ: Qac φ)
    {A: Qaa × Qaa→ ℂ} (hA: Qac A) (m n: ℤ) :
    (∫ z,Qal n z ∂qA φ m A) =
      ∫ x: dA,Qay ℂ (kA m A x)*
        kA m A (jD φ n x) ∂fA:=by
  rw [ra hA hφ]
  unfold qA
  erw [integral_map ((hφ.measurable.comp QaV).const_smul m).aemeasurable
    (Qal n).continuous.aestronglyMeasurable]
  erw [QdW
    (hA.norm.pow 2).measurable.ennreal_ofReal (by filter_upwards [] with ua; finiteness)]
  apply integral_congr_ae
  filter_upwards [] with ua
  simp only [Pi.pow_apply,Qbs,Pi.smul_apply]
  rw [QbP (Qaw _),Complex.real_smul,QaT]
lemma sG {f: Qaa→ ℂ} (hf: Qac f) :
    ∑' j: ℤ, ‖Qax f j‖^2=
      ∫ θ: Qaa, ‖f θ‖^2 ∂Qaf:=by
  let F: C(Qaa,ℂ) := ⟨f,hf⟩
  have hh:=tsum_sq_fourierCoeff (ContinuousMap.toLp 2 Qaf ℂ F)
  simp_rw [fourierCoeff_toLp] at hh
  erw [hh]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜:= ℂ) (p:=2) Qaf F] with θ hθ
  rw [hθ]
  rfl
lemma bZ {f: Qaa→ ℂ} (hf: Qac f)
    (S: Finset ℤ) (χ: ℤ→ ℂ) :
    (∫ θ: Qaa,
      ‖f θ-∑ j ∈ S,χ j*Qax f j*Qal j θ‖^2 ∂Qaf) =
    ∑' j: ℤ, ‖(1-(if j ∈ S then χ j else 0))*Qax f j‖^2:=by
  classical
  let g: Qaa→ ℂ:=fun θ=>
    f θ-∑ j ∈ S,χ j*Qax f j*Qal j θ
  have hg: Qac g:=hf.sub (QaE _
    (fun j _hj=>continuous_const.mul (Qal j).continuous))
  rw [← sG hg]
  congr 1
  funext j
  congr 1
  have hcoeff: Qax g j=
      Qax f j - (if j ∈ S then χ j else 0)*Qax f j:=by
    change (∫ θ: Qaa,Qal (-j) θ*(f θ-
      ∑ k ∈ S,χ k*Qax f k*Qal k θ) ∂Qaf) =
      (∫ θ: Qaa,Qal (-j) θ*f θ ∂Qaf) -
        (if j ∈ S then χ j else 0)*Qax f j
    simp only [QbG,QcJ]
    have hif: Integrable (fun θ: Qaa=>Qal (-j) θ*f θ)
        Qaf:=
      ((Qal (-j)).continuous.mul hf).integrable_of_hasCompactSupport
        (Qap _)
    have his: Integrable (fun θ: Qaa=> ∑ k ∈ S,
        Qal (-j) θ*(χ k*Qax f k*Qal k θ)) Qaf:=
      (QaE _ (fun k _=>(Qal (-j)).continuous.mul
        (continuous_const.mul (Qal k).continuous))).integrable_of_hasCompactSupport
          (Qap _)
    rw [integral_sub hif his]
    rw [integral_finsetSum]
    · congr 1
      have he (k: ℤ) :
          (∫ θ: Qaa,Qal (-j) θ*(χ k*Qax f k*Qal k θ)
            ∂Qaf) = (χ k*Qax f k)*(if j= k then 1 else 0) :=by
        simp_rw [show ∀ θ: Qaa,
          Qal (-j) θ*(χ k*Qax f k*Qal k θ) =
          (χ k*Qax f k)*(Qay ℂ (Qal j θ)*Qal k θ) by
            intro θ; rw [fourier_neg]; ring]
        rw [integral_const_mul,nJ]
      simp_rw [he]
      by_cases hj: j ∈ S
      · rw [if_pos hj,Qcc j]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · exact fun hh=>(hh hj).elim
      · rw [if_neg hj,zero_mul]
        apply Finset.sum_eq_zero
        intro k hk
        have hh: j ≠ k:=by intro he; subst k; exact hj hk
        simp [hh]
    · intro k _
      exact ((Qal (-j)).continuous.mul (continuous_const.mul
        (Qal k).continuous)).integrable_of_hasCompactSupport
          (Qap _)
  rw [hcoeff]
  ring_nf
lemma lS {c: ℂ} {χ w: ℝ}
    (hχ: 0≤ χ∧ χ≤ 1) (hw: w ≠ 0→ χ= 1) :
    ‖(1-(χ:ℂ))*c‖^2≤ |‖c‖^2-w| :=by
  by_cases hc: χ= 1
  · simp only [hc,QcK,Qcw,zero_mul,norm_zero,zero_pow (by decide: 2 ≠ 0)]
    exact QaJ _
  have hw0: w= 0:=by_contra fun hh=>hc (hw hh)
  have hnorm: ‖(1-(χ:ℂ))‖ ≤ 1:=by
    rw [← QcK,← Complex.ofReal_sub,QbQ,Qav]
    rw [QaB (by linarith)]
    linarith [hχ.1,hχ.2]
  rw [hw0,QaQ,QaB (Qaw _),QaC,QbH]
  have hs: ‖(1-(χ:ℂ))‖^2≤ 1:=by nlinarith [QaL (1-(χ:ℂ))]
  nlinarith [Qaw ‖c‖]
lemma vR {f: Qaa→ ℂ} (hf: Qac f)
    (S: Finset ℤ) (χ W: ℤ→ ℝ) (hχ: ∀ j,0≤ χ j∧ χ j≤ 1)
    (hW: ∀ j,W j ≠ 0→ j ∈ S∧ χ j= 1)
    (hE: QaM (fun j=> |‖Qax f j‖^2-W j|)) :
    (∫ θ: Qaa,
      ‖f θ-∑ j ∈ S, (χ j:ℂ)*Qax f j*Qal j θ‖^2
        ∂Qaf) ≤ ∑' j: ℤ, |‖Qax f j‖^2-W j| :=by
  classical
  rw [bZ hf]
  have hb (j: ℤ) :
      ‖(1-(if j ∈ S then (χ j:ℂ) else 0))*Qax f j‖^2≤
        |‖Qax f j‖^2-W j| :=by
    by_cases hj: j ∈ S
    · rw [if_pos hj]
      exact lS (hχ j) (fun hw=>(hW j hw).2)
    · rw [if_neg hj]
      have hw: W j= 0:=by_contra fun hh=>hj (hW j hh).1
      simp only [QaQ,QaZ,hw]
      exact Qbx _
  exact Summable.tsum_le_tsum hb (Qes (fun _=>Qaw _) hb hE) hE
lemma jX {Ω ι: Type*} [Qas Ω] [Countable ι]
    {μ: Measure Ω} {E: ι→ Ω→ ℝ} (hE: ∀ j,Integrable (E j) μ)
    (h0: ∀ j a,0≤ E j a) (hp: ∀ᵐ a ∂μ,QaM (fun j=>E j a))
    (hs: QaM (fun j=> ∫ a,E j a ∂μ)) :
    Integrable (fun a=> ∑' j,E j a) μ:=by
  refine ⟨(AEMeasurable.tsum (fun j=>(hE j).aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Qbe (fun a=>tsum_nonneg (fun j=>h0 j a)))]
  calc
    (∫⁻ a,Qau (∑' j,E j a) ∂μ) =
        ∫⁻ a, ∑' j,Qau (E j a) ∂μ:=by
      apply lintegral_congr_ae
      filter_upwards [hp] with a ha
      exact ENNReal.ofReal_tsum_of_nonneg (fun j=>h0 j a) ha
    _= ∑' j, ∫⁻ a,Qau (E j a) ∂μ:=
      lintegral_tsum (fun j=>(hE j).aemeasurable.ennreal_ofReal)
    _= ∑' j,Qau (∫ a,E j a ∂μ) :=by
      congr 1; funext j
      exact (ofReal_integral_eq_lintegral_ofReal (hE j)
        (Qbe (h0 j))).symm
    _= Qau (∑' j, ∫ a,E j a ∂μ) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j=>integral_nonneg (h0 j)) hs).symm
    _ < ∞ :=Qet
lemma nK {Ω: Type*} [Qas Ω]
    {μ: Measure Ω} {f: Ω→ Qaa→ ℂ} (hf: ∀ a,Qac (f a))
    (S: Finset ℤ) (χ W: ℤ→ Ω→ ℝ)
    (hχ: ∀ j a,0≤ χ j a∧ χ j a≤ 1)
    (hW: ∀ j a,W j a ≠ 0→ j ∈ S∧ χ j a= 1)
    (hE: ∀ j,Integrable (fun a=> |‖Qax (f a) j‖^2-W j a|) μ)
    (hp: ∀ᵐ a ∂μ,QaM (fun j=> |‖Qax (f a) j‖^2-W j a|))
    (hs: QaM (fun j=> ∫ a, |‖Qax (f a) j‖^2-W j a| ∂μ)) :
    (∫ a, ∫ θ: Qaa,
      ‖f a θ-∑ j ∈ S, (χ j a:ℂ)*Qax (f a) j*Qal j θ‖^2
        ∂Qaf ∂μ) ≤
      ∑' j: ℤ, ∫ a, |‖Qax (f a) j‖^2-W j a| ∂μ:=by
  have hsum:=jX hE (fun _ _=>QaJ _) hp hs
  have hs' : QaM (fun j=> ∫ a, ‖|‖Qax (f a) j‖^2-W j a|‖ ∂μ) :=by
    simpa only [Qav,abs_abs] using hs
  rw [integral_tsum_of_summable_integral_norm hE hs']
  apply integral_mono_of_nonneg (Qbe (fun _=>integral_nonneg (fun _=>Qaw _))) hsum
  filter_upwards [hp] with a ha
  exact vR (hf a) S (fun j=>χ j a) (fun j=>W j a)
    (fun j=>hχ j a) (fun j=>hW j a) ha
end PkT
namespace PkT
def kX: dA ≃ dA where
  toFun x:=(x.2.1,x.2.2,x.1)
  invFun x:=(x.2.2,x.1,x.2.1)
  left_inv _:=rfl
  right_inv _:=rfl
def iK (H: Qaa→ Qaa) : dA ≃ dA where
  toFun x:=(x.1+H x.2.1,x.2)
  invFun x:=(x.1-H x.2.1,x.2)
  left_inv x:=by simp
  right_inv x:=by simp
def aB (H: Qaa→ Qaa) : dA ≃ dA:=
  (iK (fun u=> -H u)).trans kX
def mV (σ: Qaa→ Qaa) : dA ≃ dA:=
  iK σ
def qM (H σ: Qaa→ Qaa) : dA ≃ dA where
  toFun x:=(x.1+H (x.2.1+σ x.2.2)-H x.2.1,x.2.1+σ x.2.2,x.2.2)
  invFun x:=(x.1-H x.2.1+H (x.2.1-σ x.2.2),x.2.1-σ x.2.2,x.2.2)
  left_inv x:=by
    simp only [add_sub_cancel_right]
    ext <;> simp [Qcd,QcL,Qdi,QbR]
  right_inv x:=by
    simp only [QcM]
    ext <;> simp [Qcd,QcL,Qdi,QbR]
lemma fb (H σ: Qaa→ Qaa) (x: dA) :
    aB H (qM H σ ((aB H).symm x)) = mV σ x:=by
  simp only [aB,qM,mV,iK,kX,
    QdX,Equiv.symm_trans_apply]
  ext <;> simp [Qcd,QcL,Qdi,QbR]
lemma vQ:
    MeasurePreserving kX fA fA:=by
  exact (measurePreserving_prodAssoc Qaf Qaf
    Qaf).comp Measure.measurePreserving_swap
lemma kO {Ω: Type*} [Qas Ω]
    (μ: Measure Ω) [SFinite μ] {g: Ω→ Qaa} (hg: Qai g) :
    MeasurePreserving (fun p: Ω × Qaa=>(p.1,p.2+g p.1))
      (μ.prod Qaf) (μ.prod Qaf) :=by
  exact (MeasurePreserving.id μ).skew_product (measurable_snd.add (hg.comp QaV))
    (Qbe (fun x=>(measurePreserving_add_right Qaf (g x)).map_eq))
lemma iH {H: Qaa→ Qaa} (hH: Qai H) :
    MeasurePreserving (iK H) fA fA:=by
  exact Measure.measurePreserving_swap.comp
    ((kO (AddCircle.haarAddCircle.prod Qaf)
      (hH.comp QaV)).comp Measure.measurePreserving_swap)
lemma iC {H: Qaa→ Qaa} (hH: Qai H) :
    MeasurePreserving (aB H) fA fA:=
  vQ.comp (iH hH.neg)
lemma gI {H: Qaa→ Qaa} (hH: Qai H) :
    Qai (aB H).symm:=by
  change Qai (fun x: dA=>(x.2.2-(-H x.1),x.1,x.2.1))
  exact (measurable_snd.snd.sub (hH.comp QaV).neg).prodMk
    (measurable_fst.prodMk measurable_snd.fst)
lemma vK {H: Qaa→ Qaa} (hH: Qai H) :
    MeasurePreserving (aB H).symm fA fA:=by
  let e: dA ≃ᵐ dA:=
    { toEquiv:=aB H
      measurable_toFun:=(iC hH).measurable
      measurable_invFun:=gI hH }
  exact MeasurePreserving.symm e (iC hH)
lemma cZ (H σ: Qaa→ Qaa) :
    (qM H σ: dA→ dA) =
      (aB H).symm ∘ mV σ ∘ aB H:=by
  funext x
  have hh:=fb H σ (aB H x)
  simpa only [Qeu,Qbs] using
    congrArg (aB H).symm hh
lemma wR {H σ: Qaa→ Qaa}
    (hH: Qai H) (hσ: Qai σ) :
    MeasurePreserving (qM H σ) fA fA:=by
  rw [cZ]
  exact (vK hH).comp
    ((iH hσ).comp (iC hH))
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace PkT
def oF: sP ≃ᵐ dA:=
  (MeasurableEquiv.piFinSuccAbove (fun _: Fin 3=>Qaa) 0).trans
    ((MeasurableEquiv.refl Qaa).prodCongr
      (MeasurableEquiv.piFinTwo (fun _: Fin 2=>Qaa)))
lemma gb (x: sP) : oF x= (x 0,x 1,x 2) :=rfl
lemma sN (x: dA) : oF.symm x= ![x.1,x.2.1,x.2.2] :=by
  ext i
  fin_cases i <;> rfl
lemma dJ: MeasurePreserving oF μ fA:=by
  exact ((MeasurePreserving.id Qaf).prod
    (measurePreserving_piFinTwo (fun _: Fin 2=>Qaf))).comp
      (measurePreserving_piFinSuccAbove (fun _: Fin 3=>Qaf) 0)
def kB (h s: Qaa→ Qaa) : Equiv.Perm sP:=
  (oF.toEquiv.trans (qM h s)).trans oF.symm.toEquiv
lemma mS (h s: Qaa→ Qaa) (x: sP) :
    kB h s x= ![x 0+h (x 1+s (x 2))-h (x 1),x 1+s (x 2),x 2] :=by
  rw [kB,QdX,QdX]
  rw [show oF.toEquiv x= (x 0,x 1,x 2) from rfl]
  exact sN _
lemma eN (h s: Qaa→ Qaa) (x: sP) :
    (kB h s).symm x= ![x 0-h (x 1)+h (x 1-s (x 2)),x 1-s (x 2),x 2] :=by
  change oF.symm ((qM h s).symm (oF x)) = _
  rw [gb,sN]
  rfl
lemma uP {h s: Qaa→ Qaa}
    (hh: Qai h) (hs: Qai s) : MeasurePreserving (kB h s) μ μ:=by
  exact (MeasurePreserving.symm oF dJ).comp
    ((wR hh hs).comp dJ)
def qH (h s: ℝ→ ℝ) (x: Cover) : Cover:=
  ![x 0+h (x 1+s (x 2))-h (x 1),x 1+s (x 2),x 2]
def oD (h s: ℝ→ ℝ) (x: Cover) : Cover:=
  ![x 0-h (x 1)+h (x 1-s (x 2)),x 1-s (x 2),x 2]
lemma dZ {h s: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) h)
    (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) s) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (qH h s) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((Qbj ℝ ℝ 0).add (hh.comp ((Qbj ℝ ℝ 1).add (hs.comp (Qbj ℝ ℝ 2))))).sub
      (hh.comp (Qbj ℝ ℝ 1))
  · exact (Qbj ℝ ℝ 1).add (hs.comp (Qbj ℝ ℝ 2))
  · exact Qbj ℝ ℝ 2
lemma nS {h s: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) h)
    (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) s) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (oD h s) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((Qbj ℝ ℝ 0).sub (hh.comp (Qbj ℝ ℝ 1))).add
      (hh.comp ((Qbj ℝ ℝ 1).sub (hs.comp (Qbj ℝ ℝ 2))))
  · exact (Qbj ℝ ℝ 1).sub (hs.comp (Qbj ℝ ℝ 2))
  · exact Qbj ℝ ℝ 2
lemma yZ {h s: Qaa→ Qaa} {H S: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) H)
    (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) S)
    (hH: ∀ x: ℝ,h (x: Qaa) = (H x: Qaa))
    (hS: ∀ x: ℝ,s (x: Qaa) = (S x: Qaa)) :
    Smooth (kB h s) :=by
  intro x
  refine ⟨Set.univ,QdF,Set.mem_univ x,qH H S,
    (dZ hh hs).contDiffOn,?_⟩
  intro y _
  rw [mS]
  ext i
  fin_cases i <;> simp only [project,qH,hS,← QbS,hH,← Qce] <;> rfl
lemma nV {h s: Qaa→ Qaa} {H S: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) H)
    (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) S)
    (hH: ∀ x: ℝ,h (x: Qaa) = (H x: Qaa))
    (hS: ∀ x: ℝ,s (x: Qaa) = (S x: Qaa)) :
    Smooth (kB h s).symm:=by
  intro x
  refine ⟨Set.univ,QdF,Set.mem_univ x,oD H S,
    (nS hh hs).contDiffOn,?_⟩
  intro y _
  rw [eN]
  ext i
  fin_cases i <;> simp only [project,oD,hS,← Qce,hH,← QbS] <;> rfl
end PkT
noncomputable section
open MeasureTheory Set Function
open scoped Topology
namespace PkT
lemma oE {v: ℝ→ ℝ}
    (hv: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) v) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=> ∫ t in 0..x,v t) :=by
  rw [contDiff_infty_iff_deriv]
  refine ⟨QeR hv.continuous,?_⟩
  have hd: Qad (fun x=> ∫ t in 0..x,v t) = v:=by
    funext x
    exact (QeS (hv.continuous.intervalIntegrable 0 x)
      hv.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuous.continuousAt).deriv
  rw [hd]
  exact hv
lemma gW {v: ℝ→ ℝ} (hv: Qbk v 1)
    (hc: Qac v) (x: ℝ) :
    (∫ t in 0..x+1,v t) = (∫ t in 0..x,v t)+(∫ t in 0..1,v t) :=by
  simpa only [Qba] using hv.intervalIntegral_add_eq_add 0 x (fun a b=>hc.intervalIntegrable a b)
lemma lX {v: ℝ→ ℝ} (hv: Qbk v 1)
    (hc: Qac v) {k: ℤ} (hk: (∫ t in 0..1,v t) = k) :
    Qbk (fun x=>(↑(∫ t in 0..x,v t):Qaa)) 1:=by
  intro x
  dsimp only
  rw [gW hv hc,hk,QbS]
  have hk0: ((k:ℝ):Qaa) = 0:=by
    rw [show (k:ℝ) = k • (1:ℝ) by simp,Qdj,AddCircle.coe_period,smul_zero]
  rw [hk0,Qcf]
lemma wL {X: Type*} [Qcx X] {f: ℝ→ X}
    (hf: Qbk f 1) (hc: Qac f) : Qac hf.lift:=by
  exact hc.quotient_lift _
def eL {v: ℝ→ ℝ} (hv: Qbk v 1)
    (hc: Qac v) {k: ℤ} (hk: (∫ t in 0..1,v t) = k) : Qaa→ Qaa:=
  (lX hv hc hk).lift
lemma qR {v: ℝ→ ℝ} (hv: Qbk v 1)
    (hc: Qac v) {k: ℤ} (hk: (∫ t in 0..1,v t) = k) (x: ℝ) :
    eL hv hc hk (x:Qaa) = (↑(∫ t in 0..x,v t):Qaa) :=rfl
lemma oK {v: ℝ→ ℝ} (hv: Qbk v 1)
    (hc: Qac v) {k: ℤ} (hk: (∫ t in 0..1,v t) = k) :
    Qac (eL hv hc hk) :=by
  exact wL _ ((Qev 1).comp
    (QeR hc).continuous)
def tK {s: ℝ→ ℝ} (hs: Qbk s 1) : Qaa→ Qaa:=
  fun z=>(hs.lift z: Qaa)
lemma fL {s: ℝ→ ℝ} (hs: Qbk s 1) (x: ℝ) :
    tK hs (x:Qaa) = (s x:Qaa) :=rfl
lemma mX {s: ℝ→ ℝ} (hs: Qbk s 1) (hc: Qac s) :
    Qac (tK hs) :=by
  exact (Qev 1).comp (wL hs hc)
lemma xR {v s: ℝ→ ℝ}
    (hv: Qbk v 1) (hs: Qbk s 1)
    (hvc: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) v)
    (hsc: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) s)
    {k: ℤ} (hk: (∫ t in 0..1,v t) = k) :
    let T:=kB (eL hv hvc.continuous hk) (tK hs)
    Smooth T∧ Smooth T.symm∧ MeasurePreserving T μ μ:=by
  exact ⟨yZ (oE hvc) hsc
      (qR hv hvc.continuous hk) (fL hs),
    nV (oE hvc) hsc
      (qR hv hvc.continuous hk) (fL hs),
    uP (oK hv hvc.continuous hk).measurable
      (mX hs hsc.continuous).measurable⟩
end PkT
noncomputable section
open MeasureTheory Set Function
open scoped Topology
namespace PkT
lemma vb (A: ℝ) {N: ℕ} (hN: 0 < N) :
    ∃ d: ℝ, ∃ k: ℤ, |d| ≤ (N:ℝ)⁻¹∧ (N:ℝ)*(A+d) = k:=by
  let k: ℤ:= ⌊(N:ℝ)*A⌋
  let d: ℝ:=((k:ℝ)-(N:ℝ)*A)/(N:ℝ)
  have hn: (0:ℝ) < N:=by exact_mod_cast hN
  refine ⟨d,k,?_,?_⟩
  · have hk1: (k:ℝ) ≤ (N:ℝ)*A:=Int.floor_le _
    have hk2: (N:ℝ)*A-1≤ (k:ℝ) :=(Int.sub_one_lt_floor _).le
    dsimp [d]
    rw [Qbl,QaD hn,QcN (sub_nonpos.mpr hk1),← one_div]
    exact Qdk (by linarith) hn.le
  · dsimp [d]
    field_simp
    ring
lemma vO {v: ℝ→ ℝ}
    (hv: Qbk v 1) (hc: Qac v) (N: ℕ) (d: ℝ) {k: ℤ}
    (hk: (N:ℝ)*((∫ t in 0..1,v t)+d) = k) :
    Qbk (fun x=>(N:ℝ)*(v x+d)) 1∧
    (∫ t in 0..1, (N:ℝ)*(v t+d)) = k:=by
  constructor
  · intro x
    dsimp only
    rw [hv x]
  · rw [Qcg,
      QdY (hc.intervalIntegrable _ _) Qcv]
    simpa using hk
lemma eZ {J: ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (N: ℕ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x=>(N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J x) :=by fun_prop
end PkT
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PkT
lemma fZ
    {P E G: Type*} [QaO P] [QaP ℝ P]
    [QaO E] [QaP ℝ E]
    [QaO G] [QaP ℝ G]
    {F: P × E→ G} {n: ℕ} (hF: Qab ℝ n F) (p: P) (x: E) :
    QaG ℝ n (fun y=>F (p,y)) x=
      (QaG ℝ n F (p,x)).compContinuousLinearMap
        (fun _=>Qew ℝ P E) :=by
  have hh: Qab ℝ n (fun q: P × E=>F ((p,0)+q)) :=
    hF.comp (contDiff_const.add Qbm)
  have he:=(Qew ℝ P E).iteratedFDeriv_comp_right hh x (le_refl (n:Qae ℕ∞))
  simpa only [Qbw,ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk,Qcf,Qba,iteratedFDeriv_comp_add_left] using he
lemma dP
    {P E G: Type*} [QaO P] [QaP ℝ P]
    [QaO E] [QaP ℝ E]
    [QaO G] [QaP ℝ G]
    {F: P × E→ G} {n: ℕ} (hF: Qab ℝ n F) :
    Qac (fun q: P × E=>QaG ℝ n (fun y=>F (q.1,y)) q.2) :=by
  simp_rw [fZ hF]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _: Fin n=>Qew ℝ P E)).continuous.comp
      hF.continuous_iteratedFDeriv'
lemma eJ
    {P E G: Type*} [QaO P] [QaP ℝ P] [ProperSpace P]
    [QaO E] [QaP ℝ E]
    [QaO G] [QaP ℝ G]
    {F: P × E→ G} (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (p: P) {K: Set E} (hK: Qaz K) (n: ℕ) :
    QcO (fun a x=>QaG ℝ n (fun y=>F (a,y)) x)
      (fun x=>QaG ℝ n (fun y=>F (p,y)) x) (𝓝 p) K:=by
  have hc:=dP (hF.of_le
    (by exact_mod_cast (le_top: (n:ℕ∞) ≤ ⊤)))
  have hu:=((isCompact_closedBall p 1).prod hK).uniformContinuousOn_of_continuous hc.continuousOn
  have ht:=UniformContinuousOn.tendstoUniformlyOn
    (F:=fun a x=>QaG ℝ n (fun y=>F (a,y)) x)
    hu (by simp: p ∈ Metric.closedBall p (1:ℝ))
  simpa only [nhdsWithin_eq_nhds.mpr (Qer p (by norm_num: (0:ℝ)<1))] using ht
end PkT
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PkT
def oB (v J: ℝ→ ℝ) (r: ℝ) (p: ℝ × ℝ) (x: Cover) : Cover:=
  let s:=r*p.1*(1+p.1*J (x 2))
  ![x 0+r*(1+p.1*J (x 2))*(∫ t in (0:ℝ)..1,v (x 1+t*s)+p.2),
    x 1+s,x 2]
lemma vP {v J: ℝ→ ℝ}
    (hv: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) v)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (r: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun q: (ℝ × ℝ) × Cover=>oB v J r q.1 q.2) :=by
  have hc: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun q: ((ℝ × ℝ) × Cover) × ℝ=>
        v (q.1.2 1+q.2*(r*q.1.1.1*(1+q.1.1.1*J (q.1.2 2))))+q.1.1.2) :=by
    fun_prop
  have hi:=lI hc 0 1
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun q: (ℝ × ℝ) × Cover=>
      q.2 0+r*(1+q.1.1*J (q.2 2))*(∫ t in (0:ℝ)..1,
        v (q.2 1+t*(r*q.1.1*(1+q.1.1*J (q.2 2))))+q.1.2))
    exact (by fun_prop: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun q: (ℝ × ℝ) × Cover=>q.2 0)).add
      ((by fun_prop: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun q: (ℝ × ℝ) × Cover=>r*(1+q.1.1*J (q.2 2)))).mul hi)
  · change Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun q: (ℝ × ℝ) × Cover=>
      q.2 1+r*q.1.1*(1+q.1.1*J (q.2 2)))
    fun_prop
  · change Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun q: (ℝ × ℝ) × Cover=>q.2 2)
    fun_prop
lemma oS (v J: ℝ→ ℝ) (r: ℝ) :
    oB v J r (0,0) = fun x: Cover=> ![x 0+r*v (x 1),x 1,x 2] :=by
  funext x
  simp [oB]
lemma mI {v J: ℝ→ ℝ} (hv: Qac v)
    {N: ℕ} (hN: 0 < N) (d r u a: ℝ) :
    (∫ t in 0..u+r*((N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a), (N:ℝ)*(v t+d))
      -(∫ t in 0..u, (N:ℝ)*(v t+d)) =
    r*(1+(N:ℝ)⁻¹*J a)*(∫ t in (0:ℝ)..1,
      v (u+t*(r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)))+d) :=by
  have hn: (N:ℝ) ≠ 0:=by exact_mod_cast hN.ne'
  have hi: ∀ a b: ℝ,Qch (fun t=>(N:ℝ)*(v t+d)) volume a b:=
    fun a b=>(continuous_const.mul (hv.add Qbv)).intervalIntegrable a b
  rw [← QdG (hi 0 u) (hi u _),add_sub_cancel_left]
  rw [Qcg]
  have hs: r*((N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) = r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a) :=by ring
  rw [hs]
  have he:=intervalIntegral.smul_integral_comp_add_mul (fun t=>v t+d)
    (a:=(0:ℝ)) (b:=1) (r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)) u
  simp only [QaK,mul_zero,Qcf,QaN] at he
  rw [← he]
  have hf: (fun t=>v (u+t*(r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)))+d) =
      (fun t=>v (u+r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)*t)+d) :=by
    funext t
    rw [QaT t]
  rw [hf]
  field_simp
lemma wO {v J: ℝ→ ℝ} (hv: Qac v)
    {N: ℕ} (hN: 0 < N) (d: ℝ) :
    qH (fun u=> ∫ t in 0..u, (N:ℝ)*(v t+d))
      (fun a=>(N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) = oB v J 1 ((N:ℝ)⁻¹,d) ∧
    oD (fun u=> ∫ t in 0..u, (N:ℝ)*(v t+d))
      (fun a=>(N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) = oB v J (-1) ((N:ℝ)⁻¹,d) :=by
  have h1 (u a: ℝ) :=mI (J:=J) hv hN d 1 u a
  have h2 (u a: ℝ) :=mI (J:=J) hv hN d (-1) u a
  constructor
  · funext x i
    fin_cases i
    · dsimp [qH,oB]
      simp only [QaZ] at h1 ⊢
      linarith [h1 (x 1) (x 2)]
    · dsimp [qH,oB]
      ring
    · rfl
  · funext x i
    fin_cases i
    · dsimp [oD,oB]
      simp only [neg_one_mul,← Qcd] at h2 ⊢
      linarith [h2 (x 1) (x 2)]
    · dsimp [oD,oB]
      ring
    · rfl
lemma dH {d: ℕ→ ℝ}
    (hd: ∀ N: ℕ,0 < N→ |d N| ≤ (N:ℝ)⁻¹) :
    Tendsto (fun N: ℕ=>((N:ℝ)⁻¹,d N)) atTop (𝓝 (0,0)) :=by
  have hn: Tendsto (fun N: ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0) :=tendsto_inv_atTop_zero.comp Qex
  have hnd: Tendsto d atTop (𝓝 0) :=by
    apply squeeze_zero_norm' ?_ hn
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact hd N hN
  exact hn.prodMk_nhds hnd
lemma gZ {v J: ℝ→ ℝ}
    (hv: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) v)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    {d: ℕ→ ℝ} (hd: ∀ N: ℕ,0 < N→ |d N| ≤ (N:ℝ)⁻¹)
    (r: ℝ) {K: Set Cover} (hK: Qaz K) (n: ℕ) :
    QcO
      (fun (N: ℕ) x=>QaG ℝ n (oB v J r ((N:ℝ)⁻¹,d N)) x)
      (fun x=>QaG ℝ n (fun y: Cover=> ![y 0+r*v (y 1),y 1,y 2]) x)
      atTop K:=by
  have ht:=eJ (vP hv hJ r) (0,0) hK n
  simp only [oS] at ht
  intro U hU
  exact (dH hd).eventually (ht U hU)
end PkT
end
end
end
end
end
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter Topology
open scoped Topology Manifold
namespace PkT
lemma xO {E: Type*} [QaO E] [QaP ℝ E]
    [Qcu ℝ E] {K U: Set E} (hK: Qaz K) (hU: Qao U) (hKU: K ⊆ U) :
    ∃ f: E→ ℝ,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) f∧ Qaj f∧
      Qak f ⊆ U∧ (∀ x,0≤ f x∧ f x≤ 1) ∧
      ∀ x ∈ K,f=ᶠ[𝓝 x] 1:=by
  obtain ⟨O,hO,hKO,hOc⟩ :=exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V,hV,hKV,hVU⟩ :=hK.exists_isOpen_closure_subset
    ((hU.inter hO).mem_nhdsSet.mpr (subset_inter hKU hKO))
  have hcV: Qaz (closure V) :=hOc.of_isClosed_subset QcP
    (fun x hx=>QdZ (hVU hx).2)
  obtain ⟨W,hW,hKW,hWV⟩ :=hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨f,hf,hfr,hfs,hf1⟩ :=exists_contMDiff_support_eq_eq_one_iff
    (I:= 𝓘(ℝ,E)) (n:=(⊤ : ℕ∞)) hV QcP hWV
  refine ⟨f,hf.contDiff,?_,?_,?_,?_⟩
  · simpa only [Qaj,Qak,hfs] using hcV
  · rw [Qak,hfs]
    intro x hx
    exact (hVU hx).1
  · intro x
    exact hfr (mem_range_self x)
  · intro x hx
    filter_upwards [hW.mem_nhds (hKW hx)] with y hy
    exact (hf1 y).mp (QdZ hy)
def zF (f: ℝ × ℝ→ ℝ) (p: ℝ × ℝ) : ℝ:=
  ∑ᶠ k: ℤ,f (p.1,p.2+k)
lemma jT (f: ℝ × ℝ→ ℝ) (s: ℝ) :
    Periodic (fun a=>zF f (s,a)) 1:=by
  intro a
  have hh:=finsum_comp_equiv (Equiv.addRight (1: ℤ)) (f:=fun k: ℤ=>f (s,a+k))
  simpa [zF,QbR,Qdi,QcL] using hh
lemma iI {f: ℝ × ℝ→ ℝ}
    (hc: Qaj f) (p: ℝ × ℝ) :
    ∃ S: Finset ℤ, ∀ᶠ q in 𝓝 p,support (fun k: ℤ=>f (q.1,q.2+k)) ⊆ (S: Set ℤ) :=by
  obtain ⟨R,hR⟩ :=hc.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ :=Qcy (R+|p.2|+1)
  refine ⟨Qci (-(N:ℤ)) N,?_⟩
  filter_upwards [continuous_snd.tendsto p (Qea p.2 (by norm_num: (0:ℝ)<1))] with q hq
  intro k hk
  have hq' : |q.2| < |p.2|+1:=by
    have hh:=QcQ (q.2-p.2) p.2
    have hi: |q.2-p.2| < 1:=hq
    simpa only [QcM] using hh.trans_lt (by linarith: |q.2-p.2|+|p.2| < |p.2|+1)
  have hk' : |q.2+(k:ℝ)| ≤ R:=
    (norm_snd_le (q.1,q.2+(k:ℝ))).trans (hR _ (Qaq f hk))
  have hz: |(k:ℝ)| < (N:ℝ) :=calc
    |(k:ℝ)| = |(q.2+k)-q.2| :=by congr 1; ring
    _≤ |q.2+k|+|q.2| :=abs_sub _ _
    _ < (N:ℝ) :=by linarith
  rw [Finset.mem_coe,Qcz]
  exact_mod_cast (abs_le.mp hz.le)
lemma kT {f: ℝ × ℝ→ ℝ}
    (hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) f) (hc: Qaj f) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (zF f) :=by
  classical
  rw [Qdl]
  intro p
  obtain ⟨S,hS⟩ :=iI hc p
  have hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun q: ℝ × ℝ=> ∑ k ∈ S,f (q.1,q.2+k)) :=
    QcA (fun _ _=>hf.comp (contDiff_fst.prodMk (contDiff_snd.add QaY)))
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hS] with q hq
  exact Qey _ hq
def iB (p: ℝ × ℝ) : ℝ × Qaa:=(p.1,(p.2: Qaa))
lemma iD: Qac iB:=
  continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp Qbi)
lemma fJ: Surjective iB:=by
  rintro ⟨s,a⟩
  obtain ⟨b,hb⟩ :=QuotientAddGroup.mk_surjective a
  exact ⟨(s,b),Prod.ext rfl hb⟩
lemma oJ: IsOpenMap iB:=by
  exact IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe
lemma dF: IsQuotientMap iB:=
  oJ.isQuotientMap iD fJ
def xA (f: ℝ × Qaa→ ℝ) : Prop:=
  Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (f ∘ iB)
lemma xA.continuous {f: ℝ × Qaa→ ℝ} (hf: xA f) :
    Qac f:=dF.continuous_iff.mpr (ContDiff.continuous hf)
def uD (f: ℝ × ℝ→ ℝ) (p: ℝ × Qaa) : ℝ:=
  Real.smoothTransition ((jT f p.1).lift p.2)
@[simp] lemma sa (f: ℝ × ℝ→ ℝ) (s a: ℝ) :
    uD f (s,(a: Qaa)) =
      Real.smoothTransition (zF f (s,a)) :=rfl
lemma fY {f: ℝ × ℝ→ ℝ}
    (hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) f) (hc: Qaj f) :
    xA (uD f) :=
  Real.smoothTransition.contDiff.comp (kT hf hc)
lemma nX (f: ℝ × ℝ→ ℝ) (p: ℝ × Qaa) :
    0≤ uD f p∧ uD f p≤ 1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma oV {f: ℝ × ℝ→ ℝ} (hc: Qaj f) (p: ℝ × ℝ) :
    HasFiniteSupport (fun k: ℤ=>f (p.1,p.2+k)) :=by
  obtain ⟨S,hS⟩ :=iI hc p
  exact S.finite_toSet.subset (hS.self_of_nhds)
lemma yR {f: ℝ × ℝ→ ℝ} (hc: Qaj f)
    (hf: ∀ p,0≤ f p) {p: ℝ × ℝ} (hp: f p= 1) :
    uD f (iB p) = 1:=by
  apply Real.smoothTransition.one_of_one_le
  change 1≤ ∑ᶠ k: ℤ,f (p.1,p.2+k)
  have hfin: (support (fun k: ℤ=>f (p.1,p.2+k))).Finite:=
    oV hc p
  rw [finsum_eq_sum _ hfin]
  have hz: (0:ℤ) ∈ hfin.toFinset:=by simp [mem_support,hp]
  simpa [hp] using Finset.single_le_sum (fun (k: ℤ) _=>hf (p.1,p.2+k)) hz
lemma wQ {f: ℝ × ℝ→ ℝ} :
    support (uD f) ⊆ iB '' support f:=by
  intro p hp
  obtain ⟨q,rfl⟩ :=fJ p
  have hh: zF f q ≠ 0:=by
    intro hz
    exact hp (by simp [iB,sa,hz])
  obtain ⟨k,hk⟩ : ∃ k: ℤ,f (q.1,q.2+k) ≠ 0:=by
    by_contra h
    push Not at h
    exact hh (by simp [zF,h])
  refine ⟨(q.1,q.2+k),hk,?_⟩
  dsimp [iB]
  congr 1
  simp
lemma uI {f: ℝ × ℝ→ ℝ} (hc: Qaj f) :
    Qak (uD f) ⊆ iB '' Qak f:=by
  apply Qbn
  · exact wQ.trans (image_mono QdZ)
  · exact (hc.image iD).isClosed
lemma xQ {f: ℝ × ℝ→ ℝ} (hc: Qaj f) :
    Qaj (uD f) :=
  (hc.image iD).of_isClosed_subset QcP
    (uI hc)
lemma iW {f: ℝ × ℝ→ ℝ} (hc: Qaj f)
    (hf: ∀ p,0≤ f p) {p: ℝ × ℝ} (hp: f=ᶠ[𝓝 p] 1) :
    uD f=ᶠ[𝓝 (iB p)] 1:=by
  obtain ⟨V,hV,hVo,hpV⟩ :=mem_nhds_iff.mp hp
  apply Filter.mem_of_superset
    ((oJ _ hVo).mem_nhds (mem_image_of_mem _ hpV))
  rintro _ ⟨q,hq,rfl⟩
  exact yR hc hf (hV hq)
lemma gY {K: Set (ℝ × Qaa)} (hK: Qaz K) :
    ∃ L: Set (ℝ × ℝ),Qaz L∧ iB '' L= K:=by
  obtain ⟨R,hR⟩ :=(hK.image QaA).isBounded.exists_norm_le
  let B: Set (ℝ × ℝ) :=Icc (-R) R ×ˢ Icc 0 1
  let L:=B ∩ iB ⁻¹' K
  refine ⟨L,(isCompact_Icc.prod isCompact_Icc).inter_right
    (hK.isClosed.preimage iD),?_⟩
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  · intro p hp
    obtain ⟨a,ha,hae⟩ :=AddCircle.eq_coe_Ico p.2
    have hs: p.1 ∈ Icc (-R) R:=abs_le.mp (hR _ (mem_image_of_mem _ hp))
    refine ⟨(p.1,a),⟨⟨hs,⟨ha.1,ha.2.le⟩⟩,?_⟩,?_⟩
    · simpa [iB,hae] using hp
    · exact Prod.ext rfl hae
theorem jW {K U: Set (ℝ × Qaa)}
    (hK: Qaz K) (hU: Qao U) (hKU: K ⊆ U) :
    ∃ χ: ℝ × Qaa→ ℝ,xA χ∧ Qaj χ∧
      Qak χ ⊆ U∧ (∀ p,0≤ χ p∧ χ p≤ 1) ∧
      ∀ p ∈ K,χ=ᶠ[𝓝 p] 1:=by
  obtain ⟨L,hL,hLK⟩ :=gY hK
  obtain ⟨f,hf,hfc,hfs,hfr,hf1⟩ :=xO hL
    (hU.preimage iD)
    (fun p hp=>hKU (hLK ▸ mem_image_of_mem iB hp))
  refine ⟨uD f,fY hf hfc,
    xQ hfc,?_,nX f,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ :=uI hfc hp
    exact hfs hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩ :=hLK.symm ▸ hp
    exact iW hfc (fun q=>(hfr q).1) (hf1 q hq)
theorem vH {ι: Type*} [Finite ι]
    (K U: ι→ Set (ℝ × Qaa))
    (hK: ∀ i,Qaz (K i)) (hU: ∀ i,Qao (U i))
    (hKU: ∀ i,K i ⊆ U i) (hdisj: QaH (Qar on K)) :
    ∃ χ: ι→ ℝ × Qaa→ ℝ,
      (∀ i,xA (χ i) ∧ Qaj (χ i) ∧ Qak (χ i) ⊆ U i∧
        (∀ p,0≤ χ i p∧ χ i p≤ 1) ∧ ∀ p ∈ K i,χ i=ᶠ[𝓝 p] 1) ∧
      QaH (fun i j=>Qar (Qak (χ i)) (Qak (χ j))) :=by
  have hd: QaH (fun i j=>Qar (𝓝ˢ (K i)) (𝓝ˢ (K j))) :=
    fun i j hij=>disjoint_nhdsSet_nhdsSet (hK i).isClosed (hK j).isClosed (hdisj hij)
  obtain ⟨O,hO,hOd⟩ :=hd.exists_mem_filter_of_disjoint
  have hv i: K i ⊆ interior (O i) ∩ U i:=
    subset_inter (subset_interior_iff_mem_nhdsSet.mpr (hO i)) (hKU i)
  choose χ hχ using fun i=>jW (hK i)
    (isOpen_interior.inter (hU i)) (hv i)
  refine ⟨χ,fun i=> ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1.trans inter_subset_right,
    (hχ i).2.2.2⟩,?_⟩
  intro i j hij
  exact (hOd hij).mono ((hχ i).2.2.1.trans (inter_subset_left.trans Qbo))
    ((hχ j).2.2.1.trans (inter_subset_left.trans Qbo))
lemma vI {χ: ℝ × Qaa→ ℝ}
    (hc: Qaj χ) (hzero: ∀ a,χ (0,a) = 0) (n: ℕ) (hn: 0 < n) :
    ∃ S: Finset ℤ, (0:ℤ) ∉ S∧ ∀ j ∉ S, ∀ a,χ ((j:ℝ)/n,a) = 0:=by
  classical
  obtain ⟨R,hR⟩ :=(hc.image QaA).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ :=Qcy ((n:ℝ)*R)
  refine ⟨(Qci (-(N:ℤ)) N).erase 0,Finset.notMem_erase _ _,?_⟩
  intro j hj a
  by_contra ha
  have hj0: j ≠ 0:=by intro hz; subst j; simp [hzero] at ha
  have hb: |(j:ℝ)/(n:ℝ)| ≤ R:=
    hR _ (mem_image_of_mem Qby (Qaq χ ha))
  have hn' : (0:ℝ) < n:=by exact_mod_cast hn
  rw [Qbl,QaD hn'] at hb
  have hjN: |(j:ℝ)| < N:=((QbT hn').mp hb).trans_lt (by nlinarith)
  apply hj
  rw [Finset.mem_erase,Qcz]
  exact ⟨hj0,by exact_mod_cast (abs_le.mp hjN.le)⟩
end PkT
end
end
section
noncomputable section
open Set Function Filter Topology
open scoped Topology BigOperators
namespace PkT
def wE (χ: ℝ × Qaa→ ℝ) (p: ℝ × Qaa) : ℝ:=
  ∑ᶠ k: ℤ,χ (p.1+k,p.2)
lemma eP (χ: ℝ × Qaa→ ℝ) (a: Qaa) :
    Periodic (fun u=>wE χ (u,a)) 1:=by
  intro u
  have hh:=finsum_comp_equiv (Equiv.addRight (1: ℤ)) (f:=fun k: ℤ=>χ (u+k,a))
  simpa [wE,QbR,Qdi,QcL] using hh
lemma xL {χ: ℝ × Qaa→ ℝ}
    (hc: Qaj χ) (p: ℝ × ℝ) :
    ∃ S: Finset ℤ, ∀ᶠ q in 𝓝 p,
      support (fun k: ℤ=>χ (q.1+k,(q.2:Qaa))) ⊆ (S: Set ℤ) :=by
  obtain ⟨R,hR⟩ :=(hc.image QaA).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ :=Qcy (R+|p.1|+1)
  refine ⟨Qci (-(N:ℤ)) N,?_⟩
  filter_upwards [continuous_fst.tendsto p (Qea p.1 (by norm_num: (0:ℝ)<1))] with q hq
  intro k hk
  have hq' : |q.1| < |p.1|+1:=by
    have hh:=QcQ (q.1-p.1) p.1
    have hi: |q.1-p.1| < 1:=hq
    simpa only [QcM] using hh.trans_lt (by linarith: |q.1-p.1|+|p.1| < |p.1|+1)
  have hk' : |q.1+(k:ℝ)| ≤ R:=hR _ (mem_image_of_mem _ (Qaq χ hk))
  have hz: |(k:ℝ)| < (N:ℝ) :=calc
    |(k:ℝ)| = |(q.1+k)-q.1| :=by congr 1; ring
    _≤ |q.1+k|+|q.1| :=abs_sub _ _
    _ < (N:ℝ) :=by linarith
  rw [Finset.mem_coe,Qcz]
  exact_mod_cast (abs_le.mp hz.le)
lemma gJ {χ: ℝ × Qaa→ ℝ}
    (hχ: xA χ) (hc: Qaj χ) :
    xA (wE χ) :=by
  classical
  rw [xA,Qdl]
  intro p
  obtain ⟨S,hS⟩ :=xL hc p
  have hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun q: ℝ × ℝ=> ∑ k ∈ S,χ (q.1+k,(q.2:Qaa))) :=
    QcA (fun _ _=>hχ.comp ((contDiff_fst.add QaY).prodMk QcB))
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hS] with q hq
  exact Qey _ hq
def oC (χ: ℝ × Qaa→ ℝ) (p: Qaa × Qaa) : ℝ:=
  (eP χ p.2).lift p.1
lemma lT {χ: ℝ × Qaa→ ℝ}
    (hχ: xA χ) (hc: Qaj χ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>oC χ ((p.1:Qaa),(p.2:Qaa))) :=
  gJ hχ hc
lemma rF {χ: ℝ × Qaa→ ℝ}
    (hχ: xA χ) (hc: Qaj χ) :
    Qac (oC χ) :=by
  have hq: IsQuotientMap (fun p: ℝ × Qaa=>((p.1:Qaa),p.2)) :=
    (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id).isQuotientMap
      (QuotientAddGroup.continuous_mk.prodMap QaR)
      (QuotientAddGroup.mk_surjective.prodMap surjective_id)
  apply hq.continuous_iff.mpr
  exact (gJ hχ hc).continuous
lemma oU {χ: ℝ × Qaa→ ℝ} {o: ℝ}
    (hs: support χ ⊆ Ioo o (o+1) ×ˢ univ) {u: ℝ} (hu: u ∈ Ioc o (o+1))
    (a: Qaa) : wE χ (u,a) = χ (u,a) :=by
  classical
  unfold wE
  have hz: ∀ k: ℤ,k ≠ 0→ χ (u+k,a) = 0:=by
    intro k hk
    apply notMem_support.mp
    intro hh
    have h:=(hs hh).1
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · have hk'' : (k:ℝ) ≤ -1:=by exact_mod_cast (show k≤ -1 by omega)
      linarith [h.1,hu.2]
    · have hk'' : (1:ℝ) ≤ k:=by exact_mod_cast (show 1≤ k by omega)
      linarith [h.2,hu.1]
  rw [finsum_eq_single _ 0 (fun k hk=>hz k hk)]
  simp
lemma tN {χ: ℝ × Qaa→ ℝ} {o: ℝ}
    (hs: support χ ⊆ Ioo o (o+1) ×ˢ univ) {u: ℝ} (hu: u ∈ Ioc o (o+1))
    (a: Qaa) : oC χ ((u:Qaa),a) = χ (u,a) :=
  oU hs hu a
end PkT
end
end
section
noncomputable section
open Set Function Filter Topology
open scoped Topology
namespace PkT
lemma nI {E: Type*} [QaO E] [QaP ℝ E]
    {f: ℝ × Qaa→ E}
    (hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (f ∘ iB)) :
    (∀ a,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>f (x,a))) ∧
    Qac f∧ Qac (fun p: ℝ × Qaa=>Qad (fun x=>f (x,p.2)) p.1) :=by
  have ht a: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>f (x,a)) :=by
    obtain ⟨b,rfl⟩ :=QuotientAddGroup.mk_surjective a
    exact hf.comp (contDiff_id.prodMk QaY)
  refine ⟨ht,dF.continuous_iff.mpr hf.continuous,?_⟩
  apply dF.continuous_iff.mpr
  have he (p: ℝ × ℝ) : Qad (fun x: ℝ=>f (x,(p.2:Qaa))) p.1=
      fderiv ℝ (f ∘ iB) p (1,0) :=by
    have hd: HasFDerivAt (f ∘ iB) (fderiv ℝ (f ∘ iB) p) p:=
      (hf.differentiable (by simp) p).hasFDerivAt
    have hh:=hd.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    simpa only [Qbw,iB,id_eq] using hh.deriv
  change Qac (fun p: ℝ × ℝ=>Qad (fun x: ℝ=>f (x,(p.2:Qaa))) p.1)
  simp_rw [he]
  exact (hf.continuous_fderiv (by simp)).clm_apply Qbv
end PkT
end
end
end OAI
namespace OAI
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology
open Set Function Filter
open scoped Topology NNReal
open MeasureTheory Filter Set
open MeasureTheory Set Function
open scoped Topology ENNReal
open scoped Topology BigOperators
open MeasureTheory Set Filter
open scoped Topology FourierTransform
open MeasureTheory Set Filter Asymptotics
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace PkT
def aG (f: ℝ→ ℝ) (x: ℝ) : ℝ:= ∑ᶠ k: ℤ,f (x + k)
lemma yL (f: ℝ→ ℝ) : Periodic (aG f) 1:=by
  intro x
  have hh:=finsum_comp_equiv (Equiv.addRight (1: ℤ)) (f:=fun k: ℤ=>f (x + k))
  simpa [aG,QbR,Qdi,QcL] using hh
lemma wI {f: ℝ→ ℝ}
    (hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) f) (hc: Qaj f) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (aG f) :=by
  classical
  rw [Qdl]
  intro x
  obtain ⟨R,hR⟩ :=hc.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ :=Qcy (R + |x| + 1)
  let s: Finset ℤ:=Qci (-(N: ℤ)) N
  have hs: ∀ᶠ y in 𝓝 x,support (fun k: ℤ=>f (y+k)) ⊆ (s: Set ℤ) :=by
    filter_upwards [Qea x (by norm_num: (0: ℝ) < 1)] with y hy
    intro k hk
    have hy' : |y| < |x| + 1:=by
      have:=QcQ (y-x) x
      have hy'' : |y-x| < 1:=hy
      simpa only [QcM] using this.trans_lt (by linarith: |y-x|+|x| < |x|+1)
    have hk' : |y+(k: ℝ)| ≤ R:=by
      simpa only [Qav] using hR (y+k) (Qaq f hk)
    have hz: |(k: ℝ)| < (N: ℝ) :=calc
      |(k: ℝ)| = |(y+k)-y| :=by congr 1; ring
      _≤ |y+k| + |y| :=abs_sub _ _
      _ < ↑N:=by linarith
    have hh: -(N: ℝ) ≤ (k: ℝ) ∧ (k: ℝ) ≤ ↑N:=(abs_le.mp hz.le)
    show k ∈ Qci (-(N: ℤ)) N
    rw [Qcz]
    exact_mod_cast hh
  have hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun y=> ∑ k ∈ s,f (y+k)) :=
    QcA fun k _=>hf.comp (contDiff_id.add QaY)
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hs] with y hy
  exact Qey _ hy
lemma sF {f: ℝ→ ℝ} (hs: support f ⊆ Ioo (0: ℝ) 1)
    {x: ℝ} (hx: x ∈ Icc (0: ℝ) 1) : aG f x= f x:=by
  unfold aG
  convert finsum_eq_single (fun k: ℤ=>f (x+k)) 0 ?_ using 1
  · simp
  · intro k hk
    by_contra hn
    have hh:=hs (show x+(k: ℝ) ∈ support f from hn)
    have h1: (-1: ℝ) < (k: ℝ) :=by linarith [hx.2,hh.1]
    have h2: (k: ℝ) < (1: ℝ) :=by linarith [hx.1,hh.2]
    have h1' : (-1: ℤ) < k:=by exact_mod_cast h1
    have h2' : k < (1: ℤ) :=by exact_mod_cast h2
    omega
lemma ta {f: ℝ→ ℝ} (hs: support f ⊆ Ioo (0: ℝ) 1) (x: ℝ) :
    aG f x= f (Int.fract x) :=by
  have hh:=(yL f).sub_zsmul_eq (x:=x) ⌊x⌋
  have he: aG f (Int.fract x) = aG f x:=by
    simpa only [Int.fract,QcR,QaN] using hh
  rw [← he]
  exact sF hs ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
structure zB (δ: ℝ) where
  ξ: ℝ→ ℝ
  ψ: ℝ→ ℝ
  ud: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ξ
  zI: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ
  qd: Qaj ξ
  tG: Qaj ψ
  rd: Qak ξ ⊆ Ioo (0: ℝ) 1
  cK: Qak ψ ⊆ Ioo δ (1-δ)
  fe: ∀ a ∈ Icc δ (1-δ),ξ a= 1
  ψ_one: ∀ a ∈ Icc (2*δ) (1-2*δ),ψ a= 1
  vd: ∀ a,0≤ ψ a
  wd: ∀ a,ψ a≤ 1
def pd (δ: ℝ) (hδ: 0 < δ) (hδ' : δ < 1/8) : zB δ:=by
  let ξ: ContDiffBump (1/2: ℝ) :=
    ⟨1/2-δ,1/2-3*δ/4,by linarith,by linarith⟩
  let ψ: ContDiffBump (1/2: ℝ) :=
    ⟨1/2-2*δ,1/2-3*δ/2,by linarith,by linarith⟩
  refine ⟨ξ,ψ,ξ.contDiff,ψ.contDiff,ξ.hasCompactSupport,ψ.hasCompactSupport,
    ?_, ?_, ?_, ?_,fun _=>ψ.nonneg,fun _=>ψ.le_one⟩
  · intro a ha
    rw [ξ.tsupport_eq] at ha
    change |a-1/2| ≤ 1/2-3*δ/4 at ha
    have hh:=abs_le.mp ha
    constructor <;> linarith
  · intro a ha
    rw [ψ.tsupport_eq] at ha
    change |a-1/2| ≤ 1/2-3*δ/2 at ha
    have hh:=abs_le.mp ha
    constructor <;> linarith
  · intro a ha
    apply ξ.one_of_mem_closedBall
    change |a-1/2| ≤ 1/2-δ
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2]
  · intro a ha
    apply ψ.one_of_mem_closedBall
    change |a-1/2| ≤ 1/2-2*δ
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2]
def wP {δ: ℝ} (c: zB δ) : ℝ→ ℝ:=aG c.ψ
lemma wc {δ: ℝ} (c: zB δ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (wP c) :=
  wI c.zI c.tG
lemma uc {δ: ℝ} (c: zB δ) (hδ: 0 < δ)
    {a: ℝ} (ha: a ∈ Icc (0: ℝ) 1) : wP c a= c.ψ a:=by
  apply sF _ ha
  intro x hx
  have hh:=c.cK (Qaq _ hx)
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
lemma xc {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (a: ℝ) :
    0≤ wP c a∧ wP c a≤ 1:=by
  have hs: support c.ψ ⊆ Ioo (0: ℝ) 1:=fun x hx=>by
    have hh:=c.cK (Qaq _ hx)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  rw [wP,ta hs]
  exact ⟨c.vd _,c.wd _⟩
lemma hY {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) :
    1-4*δ≤ ∫ a in Ioo (0: ℝ) 1,c.ψ a^2:=by
  have hs: Qaj (fun a: ℝ=>c.ψ a^2) :=
    c.tG.comp_left (g:=fun t: ℝ=>t^2) (by norm_num)
  have hi: Integrable (fun a: ℝ=>c.ψ a^2) :=
    (c.zI.continuous.pow 2).integrable_of_hasCompactSupport hs
  calc
    1-4*δ= ∫ a in Icc (2*δ) (1-2*δ), (1: ℝ) :=by
      simp only [integral_const,Measure.restrict_apply_univ,QaK,QaN,
        Measure.real,Real.volume_Icc,QbP (by linarith: 0≤ 1-2*δ-2*δ)]
      ring
    _= ∫ a in Icc (2*δ) (1-2*δ),c.ψ a^2:=by
      apply setIntegral_congr_fun Qdm
      intro a ha
      change 1= c.ψ a^2
      rw [c.ψ_one a ha,one_pow]
    _≤ ∫ a in Ioo (0: ℝ) 1,c.ψ a^2:=by
      apply setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _=>Qaw _)
      exact Eventually.of_forall fun a ha=> ⟨by linarith [ha.1],by linarith [ha.2]⟩
lemma zZ {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) :
    (∫ a in Ioo (0: ℝ) 1, (1-c.ψ a^2)) ≤ 4*δ:=by
  have hs: Qaj (fun a: ℝ=>c.ψ a^2) :=
    c.tG.comp_left (g:=fun t: ℝ=>t^2) (by norm_num)
  have hψ: Integrable (fun a: ℝ=>c.ψ a^2) :=
    (c.zI.continuous.pow 2).integrable_of_hasCompactSupport hs
  have hunit: IntegrableOn (fun _: ℝ=>(1: ℝ)) (Ioo (0: ℝ) 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_sub hunit hψ.integrableOn]
  have he: (∫ a in Ioo (0: ℝ) 1, (1: ℝ)) = 1:=by simp
  rw [he]
  linarith [hY c hδ hδ']
end PkT
namespace PkT
open Set Function MeasureTheory
open scoped Topology
def cB {δ: ℝ} (c: zB δ) (L β: ℝ) : ℝ→ ℝ:=
  aG (fun a=>c.ξ a*(L*a+β))
lemma fE {δ: ℝ} (c: zB δ) (L β: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (cB c L β) :=
  wI (c.ud.mul (contDiff_const.mul Qbm |>.add QaY))
    c.qd.mul_right
lemma eH {δ: ℝ} (c: zB δ) (L β: ℝ) :
    Periodic (cB c L β) 1:=yL _
lemma tF {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (L β: ℝ)
    {a: ℝ} (ha: a ∈ Icc δ (1-δ)) : cB c L β a= L*a+β:=by
  unfold cB
  rw [sF (fun x hx=>c.rd (Qaq _ (left_ne_zero_of_mul hx)))
    (show a ∈ Icc (0:ℝ) 1 from ⟨by linarith [ha.1],by linarith [ha.2]⟩),c.fe a ha,QaZ]
lemma fN {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (L β: ℝ)
    {a: ℝ} (ha: a ∈ Ioo δ (1-δ)) : Qad (cB c L β) a= L:=by
  have he: cB c L β=ᶠ[𝓝 a] (fun x=>L*x+β) :=by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    exact tF c hδ L β ⟨hb.1.le,hb.2.le⟩
  rw [he.deriv_eq]
  simp
def fH {δ: ℝ} (c: zB δ) (L β: ℝ) : Qaa→ ℝ:=
  (eH c L β).lift
lemma jU {δ: ℝ} (c: zB δ) (L β a: ℝ) :
    fH c L β (a: Qaa) = cB c L β a:=rfl
lemma wH {δ: ℝ} (c: zB δ) (L β: ℝ) :
    Qac (fH c L β) :=
by
  apply Qeb
  exact (fE c L β).continuous
def wA {δ: ℝ} (c: zB δ) : Qaa→ ℝ:=
  (yL c.ψ).lift
lemma oI {δ: ℝ} (c: zB δ) (a: ℝ) :
    wA c (a: Qaa) = wP c a:=rfl
lemma nC {δ: ℝ} (c: zB δ) :
    Qac (wA c) :=
by
  apply Qeb
  exact (wc c).continuous
lemma zE {δ: ℝ} (c: zB δ) (hδ: 0 < δ)
    (a: Qaa) : 0≤ wA c a∧ wA c a≤ 1:=by
  induction a using Quotient.inductionOn with
  | h a=>exact xc c hδ a
lemma gL {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) :
    (∫ a, (1-wA c a^2) ∂Qaf) ≤ 4*δ:=by
  have he:=Qez 1 0 (fun a=>(1-wA c a^2))
  simp only [Qba,QcS,ENNReal.ofReal_one,one_smul] at he
  rw [← he]
  change (∫ a in Ioc (0:ℝ) 1, (1-wP c a^2)) ≤ 4*δ
  have hi: (∫ a in Ioc (0:ℝ) 1, (1-wP c a^2)) =
      ∫ a in Ioo (0:ℝ) 1, (1-c.ψ a^2) :=by
    rw [integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro a ha
    dsimp only
    rw [uc c hδ ⟨ha.1.le,ha.2.le⟩]
  rw [hi]
  exact zZ c hδ hδ'
end PkT
end
end
end OAI
namespace OAI
noncomputable section
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
namespace PkT
lemma mT (f: 𝓢(ℝ,ℂ)) {b: ℂ} (hb: 0 < b.re) :
    (∫ x: ℝ,f x * Qah (-Qag * b * x ^ 2)) =
      (1 / b ^ (1 / 2: ℂ)) * (∫ ξ: ℝ, (𝓕⁻ f) ξ *
        Qah (-Qag / b * ξ ^ 2)) :=by
  have hi: Integrable (fun x: ℝ=>Qah (-Qag * b * x ^ 2)) :=by
    have hb' : 0 < ((Qag: ℂ) * b).re:=by
      simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,QaQ] using Qbp Real.pi_pos hb
    simpa only [neg_mul,mul_zero,zero_mul,Qcf] using
      integrable_cexp_quadratic hb' 0 0
  have h:=VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ ℝ) (μ:=volume) (ν:=volume) Real.continuous_fourierChar continuous_inner (𝓕⁻ f).integrable hi
  have hinv: (𝓕 ((𝓕⁻ f: 𝓢(ℝ,ℂ)) : ℝ→ ℂ)) = (f: ℝ→ ℂ) :=by
    rw [← SchwartzMap.fourier_coe,FourierTransform.fourier_fourierInv_eq]
  have h' : (∫ x: ℝ,f x * Qah (-Qag * b * x ^ 2)) =
      ∫ x: ℝ, (𝓕⁻ f) x * (𝓕 fun y: ℝ=>Qah (-Qag * b * y ^ 2)) x:=by
    rw [flip_innerₗ] at h
    change (∫ x: ℝ, (𝓕 ((𝓕⁻ f: 𝓢(ℝ,ℂ)) : ℝ→ ℂ)) x •
      Qah (-Qag * b * x ^ 2)) = _ at h
    simpa only [hinv,QaK] using! h
  rw [h',fourier_gaussian_pi hb, ← integral_const_mul]
  congr 1
  ext x
  ring
lemma iL {b: ℂ} (hb: 0≤ b.re) (x: ℝ) :
    ‖Qah (-(Qag: ℂ) * b * x ^ 2)‖ ≤ 1:=by
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  have he: (-(Qag: ℂ) * b * (x: ℂ) ^ 2).re= -Qag * b.re * x ^ 2:=by
    simp [mul_re,mul_im,pow_two]
  rw [he]
  have:=Qbq (Qbq Real.pi_pos.le hb) (Qaw x)
  linarith
lemma nT (f: 𝓢(ℝ,ℂ)) {b: ℂ}
    (hb: 0≤ b.re) (hbslit: b ∈ Complex.slitPlane) :
    (∫ x: ℝ,f x * Qah (-Qag * b * x ^ 2)) =
      (1 / b ^ (1 / 2: ℂ)) * (∫ ξ: ℝ, (𝓕⁻ f) ξ *
        Qah (-Qag / b * ξ ^ 2)) :=by
  have hb0: b ≠ 0:=Complex.slitPlane_ne_zero hbslit
  have hparam: Tendsto (fun ε: ℝ=>b + (ε: ℂ)) (𝓝[>] 0) (𝓝 b) :=by
    have hcast: Tendsto (fun ε: ℝ=>(ε: ℂ)) (𝓝[>] 0) (𝓝 (0: ℂ)) :=
      (Complex.continuous_ofReal.tendsto (0: ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [Qcf] using hcast.const_add b
  have heps: ∀ᶠ ε: ℝ in 𝓝[>] 0,0 < ε:=self_mem_nhdsWithin
  have hre: ∀ᶠ ε: ℝ in 𝓝[>] 0,0 < (b + (ε: ℂ)).re:=by
    filter_upwards [heps] with ε hε
    simp only [add_re,ofReal_re]
    linarith
  have hleft: Tendsto (fun ε: ℝ=> ∫ x: ℝ,
      f x * Qah (-Qag * (b + (ε: ℂ)) * x ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ x: ℝ,f x * Qah (-Qag * b * x ^ 2))) :=by
    refine tendsto_integral_filter_of_dominated_convergence (fun x=> ‖f x‖)
      ?_ ?_ f.integrable.norm ?_
    · exact Eventually.of_forall (fun ε=>by apply QdH; fun_prop)
    · filter_upwards [hre] with ε hε
      filter_upwards [] with x
      rw [QaC]
      exact (QaF (iL hε.le x)
        (QaL (f x))).trans_eq (QaN _)
    · filter_upwards [] with x
      exact tendsto_const_nhds.mul (((hparam.const_mul _).mul_const _).cexp)
  have hintegral: Tendsto (fun ε: ℝ=> ∫ x: ℝ,
      (𝓕⁻ f) x * Qah (-Qag / (b + (ε: ℂ)) * x ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ x: ℝ, (𝓕⁻ f) x * Qah (-Qag / b * x ^ 2))) :=by
    refine tendsto_integral_filter_of_dominated_convergence (fun x=> ‖(𝓕⁻ f) x‖)
      ?_ ?_ (𝓕⁻ f).integrable.norm ?_
    · exact Eventually.of_forall (fun ε=>by apply QdH; fun_prop)
    · filter_upwards [hre] with ε hε
      filter_upwards [] with x
      rw [QaC,div_eq_mul_inv]
      have hb' : 0≤ (b + (ε: ℂ))⁻¹.re:=by
        rw [Complex.inv_re]
        exact Qdn hε.le (Complex.normSq_nonneg _)
      exact (QaF (iL hb' x)
        (QaL ((𝓕⁻ f) x))).trans_eq (QaN _)
    · filter_upwards [] with x
      exact tendsto_const_nhds.mul (((tendsto_const_nhds.div hparam hb0).mul_const _).cexp)
  have hpow: Tendsto (fun ε: ℝ=>1 / (b + (ε: ℂ)) ^ (1 / 2: ℂ))
      (𝓝[>] 0) (𝓝 (1 / b ^ (1 / 2: ℂ))) :=by
    apply tendsto_const_nhds.div
    · exact (continuousAt_cpow_const hbslit).tendsto.comp hparam
    · exact cpow_ne_zero_iff.mpr (Or.inl hb0)
  have hr:=hpow.mul hintegral
  have hright:=hr.congr' (hre.mono (fun ε hε=>(mT f hε).symm))
  exact tendsto_nhds_unique hleft hright
lemma cd {t: ℝ} (ht: 0 < t) {z: ℂ} (hz: z ≠ 0) (w: ℂ) :
    ((t: ℂ) * z) ^ w= (t: ℂ) ^ w * z ^ w:=by
  rw [Qec (Qcj (ofReal_ne_zero.mpr ht.ne') hz),
    Qec (ofReal_ne_zero.mpr ht.ne'),
    Qec hz,Complex.log_ofReal_mul ht hz,
    ← Complex.ofReal_log ht.le,add_mul,Qed]
lemma wb {t: ℝ} (ht: 0 < t) :
    (Qat t: ℂ) / ((t: ℂ) * (-I)) ^ (1 / 2: ℂ) =
      Qah ((Qag: ℂ) / 4 * I) :=by
  have hs: (Qat t: ℂ) = (t: ℂ) ^ (1 / 2: ℂ) :=by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ht.le]
    norm_num
  rw [cd ht (neg_ne_zero.mpr I_ne_zero),hs,div_mul_eq_div_div,
    div_self (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ht.ne'))),
    Qec (neg_ne_zero.mpr I_ne_zero),Complex.log_neg_I,
    one_div, ← Complex.exp_neg]
  congr 1
  ring
lemma aa (f: 𝓢(ℝ,ℂ)) : (∫ x: ℝ, (𝓕⁻ f) x) = f 0:=by
  have he: (𝓕 ((𝓕⁻ f: 𝓢(ℝ,ℂ)) : ℝ→ ℂ)) 0= f 0:=by
    rw [← SchwartzMap.fourier_coe,FourierTransform.fourier_fourierInv_eq]
  simpa [Real.fourier_eq] using he
lemma yQ (f: 𝓢(ℝ,ℂ)) {t: ℝ} (ht: 0 < t) :
    (Qat t: ℂ) * (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ))) =
      Qah ((Qag: ℂ) / 4 * I) *
        (∫ ξ: ℝ, (𝓕⁻ f) ξ * Qah (I * (-Qag / t * ξ^2: ℝ))) :=by
  have hb: 0≤ ((t: ℂ) * (-I)).re:=by simp
  have hslit: (t: ℂ) * (-I) ∈ Complex.slitPlane:=by
    rw [Complex.mem_slitPlane_iff]
    right
    simpa using ht.ne'
  have he:=nT f hb hslit
  have hleft: ∀ x: ℝ,Qah (-(Qag: ℂ) * ((t: ℂ) * (-I)) * x^2) =
      Qah (I * (Qag * t * x^2: ℝ)) :=by
    intro x
    congr 1
    push_cast
    ring
  have hright: ∀ x: ℝ,Qah (-(Qag: ℂ) / ((t: ℂ) * (-I)) * x^2) =
      Qah (I * (-Qag / t * x^2: ℝ)) :=by
    intro x
    congr 1
    push_cast
    field_simp
    simp [I_sq]
    ring
  simp only [hleft,hright] at he
  rw [he, ← QbU, ← div_eq_mul_one_div,wb ht]
lemma oT (f: 𝓢(ℝ,ℂ)) {t: ℝ} (ht: 0 < t) :
    ‖(Qat t: ℂ) * (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ))) -
      Qah ((Qag: ℂ) / 4 * I) * f 0‖ ≤
        (Qag / t) * (∫ ξ: ℝ,ξ^2 * ‖(𝓕⁻ f) ξ‖) :=by
  rw [yQ f ht, ← QbG,QaC]
  have hnorm: ‖Qah ((Qag: ℂ) / 4 * I)‖ = 1:=by
    rw [Complex.norm_exp]
    simp
  rw [hnorm,QaZ, ← aa f]
  have hi: Integrable (fun ξ: ℝ=>(𝓕⁻ f) ξ *
      Qah (I * (-Qag / t * ξ^2: ℝ))) :=by
    apply ((𝓕⁻ f).integrable (μ:=volume)).mul_bdd
    · apply QdH
      fun_prop
    · filter_upwards [] with ξ
      have he: ‖Qah (I * (-Qag / t * ξ^2: ℝ))‖ = 1:=by
        rw [QaT I,QdI]
      exact he.le
  rw [← integral_sub hi (𝓕⁻ f).integrable]
  have hd: Integrable (fun ξ: ℝ=>ξ^2 * ‖(𝓕⁻ f) ξ‖) :=by
    have hh:=(𝓕⁻ f).integrable_pow_mul volume 2
    simpa only [Qav,sq_abs] using hh
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hd.const_mul (Qag / t))
  filter_upwards [] with ξ
  have heq: (𝓕⁻ f) ξ * Qah (I * (-Qag / t * ξ^2: ℝ)) - (𝓕⁻ f) ξ=
      (𝓕⁻ f) ξ * (Qah (I * (-Qag / t * ξ^2: ℝ)) - 1) :=by ring
  rw [heq,QaC]
  have he:=QeT (x:= -Qag / t * ξ^2)
  have he' : ‖Qah (I * (-Qag / t * ξ^2: ℝ)) - 1‖ ≤
      Qag / t * ξ^2:=by
    convert he using 1
    rw [Qav,QaW,Qbl,abs_neg,QaD Real.pi_pos,
      QaD ht,QaB (Qaw ξ)]
  calc
    ‖(𝓕⁻ f) ξ‖ * ‖Qah (I * (-Qag / t * ξ^2: ℝ)) - 1‖ ≤
        ‖(𝓕⁻ f) ξ‖ * (Qag / t * ξ^2) :=
      QaF he' (QaL _)
    _= _:=by ring
lemma pT (f: 𝓢(ℝ,ℂ)) :
    Tendsto (fun t: ℝ=>(Qat t: ℂ) *
        (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ)))) atTop
      (𝓝 (Qah ((Qag: ℂ) / 4 * I) * f 0)) :=by
  have hlim: Tendsto (fun t: ℝ=>(Qat t: ℂ) *
      (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ))) -
        Qah ((Qag: ℂ) / 4 * I) * f 0) atTop (𝓝 0) :=by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_gt_atTop (0: ℝ)] with t ht
      exact oT f ht
    · simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const
        (∫ ξ: ℝ,ξ^2 * ‖(𝓕⁻ f) ξ‖)
  simpa using hlim.add_const (Qah ((Qag: ℂ) / 4 * I) * f 0)
lemma zR {f: ℝ→ ℂ} (hf: Qaj f)
    (hsm: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) f) :
    Tendsto (fun t: ℝ=>(Qat t: ℂ) *
        (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ)))) atTop
      (𝓝 (Qah ((Qag: ℂ) / 4 * I) * f 0)) :=
  pT (hf.toSchwartzMap hsm)
lemma qT {a b t: ℝ} (ht: t ≠ 0)
    {φ φ' : ℝ→ ℝ} {B B' : ℝ→ ℂ}
    (hφ: ∀ x ∈ uIcc a b,Qbt φ (φ' x) x)
    (hB: ∀ x ∈ uIcc a b,Qbt B (B' x) x)
    (hφ' : QbI φ' (uIcc a b))
    (hB' : Qch B' volume a b) :
    (∫ x in a..b,B x * (φ' x: ℂ) * Qah (I * (t * φ x: ℝ))) =
      (1 / (I * (t: ℂ))) *
        (B b * Qah (I * (t * φ b: ℝ)) -
          B a * Qah (I * (t * φ a: ℝ)) -
            ∫ x in a..b,B' x * Qah (I * (t * φ x: ℝ))) :=by
  have hv (x: ℝ) (hx: x ∈ uIcc a b) :
      Qbt (fun x=>Qah (I * (t * φ x: ℝ)))
        (Qah (I * (t * φ x: ℝ)) * (I * (t * φ' x: ℝ))) x:=by
    exact (((hφ x hx).const_mul t).ofReal_comp.const_mul I).cexp
  have hφc: QbI φ (uIcc a b) :=
    fun x hx=>(hφ x hx).continuousAt.continuousWithinAt
  have hvi: Qch
      (fun x=>Qah (I * (t * φ x: ℝ)) * (I * (t * φ' x: ℝ))) volume a b:=by
    apply Qee
    fun_prop
  have he:=intervalIntegral.integral_mul_deriv_eq_deriv_mul hB hv hB' hvi
  have hj: (∫ x in a..b,B x * (Qah (I * (t * φ x: ℝ)) *
      (I * (t * φ' x: ℝ)))) = (I * (t: ℂ)) *
        (∫ x in a..b,B x * (φ' x: ℂ) * Qah (I * (t * φ x: ℝ))) :=by
    rw [← Qcg]
    apply Qef
    intro x _
    push_cast
    ring
  rw [hj] at he
  rw [← he]
  field_simp [ofReal_ne_zero.mpr ht]
lemma rT {a b t: ℝ} (hab: a≤ b) (ht: t ≠ 0)
    {φ φ' : ℝ→ ℝ} {B B' : ℝ→ ℂ}
    (hφ: ∀ x ∈ uIcc a b,Qbt φ (φ' x) x)
    (hB: ∀ x ∈ uIcc a b,Qbt B (B' x) x)
    (hφ' : QbI φ' (uIcc a b))
    (hB' : Qch B' volume a b) :
    ‖∫ x in a..b,B x * (φ' x: ℂ) * Qah (I * (t * φ x: ℝ))‖ ≤
      (1 / |t|) * (‖B b‖ + ‖B a‖ + ∫ x in a..b, ‖B' x‖) :=by
  rw [qT ht hφ hB hφ' hB',QaC]
  have he (r: ℝ) : ‖Qah (I * (r: ℂ))‖ = 1:=by
    rw [QaT I,QdI]
  have hc: ‖1 / (I * (t: ℂ))‖ = 1 / |t| :=by simp
  rw [hc]
  apply QaF _ (by positivity)
  calc
    ‖B b * Qah (I * (t * φ b: ℝ)) -
      B a * Qah (I * (t * φ a: ℝ)) -
        ∫ x in a..b,B' x * Qah (I * (t * φ x: ℝ))‖ ≤
      ‖B b * Qah (I * (t * φ b: ℝ)) -
        B a * Qah (I * (t * φ a: ℝ))‖ +
          ‖∫ x in a..b,B' x * Qah (I * (t * φ x: ℝ))‖ :=QcT _ _
    _≤ (‖B b‖ + ‖B a‖) + ∫ x in a..b, ‖B' x‖ :=by
      apply Qbu
      · simpa only [QaC,he,QaN] using
          QcT (B b * Qah (I * (t * φ b: ℝ)))
            (B a * Qah (I * (t * φ a: ℝ)))
      · simpa only [QaC,he,QaN] using
          QeA hab
            (f:=fun x=>B' x * Qah (I * (t * φ x: ℝ)))
lemma iZ {a b r: ℝ} (hab: a≤ b) (hr: 0 < r)
    {q q' : ℝ→ ℝ}
    (hq: ∀ x ∈ Icc a b,Qbt q (q' x) x)
    (hqc: QbI q' (Icc a b))
    (hsep: ∀ x ∈ Icc a b,r≤ |q x|) :
    (∫ x in a..b,q' x / q x ^ 2) = (q a)⁻¹ - (q b)⁻¹∧
      (∫ x in a..b,q' x / q x ^ 2) ≤ 2 / r:=by
  have hne (x: ℝ) (hx: x ∈ Icc a b) : q x ≠ 0:=by
    intro hz
    have:=hsep x hx
    simp only [hz,Qck] at this
    linarith
  have hc: QbI q (Icc a b) :=
    fun x hx=>(hq x hx).continuousAt.continuousWithinAt
  have hi: Qch (fun x=>q' x / q x ^ 2) volume a b:=by
    apply Qee
    rw [uIcc_of_le hab]
    exact hqc.div (hc.pow 2) (fun x hx=>pow_ne_zero _ (hne x hx))
  have hd: ∀ x ∈ uIcc a b,Qbt (fun x=> -(q x)⁻¹) (q' x / q x ^ 2) x:=by
    rw [uIcc_of_le hab]
    intro x hx
    simpa only [Pi.neg_apply,Pi.inv_apply,neg_div,Qbz] using!
      ((hq x hx).inv (hne x hx)).neg
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simp only [sub_neg_eq_add,neg_add_eq_sub] at he
  refine ⟨he, ?_⟩
  rw [he]
  have bound (x: ℝ) (hx: x ∈ Icc a b) : |(q x)⁻¹| ≤ 1 / r:=by
    rw [abs_inv,one_div]
    exact inv_anti₀ hr (hsep x hx)
  calc
    (q a)⁻¹ - (q b)⁻¹≤ |(q a)⁻¹| + |(q b)⁻¹| :=by
      linarith [Qbx ((q a)⁻¹),neg_le_abs ((q b)⁻¹)]
    _≤ 1 / r + 1 / r:=Qbu (bound a ⟨Qbf,hab⟩) (bound b ⟨hab,Qbf⟩)
    _= 2 / r:=by ring
lemma pJ {a b t r C₀ C₁: ℝ}
    (hab: a≤ b) (ht: t ≠ 0) (hr: 0 < r) (hC₀: 0≤ C₀) (hC₁: 0≤ C₁)
    {φ q q' : ℝ→ ℝ} {A A' : ℝ→ ℂ}
    (hφ: ∀ x ∈ Icc a b,Qbt φ (q x) x)
    (hq: ∀ x ∈ Icc a b,Qbt q (q' x) x)
    (hA: ∀ x ∈ Icc a b,Qbt A (A' x) x)
    (hqc: QbI q' (Icc a b)) (hAc: QbI A' (Icc a b))
    (hqpos: ∀ x ∈ Icc a b,0≤ q' x)
    (hsep: ∀ x ∈ Icc a b,r≤ |q x|)
    (hAb: ∀ x ∈ Icc a b, ‖A x‖ ≤ C₀)
    (hA'b: ∀ x ∈ Icc a b, ‖A' x‖ ≤ C₁) :
    ‖∫ x in a..b,A x * Qah (I * (t * φ x: ℝ))‖ ≤
      (4 * C₀ + (b - a) * C₁) / (|t| * r) :=by
  have hne (x: ℝ) (hx: x ∈ Icc a b) : q x ≠ 0:=by
    intro hz
    have:=hsep x hx
    simp only [hz,Qck] at this
    linarith
  have hc: QbI q (Icc a b) :=
    fun x hx=>(hq x hx).continuousAt.continuousWithinAt
  have hAf: QbI A (Icc a b) :=
    fun x hx=>(hA x hx).continuousAt.continuousWithinAt
  let B:=fun x=>A x / (q x: ℂ)
  let B' :=fun x=>A' x / (q x: ℂ) - A x * (q' x / q x ^ 2: ℝ)
  have hB: ∀ x ∈ uIcc a b,Qbt B (B' x) x:=by
    rw [uIcc_of_le hab]
    intro x hx
    have he: B' x= (A' x * (q x: ℂ) - A x * (q' x: ℂ)) / (q x: ℂ)^2:=by
      dsimp only [B']
      push_cast
      field_simp [ofReal_ne_zero.mpr (hne x hx)]
    rw [he]
    exact (hA x hx).div (hq x hx).ofReal_comp (ofReal_ne_zero.mpr (hne x hx))
  have hBc: QbI B' (Icc a b) :=by
    dsimp [B']
    exact (hAc.div (Complex.continuous_ofReal.comp_continuousOn hc) (fun x hx=>ofReal_ne_zero.mpr (hne x hx))).sub
      (hAf.mul (Complex.continuous_ofReal.comp_continuousOn
        (hqc.div (hc.pow 2) (fun x hx=>pow_ne_zero _ (hne x hx)))))
  have hBi: Qch B' volume a b:=by
    apply Qee
    simpa only [uIcc_of_le hab] using hBc
  have hbound (x: ℝ) (hx: x ∈ Icc a b) : ‖B x‖ ≤ C₀ / r:=by
    dsimp [B]
    rw [norm_div,norm_real,Qav]
    exact div_le_div₀ hC₀ (hAb x hx) hr (hsep x hx)
  have hbound' (x: ℝ) (hx: x ∈ Icc a b) :
      ‖B' x‖ ≤ C₁ / r + C₀ * (q' x / q x ^ 2) :=by
    dsimp [B']
    calc
      ‖A' x / (q x: ℂ) - A x * (q' x / q x ^ 2: ℝ)‖ ≤
        ‖A' x / (q x: ℂ)‖ + ‖A x * (q' x / q x ^ 2: ℝ)‖ :=QcT _ _
      _≤ C₁ / r + C₀ * (q' x / q x ^ 2) :=by
        apply Qbu
        · rw [norm_div,norm_real,Qav]
          exact div_le_div₀ hC₁ (hA'b x hx) hr (hsep x hx)
        · rw [QaC,norm_real,Qav,
            QaB (Qdn (hqpos x hx) (Qaw _))]
          exact QbV (hAb x hx)
            (Qdn (hqpos x hx) (Qaw _))
  have hiq: Qch (fun x=>q' x / q x ^ 2) volume a b:=by
    apply Qee
    rw [uIcc_of_le hab]
    exact hqc.div (hc.pow 2) (fun x hx=>pow_ne_zero _ (hne x hx))
  have hint: (∫ x in a..b, ‖B' x‖) ≤ (b - a) * (C₁ / r) + C₀ * (2 / r) :=by
    calc
      (∫ x in a..b, ‖B' x‖) ≤ (∫ x in a..b,C₁ / r + C₀ * (q' x / q x ^ 2)) :=
        intervalIntegral.integral_mono_on hab hBi.norm
          ((Qcv).add (hiq.const_mul C₀)) hbound'
      _= (b - a) * (C₁ / r) + C₀ * (∫ x in a..b,q' x / q x ^ 2) :=by
        rw [QdY Qcv (hiq.const_mul C₀),
          QeB,Qcg,QaK]
      _≤ _:=add_le_add_right (QaF
        (iZ hab hr hq hqc hsep).2 hC₀) _
  have heq: (∫ x in a..b,B x * (q x: ℂ) * Qah (I * (t * φ x: ℝ))) =
      (∫ x in a..b,A x * Qah (I * (t * φ x: ℝ))) :=by
    apply Qef
    rw [uIcc_of_le hab]
    intro x hx
    simp only [B,div_mul_cancel₀ (A x) (ofReal_ne_zero.mpr (hne x hx))]
  have hh:=rT hab ht
    (φ:=φ) (φ' :=q) (B:=B) (B' :=B')
    (by simpa only [uIcc_of_le hab] using hφ) hB
    (by simpa only [uIcc_of_le hab] using hc) hBi
  rw [heq] at hh
  calc
    _≤ _:=hh
    _≤ (1 / |t|) * (C₀ / r + C₀ / r + ((b-a) * (C₁/r) + C₀ * (2/r))) :=by
      gcongr
      · exact hbound b ⟨hab,Qbf⟩
      · exact hbound a ⟨Qbf,hab⟩
    _= _:=by ring
lemma iY {φ: ℝ→ ℝ} (hφ: Qab ℝ 3 φ)
    {v x M: ℝ} (hv: Qad φ v= 0)
    (hM: ∀ u ∈ uIcc v x, |Qam 3 φ u| ≤ M) :
    |φ x - φ v - (Qam 2 φ v) / 2 * (x - v)^2| ≤
      M * |x - v|^3 / 6:=by
  by_cases h: v= x
  · subst x
    simp
  have hu:=uniqueDiffOn_uIcc h
  have ht: taylorWithinEval φ 2 (uIcc v x) v x=
      φ v + (Qam 2 φ v) / 2 * (x - v)^2:=by
    rw [taylorWithinEval_succ φ 1,taylorWithinEval_succ φ 0,taylor_within_zero_eval]
    rw [QeU hu (hφ.of_le (by norm_num)).contDiffAt (left_mem_uIcc),
      QeU hu (hφ.of_le (by norm_num)).contDiffAt (left_mem_uIcc)]
    simp only [Qdo,hv,Qba,Nat.factorial_zero,Nat.factorial_one,
      Nat.cast_one,Nat.cast_zero,QaZ,pow_one,QaK,mul_zero,Qcf]
    ring
  obtain ⟨u,hu',he⟩ :=taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) h hφ.contDiffOn
  rw [ht] at he
  have hu'' : u ∈ uIcc v x:= ⟨hu'.1.le,hu'.2.le⟩
  norm_num at he
  rw [show φ x - φ v - Qam 2 φ v / 2 * (x-v)^2=
    φ x - (φ v + Qam 2 φ v / 2 * (x-v)^2) by ring,he,
      Qbl,QaW,abs_pow]
  norm_num
  exact Qdk (QbV (hM u hu'') (by positivity)) (by norm_num)
lemma jZ (s t: ℝ) :
    ‖Qah (I * (s: ℂ)) - Qah (I * (t: ℂ))‖ ≤ |s - t| :=by
  have he: Qah (I * (s: ℂ)) - Qah (I * (t: ℂ)) =
      Qah (I * (t: ℂ)) * (Qah (I * ((s - t: ℝ) : ℂ)) - 1) :=by
    rw [QbG, ← Qed,QaN]
    congr 2
    push_cast
    ring
  rw [he,QaC,QaT I,QdI,QaZ]
  simpa only [Qav] using QeT (x:=s-t)
lemma pS {φ: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hφ: Qab ℝ 3 φ) (hA: Qab ℝ 1 A)
    {r t C₀ C₁ M: ℝ} (hr: 0≤ r) (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: φ 0= 0) (hcrit: Qad φ 0= 0) (hsecond: Qam 2 φ 0= 2 * Qag)
    (hM: ∀ x ∈ Icc (-r) r, |Qam 3 φ x| ≤ M)
    (hAb: ‖A 0‖ ≤ C₀) (hA'b: ∀ x ∈ Icc (-r) r, ‖Qad A x‖ ≤ C₁) :
    ‖(∫ x in -r..r,A x * Qah (I * (t * φ x: ℝ))) -
        A 0 * (∫ x in -r..r,Qah (I * (Qag * t * x^2: ℝ)))‖ ≤
      2 * r * (C₁ * r + C₀ * (|t| * M * r^3 / 6)) :=by
  have h0: (0: ℝ) ∈ Icc (-r) r:= ⟨by linarith,hr⟩
  have ha (x: ℝ) (hx: x ∈ Icc (-r) r) : ‖A x - A 0‖ ≤ C₁ * r:=by
    have h:=Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _=>hA.differentiable (by norm_num) x) hA'b (QbW (-r) r) h0 hx
    simp only [QaQ,Qav] at h
    exact h.trans (QaF (abs_le.mpr hx) hC₁)
  have hp (x: ℝ) (hx: x ∈ Icc (-r) r) : |φ x - Qag * x^2| ≤ M * r^3 / 6:=by
    have h:=iY hφ hcrit (fun u hu=>hM u (uIcc_subset_Icc h0 hx hu))
    simp only [hzero,hsecond,QaQ,mul_div_cancel_left₀ _ (by norm_num: (2: ℝ) ≠ 0)] at h
    calc
      |φ x - Qag * x^2| ≤ M * |x|^3 / 6:=by convert h using 1
      _≤ _:=by gcongr; exact abs_le.mpr hx
  have hc₁: Qch (fun x=>A x * Qah (I * (t * φ x: ℝ))) volume (-r) r:=by
    apply Continuous.intervalIntegrable
    have:=hA.continuous
    have:=hφ.continuous
    fun_prop
  have hc₂: Qch (fun x=>A 0 * Qah (I * (Qag * t * x^2: ℝ))) volume (-r) r:=by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← Qcg, ← intervalIntegral.integral_sub hc₁ hc₂]
  have hh:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= -r) (b:=r) (C:=C₁*r + C₀*(|t| *M*r^3/6))
    (f:=fun x=>A x * Qah (I * (t * φ x: ℝ)) -
      A 0 * Qah (I * (Qag * t * x^2: ℝ)))
  have hpoint (x: ℝ) (hx: x ∈ Icc (-r) r) :
      ‖A x * Qah (I * (t * φ x: ℝ)) -
        A 0 * Qah (I * (Qag * t * x^2: ℝ))‖ ≤
          C₁*r + C₀*(|t| *M*r^3/6) :=by
    have heq: A x * Qah (I * (t * φ x: ℝ)) -
        A 0 * Qah (I * (Qag * t * x^2: ℝ)) =
        (A x - A 0) * Qah (I * (t * φ x: ℝ)) +
        A 0 * (Qah (I * (t * φ x: ℝ)) -
          Qah (I * (Qag * t * x^2: ℝ))) :=by ring
    rw [heq]
    calc
      _≤ ‖(A x - A 0) * Qah (I * (t * φ x: ℝ))‖ +
        ‖A 0 * (Qah (I * (t * φ x: ℝ)) -
          Qah (I * (Qag * t * x^2: ℝ)))‖ :=Qdp _ _
      _≤ C₁*r + C₀*(|t| *M*r^3/6) :=by
        apply Qbu
        · rw [QaC,QaT I,QdI,QaN]
          exact ha x hx
        · rw [QaC]
          apply Qdq hAb _ (QaL _) hC₀
          calc
            _≤ |t * φ x - Qag * t * x^2| :=jZ _ _
            _= |t| * |φ x - Qag * x^2| :=by rw [← QaW]; congr 1; ring
            _≤ |t| * (M*r^3/6) :=QaF (hp x hx) (QaJ _)
            _= _:=by ring
  specialize hh (fun x hx=>hpoint x (by
    rw [uIoc_of_le (by linarith: -r≤ r)] at hx
    exact ⟨hx.1.le,hx.2⟩))
  convert hh using 1
  rw [QaB (by linarith: 0≤ r - -r)]
  ring
lemma ba {q: ℝ→ ℝ} {R c: ℝ}
    (hR: 0≤ R) (hq: QcC ℝ q) (hq0: q 0= 0)
    (hc: ∀ x ∈ Icc (-R) R,c≤ Qad q x) :
    ∀ x ∈ Icc (-R) R,c * |x| ≤ |q x| :=by
  intro x hx
  have h:=(QbW (-R) R).mul_sub_le_image_sub_of_le_deriv
    hq.continuous.continuousOn hq.differentiableOn
    (fun x hx=>hc x (Qbo hx))
  have h0: (0: ℝ) ∈ Icc (-R) R:= ⟨by linarith,hR⟩
  rcases le_total 0 x with hp | hn
  · have hh:=h 0 h0 x hx hp
    rw [hq0,QaQ,QaQ] at hh
    rw [QaB hp]
    exact hh.trans (Qbx _)
  · have hh:=h x hx 0 h0 hn
    rw [hq0,zero_sub,zero_sub] at hh
    rw [QcN hn]
    exact hh.trans (neg_le_abs _)
lemma bH {φ: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hφ: Qab ℝ 3 φ) (hA: Qab ℝ 2 A)
    {a b R c r t C₀ C₁: ℝ}
    (hab: a≤ b) (ha: -R≤ a) (hb: b≤ R) (ht: t ≠ 0) (hr: 0 < r)
    (hc: 0 < c) (hC₀: 0≤ C₀) (hC₁: 0≤ C₁)
    (hcrit: Qad φ 0= 0)
    (hsecond: ∀ x ∈ Icc (-R) R,c≤ Qam 2 φ x)
    (hsep: ∀ x ∈ Icc a b,r≤ |x|)
    (hAb: ∀ x ∈ Icc (-R) R, ‖A x‖ ≤ C₀)
    (hA'b: ∀ x ∈ Icc (-R) R, ‖Qad A x‖ ≤ C₁) :
    ‖∫ x in a..b,A x * Qah (I * (t * φ x: ℝ))‖ ≤
      (4 * C₀ + 2 * R * C₁) / (|t| * (c * r)) :=by
  have hR: 0≤ R:=by linarith
  have hsub: Icc a b ⊆ Icc (-R) R:=Icc_subset_Icc ha hb
  have hq: Qab ℝ 2 (Qad φ) :=by simpa using (hφ.of_le (by norm_num: (2: Qae ℕ∞) + 1≤ 3)).deriv'
  have hqa: QcC ℝ (Qad φ) :=hq.differentiable (by norm_num)
  have hd: ∀ x,Qad (Qad φ) x= Qam 2 φ x:=by
    intro x
    rw [QcU,Qdo]
  have hco:=ba hR hqa hcrit (by simpa only [hd] using hsecond)
  have h:=pJ hab ht (Qbp hc hr) hC₀ hC₁
    (φ:=φ) (q:=Qad φ) (q' :=Qad (Qad φ)) (A:=A) (A' :=Qad A)
    (fun x _=>(hφ.differentiable (by norm_num) x).hasDerivAt)
    (fun x _=>(hqa x).hasDerivAt)
    (fun x _=>(hA.differentiable (by norm_num) x).hasDerivAt)
    (hq.continuous_deriv (by norm_num)).continuousOn
    (hA.continuous_deriv (by norm_num)).continuousOn
    (fun x hx=>hc.le.trans (by simpa only [hd] using hsecond x (hsub hx)))
    (fun x hx=>(QaF (hsep x hx) hc.le).trans (hco x (hsub hx)))
    (fun x hx=>hAb x (hsub hx)) (fun x hx=>hA'b x (hsub hx))
  refine h.trans ?_
  apply Qdk _ (by positivity)
  gcongr
  linarith
lemma qJ (x: ℝ) : Qad (fun x: ℝ=>Qag*x^2) x= 2*Qag*x:=by
  convert ((hasDerivAt_id x).pow 2).const_mul Qag |>.deriv using 1 <;>
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,QaN]; ring
lemma pG (x: ℝ) : Qam 2 (fun x: ℝ=>Qag*x^2) x= 2*Qag:=by
  rw [QcU,Qdo]
  rw [show Qad (fun x: ℝ=>Qag*x^2) = fun x=>2*Qag*x from funext qJ]
  exact ((hasDerivAt_id x).const_mul (2*Qag)).deriv.trans (QaN _)
lemma xP {F: ℝ→ ℂ} (hF: Qac F) (R r: ℝ) :
    (∫ x in -R..R,F x) = ((∫ x in -R..-r,F x) + (∫ x in -r..r,F x)) +
      (∫ x in r..R,F x) :=by
  rw [QdG (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    QdG (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
lemma yP {φ: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hφ: Qab ℝ 3 φ) (hA: Qab ℝ 2 A)
    {R c r t C₀ C₁ M: ℝ} (hr: 0 < r) (hrR: r≤ R) (ht: t ≠ 0)
    (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: φ 0= 0) (hcrit: Qad φ 0= 0)
    (hsecond0: Qam 2 φ 0= 2 * Qag)
    (hsecond: ∀ x ∈ Icc (-R) R,c≤ Qam 2 φ x)
    (hM: ∀ x ∈ Icc (-R) R, |Qam 3 φ x| ≤ M)
    (hAb: ∀ x ∈ Icc (-R) R, ‖A x‖ ≤ C₀)
    (hA'b: ∀ x ∈ Icc (-R) R, ‖Qad A x‖ ≤ C₁) :
    ‖(∫ x in -R..R,A x * Qah (I * (t * φ x: ℝ))) -
        A 0 * (∫ x in -R..R,Qah (I * (Qag * t * x^2: ℝ)))‖ ≤
      2 * r * (C₁ * r + C₀ * (|t| * M * r^3 / 6)) +
        4 * ((4*C₀ + 2*R*C₁) / (|t| * (c*r))) :=by
  have hR: 0≤ R:=hr.le.trans hrR
  have h0: (0: ℝ) ∈ Icc (-R) R:= ⟨by linarith,hR⟩
  have hsub: Icc (-r) r ⊆ Icc (-R) R:=Icc_subset_Icc (neg_le_neg hrR) hrR
  let F: ℝ→ ℂ:=fun x=>A x * Qah (I * (t * φ x: ℝ))
  let Q: ℝ→ ℂ:=fun x=>A 0 * Qah (I * (t * (Qag * x^2) : ℝ))
  let K:=(4*C₀ + 2*R*C₁) / (|t| * (c*r))
  have hFc: Qac F:=by have:=hA.continuous; have:=hφ.continuous; fun_prop
  have hQc: Qac Q:=by fun_prop
  have hFL: ‖∫ x in -R..-r,F x‖ ≤ K:=
    bH hφ hA (neg_le_neg hrR) Qbf (by linarith) ht hr hc hC₀ hC₁
      hcrit hsecond (fun x hx=>by rw [QcN (by linarith [hx.2])]; linarith [hx.2]) hAb hA'b
  have hFR: ‖∫ x in r..R,F x‖ ≤ K:=
    bH hφ hA hrR (by linarith) Qbf ht hr hc hC₀ hC₁
      hcrit hsecond (fun x hx=>(Qbx x).trans' hx.1) hAb hA'b
  have hqsm: Qab ℝ 3 (fun x: ℝ=>Qag*x^2) :=by fun_prop
  have hq0: Qad (fun x: ℝ=>Qag*x^2) 0= 0:=by rw [qJ]; ring
  have hqsec: ∀ x ∈ Icc (-R) R,c≤ Qam 2 (fun x: ℝ=>Qag*x^2) x:=by
    intro x _; rwa [pG]
  have hB: Qab ℝ 2 (fun _: ℝ=>A 0) :=QaY
  have hBb: ∀ x ∈ Icc (-R) R, ‖(fun _: ℝ=>A 0) x‖ ≤ C₀:=fun _ _=>hAb 0 h0
  have hB'b: ∀ x ∈ Icc (-R) R, ‖Qad (fun _: ℝ=>A 0) x‖ ≤ C₁:=by
    intro x _; simpa using hC₁
  have hQL: ‖∫ x in -R..-r,Q x‖ ≤ K:=
    bH hqsm hB (neg_le_neg hrR) Qbf (by linarith) ht hr hc hC₀ hC₁
      hq0 hqsec (fun x hx=>by rw [QcN (by linarith [hx.2])]; linarith [hx.2]) hBb hB'b
  have hQR: ‖∫ x in r..R,Q x‖ ≤ K:=
    bH hqsm hB hrR (by linarith) Qbf ht hr hc hC₀ hC₁
      hq0 hqsec (fun x hx=>(Qbx x).trans' hx.1) hBb hB'b
  have hlocal:=pS hφ (hA.of_le (by norm_num))
    hr.le hC₀ hC₁ hM₀ hzero hcrit hsecond0
    (fun x hx=>hM x (hsub hx)) (hAb 0 h0) (fun x hx=>hA'b x (hsub hx)) (t:=t)
  have heQ (a b: ℝ) : (∫ x in a..b,Q x) =
      A 0 * (∫ x in a..b,Qah (I * (Qag * t * x^2: ℝ))) :=by
    rw [← Qcg]
    apply Qef
    intro x _; dsimp [Q]; congr 3; ring_nf
  rw [← heQ,xP hFc R r,xP hQc R r]
  rw [← heQ (-r) r] at hlocal
  have he: ((∫ x in -R..-r,F x) + (∫ x in -r..r,F x) + (∫ x in r..R,F x)) -
      ((∫ x in -R..-r,Q x) + (∫ x in -r..r,Q x) + (∫ x in r..R,Q x)) =
      ((∫ x in -r..r,F x) - (∫ x in -r..r,Q x)) +
        ((∫ x in -R..-r,F x) - (∫ x in -R..-r,Q x)) +
        ((∫ x in r..R,F x) - (∫ x in r..R,Q x)) :=by ring
  rw [he]
  calc
    _≤ (‖(∫ x in -r..r,F x) - (∫ x in -r..r,Q x)‖ +
      ‖(∫ x in -R..-r,F x) - (∫ x in -R..-r,Q x)‖) +
      ‖(∫ x in r..R,F x) - (∫ x in r..R,Q x)‖ :=(Qdp _ _).trans (Qbu (Qdp _ _) Qbf)
    _≤ (2*r*(C₁*r+C₀*(|t| *M*r^3/6)) + (K+K)) + (K+K) :=by
      exact Qbu (Qbu hlocal ((QcT _ _).trans (Qbu hFL hQL)))
        ((QcT _ _).trans (Qbu hFR hQR))
    _= _:=by dsimp [K]; ring
lemma sL {φ: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hφ: Qab ℝ 3 φ) (hA: Qab ℝ 2 A)
    {R c s C₀ C₁ M: ℝ} (hs: 0 < s) (hrR: 1/s^4≤ R)
    (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: φ 0= 0) (hcrit: Qad φ 0= 0)
    (hsecond0: Qam 2 φ 0= 2 * Qag)
    (hsecond: ∀ x ∈ Icc (-R) R,c≤ Qam 2 φ x)
    (hM: ∀ x ∈ Icc (-R) R, |Qam 3 φ x| ≤ M)
    (hAb: ∀ x ∈ Icc (-R) R, ‖A x‖ ≤ C₀)
    (hA'b: ∀ x ∈ Icc (-R) R, ‖Qad A x‖ ≤ C₁) :
    ‖(Qat (s^10) : ℂ) * ((∫ x in -R..R,A x * Qah (I * (s^10 * φ x: ℝ))) -
        A 0 * (∫ x in -R..R,Qah (I * (Qag * s^10 * x^2: ℝ))))‖ ≤
      2*C₁/s^3 + C₀*M/(3*s) + 4*(4*C₀+2*R*C₁)/(c*s) :=by
  have he: Qat (s^10) = s^5:=by
    rw [show s^10= (s^5)^2 by ring,QdJ (by positivity)]
  rw [QaC,norm_real,Qav,he,QaD (pow_pos hs 5)]
  have h:=yP hφ hA (by positivity: 0 < 1/s^4) hrR
    (pow_ne_zero 10 hs.ne') hc hπ hC₀ hC₁ hM₀ hzero hcrit hsecond0 hsecond hM hAb hA'b
  have hh:=QaF h (by positivity: 0≤ s^5)
  refine hh.trans_eq ?_
  rw [QaD (pow_pos hs 10)]
  field_simp
  ring
lemma fG {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {R c C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: ∀ a,φ a 0= 0) (hcrit: ∀ a,Qad (φ a) 0= 0)
    (hsecond0: ∀ a,Qam 2 (φ a) 0= 2 * Qag)
    (hsecond: ∀ a x,x ∈ Icc (-R) R→ c≤ Qam 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc (-R) R→ |Qam 3 (φ a) x| ≤ M)
    (hAb: ∀ a x,x ∈ Icc (-R) R→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (-R) R→ ‖Qad (A a) x‖ ≤ C₁) :
    QbA (fun t: ℝ=>fun a=>(Qat t: ℂ) *
      ((∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))) -
        A a 0 * (∫ x in -R..R,Qah (I * (Qag * t * x^2: ℝ)))))
      (fun _=>0) atTop:=by
  let s: ℝ→ ℝ:=fun t=>t ^ ((10: ℝ)⁻¹)
  have hst: Tendsto s atTop atTop:=tendsto_rpow_atTop (by norm_num)
  have hr: Tendsto (fun t: ℝ=>1/(s t)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hst)
  have hlim: Tendsto (fun t: ℝ=>
      2*C₁/(s t)^3 + C₀*M/(3*(s t)) + 4*(4*C₀+2*R*C₁)/(c*(s t))) atTop (𝓝 0) :=by
    have h₁: Tendsto (fun t=>2*C₁/(s t)^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num: (3: ℕ) ≠ 0)).comp hst)
    have h₂: Tendsto (fun t=>C₀*M/(3*(s t))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num: (0: ℝ) < 3) hst)
    have h₃: Tendsto (fun t=>4*(4*C₀+2*R*C₁)/(c*(s t))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hc hst)
    simpa only [Qcf] using Tendsto.add (Tendsto.add h₁ h₂) h₃
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0: ℝ),hr.eventually (Qdr hR),
    hlim.eventually (Qdr hε)] with t ht htR htε
  intro a
  have hs: 0 < s t:=Real.rpow_pos_of_pos ht _
  have he: (s t)^10= t:=Real.rpow_inv_natCast_pow ht.le (by norm_num)
  rw [dist_comm,QbX]
  have hh:=sL (hφ a) (hA a) hs htR.le hc hπ hC₀ hC₁ hM₀
    (hzero a) (hcrit a) (hsecond0 a) (hsecond a) (hM a) (hAb a) (hA'b a)
  rw [he] at hh
  exact hh.trans_lt htε
lemma jY (x: ℝ) : Qam 3 (fun x: ℝ=>Qag*x^2) x= 0:=by
  rw [QcU,
    show Qam 2 (fun x: ℝ=>Qag*x^2) = fun _=>2*Qag from funext pG]
  exact deriv_const x (2*Qag)
lemma pV {R: ℝ} (hR: 0 < R) :
    Tendsto (fun t: ℝ=>(Qat t: ℂ) *
      (∫ x in -R..R,Qah (I * (Qag * t * x^2: ℝ)))) atTop
      (𝓝 (Qah ((Qag: ℂ) / 4 * I))) :=by
  let b: ContDiffBump (0: ℝ) := ⟨R/4,R/2,by positivity,by linarith⟩
  let B: ℝ→ ℂ:=fun x=>(b x: ℂ)
  have hBsm: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) B:=by
    exact Complex.ofRealCLM.contDiff.comp b.contDiff
  have h0: (0: ℝ) ∈ Icc (-R) R:= ⟨by linarith,hR.le⟩
  have hB0: B 0= 1:=by
    dsimp [B]
    rw [b.one_of_mem_closedBall (by simp [b]; positivity)]
    exact ofReal_one
  have hBb (x: ℝ) : ‖B x‖ ≤ 1:=by
    simp only [B,norm_real,Qav,QaB b.nonneg]
    exact b.le_one
  obtain ⟨C₁,hC₁⟩ :=isCompact_Icc.exists_bound_of_continuousOn
    (hBsm.continuous_deriv (by norm_num)).continuousOn (s:=Icc (-R) R)
  have hC₁pos: 0≤ C₁:=(QaL _).trans (hC₁ 0 h0)
  have hQsm: Qab ℝ 3 (fun x: ℝ=>Qag*x^2) :=by fun_prop
  have hQ0: Qad (fun x: ℝ=>Qag*x^2) 0= 0:=by rw [qJ]; ring
  have hu:=fG
    (α:=Unit) (φ:=fun _ x=>Qag*x^2) (A:=fun _=>B)
    (fun _=>hQsm) (fun _=>hBsm.of_le (by exact WithTop.coe_le_coe.mpr (le_top: (2: ℕ∞) ≤ ⊤))) hR
    (c:=2*Qag) (by positivity) Qbf (C₀:=1) (by norm_num) hC₁pos
    (M:=0) (by norm_num) (fun _=>by simp) (fun _=>hQ0)
    (fun _=>pG 0)
    (fun _ x _=>by rw [pG])
    (fun _ x _=>by rw [jY]; simp)
    (fun _ x _=>hBb x) (fun _ x hx=>hC₁ x hx)
  have hdiff:=hu.tendsto_at ()
  simp only [hB0,QaZ] at hdiff
  have hsupport: QaS B ⊆ Ioc (-R) R:=by
    intro x hx
    have hbx: x ∈ QaS (b: ℝ→ ℝ) :=by
      simpa only [Function.mem_support,B,ofReal_ne_zero] using hx
    rw [b.support_eq,Metric.mem_ball,Real.dist_eq,QaQ,abs_lt] at hbx
    dsimp [b] at hbx
    exact ⟨by linarith [hbx.1],by linarith [hbx.2]⟩
  have hint (t: ℝ) : (∫ x in -R..R,B x * Qah (I * (Qag*t*x^2: ℝ))) =
      (∫ x: ℝ,B x * Qah (I * (Qag*t*x^2: ℝ))) :=
    QeC
      ((Function.support_mul_subset_left _ _).trans hsupport)
  have hbcomp: Qaj B:=b.hasCompactSupport.comp_left ofReal_zero
  have hBlim:=zR hbcomp hBsm
  simp only [hB0,QaN] at hBlim
  simp_rw [← hint] at hBlim
  have he (t x: ℝ) : t*(Qag*x^2) = Qag*t*x^2:=by ring
  simp only [he] at hdiff
  have hh:=hBlim.sub hdiff
  simp only [QaQ] at hh
  convert hh using 1
  ext t
  ring
lemma zQ {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {R c C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: ∀ a,φ a 0= 0) (hcrit: ∀ a,Qad (φ a) 0= 0)
    (hsecond0: ∀ a,Qam 2 (φ a) 0= 2 * Qag)
    (hsecond: ∀ a x,x ∈ Icc (-R) R→ c≤ Qam 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc (-R) R→ |Qam 3 (φ a) x| ≤ M)
    (hAb: ∀ a x,x ∈ Icc (-R) R→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (-R) R→ ‖Qad (A a) x‖ ≤ C₁) :
    QbA (fun t: ℝ=>fun a=>(Qat t: ℂ) *
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))))
      (fun a=>A a 0 * Qah ((Qag: ℂ) / 4 * I)) atTop:=by
  have hu:=fG hφ hA hR hc hπ hC₀ hC₁ hM₀
    hzero hcrit hsecond0 hsecond hM hAb hA'b
  have hQ:=pV hR
  have h0: (0: ℝ) ∈ Icc (-R) R:= ⟨by linarith,hR.le⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hε' : 0 < ε / (2 * (C₀ + 1)) :=by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε/2) (by positivity),
    (tendsto_def.mp hQ) _ (Qea _ hε')] with t ht hQt
  intro a
  change dist _ _ < _ at hQt
  rw [Qcl] at hQt
  have hh:=ht a
  rw [dist_comm,QbX] at hh
  rw [dist_comm,Qcl]
  have he: (Qat t: ℂ) *
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))) -
      A a 0 * Qah ((Qag: ℂ)/4*I) =
    (Qat t: ℂ) * ((∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))) -
      A a 0 * (∫ x in -R..R,Qah (I * (Qag*t*x^2: ℝ)))) +
      A a 0 * ((Qat t: ℂ) * (∫ x in -R..R,Qah (I * (Qag*t*x^2: ℝ))) -
        Qah ((Qag: ℂ)/4*I)) :=by ring
  rw [he]
  refine (Qdp _ _).trans_lt ?_
  have hprod: ‖A a 0 * ((Qat t: ℂ) *
      (∫ x in -R..R,Qah (I * (Qag*t*x^2: ℝ))) -
        Qah ((Qag: ℂ)/4*I))‖ < ε/2:=by
    rw [QaC]
    calc
      _≤ C₀ * ‖(Qat t: ℂ) *
        (∫ x in -R..R,Qah (I * (Qag*t*x^2: ℝ))) -
          Qah ((Qag: ℂ)/4*I)‖ :=QbV (hAb a 0 h0) (QaL _)
      _ < (C₀+1) * (ε/(2*(C₀+1))) :=by
        exact (QbV (by linarith: C₀≤ C₀+1) (QaL _)).trans_lt
          (mul_lt_mul_of_pos_left hQt (by positivity))
      _= ε/2:=by field_simp
  linarith
lemma fc {α: Type*} {F: ℝ→ α→ ℂ} {f b: α→ ℂ} {k: α→ ℝ}
    (hF: QbA F f atTop) {κ C: ℝ} (hκ: 0 < κ) (hC: 0≤ C)
    (hk: ∀ a,κ≤ k a) (hb: ∀ a, ‖b a‖ ≤ C) :
    QbA (fun t: ℝ=>fun a=>b a * F (t*k a) a)
      (fun a=>b a * f a) atTop:=by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have he: 0 < ε/(C+1) :=by positivity
  obtain ⟨T,hT⟩ :=eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hF (ε/(C+1)) he)
  filter_upwards [eventually_ge_atTop (max 0 (T/κ))] with t ht
  intro a
  have ht0: 0≤ t:=(QaU _ _).trans ht
  have htk: T≤ t*k a:=by
    calc
      T= (T/κ)*κ:=by field_simp
      _≤ t*κ:=QbV ((Qbc _ _).trans ht) hκ.le
      _≤ t*k a:=QaF (hk a) ht0
  have h:=hT (t*k a) htk a
  rw [Qcl, ← QbG,QaC]
  rw [Qcl] at h
  calc
    _≤ (C+1) * ‖f a - F (t*k a) a‖ :=
      QbV ((hb a).trans (by linarith)) (QaL _)
    _ < (C+1) * (ε/(C+1)) :=mul_lt_mul_of_pos_left h (by positivity)
    _= ε:=by field_simp
lemma qS {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    {k: α→ ℝ} (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {R c κ C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hκ: 0 < κ) (hk: ∀ a,κ≤ k a)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: ∀ a,φ a 0= 0) (hcrit: ∀ a,Qad (φ a) 0= 0)
    (hsecond0: ∀ a,Qam 2 (φ a) 0= 2 * Qag * k a)
    (hsecond: ∀ a x,x ∈ Icc (-R) R→ c*k a≤ Qam 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc (-R) R→ |Qam 3 (φ a) x| ≤ M*k a)
    (hAb: ∀ a x,x ∈ Icc (-R) R→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (-R) R→ ‖Qad (A a) x‖ ≤ C₁) :
    QbA (fun t: ℝ=>fun a=>(Qat t: ℂ) *
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))))
      (fun a=>(Qat (k a) : ℂ)⁻¹ * (A a 0 * Qah ((Qag: ℂ) / 4 * I))) atTop:=by
  have hkpos (a: α) : 0 < k a:=hκ.trans_le (hk a)
  let ψ: α→ ℝ→ ℝ:=fun a x=>(k a)⁻¹ * φ a x
  have hψ (a: α) : Qab ℝ 3 (ψ a) :=contDiff_const.mul (hφ a)
  have hψ0 (a: α) : ψ a 0= 0:=by simp [ψ,hzero]
  have hψcrit (a: α) : Qad (ψ a) 0= 0:=by
    simp only [ψ,deriv_const_mul_field,hcrit,mul_zero]
  have hψsecond0 (a: α) : Qam 2 (ψ a) 0= 2 * Qag:=by
    simp only [ψ,Qeg,hsecond0]
    field_simp [(hkpos a).ne']
  have hψsecond (a: α) (x: ℝ) (hx: x ∈ Icc (-R) R) : c≤ Qam 2 (ψ a) x:=by
    dsimp only [ψ]
    rw [Qeg,inv_mul_eq_div]
    exact (le_div_iff₀ (hkpos a)).mpr (hsecond a x hx)
  have hψM (a: α) (x: ℝ) (hx: x ∈ Icc (-R) R) : |Qam 3 (ψ a) x| ≤ M:=by
    dsimp only [ψ]
    rw [Qeg,inv_mul_eq_div,Qbl,QaD (hkpos a)]
    exact (QbT (hkpos a)).mpr (hM a x hx)
  have hu:=zQ hψ hA hR hc hπ hC₀ hC₁ hM₀
    hψ0 hψcrit hψsecond0 hψsecond hψM hAb hA'b
  have hb (a: α) : ‖(Qat (k a) : ℂ)⁻¹‖ ≤ (Qat κ)⁻¹:=by
    rw [norm_inv,norm_real,Qav,QaB (QdK _)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hκ) (Real.sqrt_le_sqrt (hk a))
  have hv:=fc hu hκ (by positivity: 0≤ (Qat κ)⁻¹) hk hb
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hv ε hε,eventually_ge_atTop (0: ℝ)] with t ht ht0
  intro a
  have he (x: ℝ) : (t*k a) * ψ a x= t * φ a x:=by
    dsimp [ψ]
    field_simp [(hkpos a).ne']
  have hs: (Qat (k a) : ℂ)⁻¹ * (Qat (t*k a) : ℂ) = (Qat t: ℂ) :=by
    rw [Real.sqrt_mul ht0,ofReal_mul]
    field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hkpos a)).ne']
  have hh:=ht a
  simp_rw [he] at hh
  simpa only [← QbU,hs] using hh
lemma uN {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    {k: α→ ℝ} (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {R c κ C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hκ: 0 < κ) (hk: ∀ a,κ≤ k a)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hcrit: ∀ a,Qad (φ a) 0= 0)
    (hsecond0: ∀ a,Qam 2 (φ a) 0= 2 * Qag * k a)
    (hsecond: ∀ a x,x ∈ Icc (-R) R→ c*k a≤ Qam 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc (-R) R→ |Qam 3 (φ a) x| ≤ M*k a)
    (hAb: ∀ a x,x ∈ Icc (-R) R→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (-R) R→ ‖Qad (A a) x‖ ≤ C₁) :
    QbA (fun t: ℝ=>fun a=>(Qat t: ℂ) *
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))) -
      Qah (I * (t * φ a 0: ℝ)) * ((Qat (k a) : ℂ)⁻¹ *
        (A a 0 * Qah ((Qag: ℂ) / 4 * I))))
      (fun _=>0) atTop:=by
  let ψ: α→ ℝ→ ℝ:=fun a x=>φ a x - φ a 0
  have hψ (a: α) : Qab ℝ 3 (ψ a) :=(hφ a).sub QaY
  have hψD (a: α) : Qad (ψ a) 0= 0:=by
    dsimp only [ψ]; rw [deriv_sub_const,hcrit]
  have hψDD (a: α) (n: ℕ) (hn: 0 < n) (x: ℝ) :
      Qam n (ψ a) x= Qam n (φ a) x:=by
    simpa only [ψ,Qcd,QbR] using
      (iteratedDeriv_const_add (f:=φ a) (x:=x) hn (-φ a 0))
  have hu:=qS hψ hA hR hc hπ hκ hk hC₀ hC₁ hM₀
    (fun a=>Qcw _) hψD (by simpa only [hψDD _ 2 (by norm_num)] using hsecond0)
    (by simpa only [hψDD _ 2 (by norm_num)] using hsecond)
    (by simpa only [hψDD _ 3 (by norm_num)] using hM) hAb hA'b
  have hi (a: α) (t: ℝ) :
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))) =
      Qah (I * (t * φ a 0: ℝ)) *
        (∫ x in -R..R,A a x * Qah (I * (t * ψ a x: ℝ))) :=by
    rw [← Qcg]
    apply Qef
    intro x _
    dsimp only
    rw [show Qah (I * (t * φ a 0: ℝ)) *
      (A a x * Qah (I * (t * ψ a x: ℝ))) = A a x *
        (Qah (I * (t * φ a 0: ℝ)) * Qah (I * (t * ψ a x: ℝ))) by ring,
      ← Qed]
    congr 2
    dsimp [ψ]
    push_cast
    ring
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with t ht
  intro a
  rw [dist_comm,QbX,hi]
  have he: (Qat t: ℂ) * (Qah (I * (t * φ a 0: ℝ)) *
        (∫ x in -R..R,A a x * Qah (I * (t * ψ a x: ℝ)))) -
      Qah (I * (t * φ a 0: ℝ)) * ((Qat (k a) : ℂ)⁻¹ *
        (A a 0 * Qah ((Qag: ℂ)/4*I))) =
      Qah (I * (t * φ a 0: ℝ)) * ((Qat t: ℂ) *
        (∫ x in -R..R,A a x * Qah (I * (t * ψ a x: ℝ))) -
        (Qat (k a) : ℂ)⁻¹ * (A a 0 * Qah ((Qag: ℂ)/4*I))) :=by ring
  rw [he,QaC,QaT I,QdI,QaZ]
  simpa only [Qcl,norm_sub_rev] using ht a
lemma jG {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {l u: α→ ℝ} {r C₀ C₁ D: ℝ} (hr: 0 < r) (hC₀: 0≤ C₀) (hC₁: 0≤ C₁)
    (hlu: ∀ a,l a≤ u a) (hD: ∀ a,u a - l a≤ D)
    (hsecond: ∀ a x,x ∈ Icc (l a) (u a) → 0≤ Qam 2 (φ a) x)
    (hsep: ∀ a x,x ∈ Icc (l a) (u a) → r≤ |Qad (φ a) x|)
    (hAb: ∀ a x,x ∈ Icc (l a) (u a) → ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (l a) (u a) → ‖Qad (A a) x‖ ≤ C₁) :
    QbA (fun t: ℝ=>fun a=>(Qat t: ℂ) *
      (∫ x in l a..u a,A a x * Qah (I * (t * φ a x: ℝ))))
      (fun _=>0) atTop:=by
  have hbound (a: α) {t: ℝ} (ht: 0 < t) :
      ‖(Qat t: ℂ) * (∫ x in l a..u a,A a x * Qah (I * (t * φ a x: ℝ)))‖ ≤
        ((4*C₀+D*C₁)/r) / Qat t:=by
    have hq: Qab ℝ 2 (Qad (φ a)) :=by
      simpa using ((hφ a).of_le (by norm_num: (2: Qae ℕ∞)+1≤ 3)).deriv'
    have hh:=pJ (hlu a) ht.ne' hr hC₀ hC₁
      (φ:=φ a) (q:=Qad (φ a)) (q' :=Qad (Qad (φ a))) (A:=A a) (A' :=Qad (A a))
      (fun x _=>((hφ a).differentiable (by norm_num) x).hasDerivAt)
      (fun x _=>(hq.differentiable (by norm_num) x).hasDerivAt)
      (fun x _=>((hA a).differentiable (by norm_num) x).hasDerivAt)
      (hq.continuous_deriv (by norm_num)).continuousOn
      ((hA a).continuous_deriv (by norm_num)).continuousOn
      (by simpa only [QcU,Qdo,Qeh] using hsecond a)
      (hsep a) (hAb a) (hA'b a)
    rw [QaC,norm_real,Qav,QaB (QdK t)]
    calc
      _≤ Qat t * ((4*C₀+(u a-l a)*C₁)/(|t| * r)) :=
        QaF hh (QdK t)
      _≤ Qat t * ((4*C₀+D*C₁)/(t*r)) :=by
        rw [QaD ht]
        gcongr
        exact hD a
      _= _:=by
        have hs:=Real.sq_sqrt ht.le
        have hs0:=(Real.sqrt_pos.mpr ht).ne'
        field_simp
        rw [hs]
        ring
  have hlim:=Real.tendsto_sqrt_atTop.const_div_atTop ((4*C₀+D*C₁)/r)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (Qdr hε),eventually_gt_atTop (0: ℝ)] with t ht ht0
  intro a
  rw [dist_zero_left]
  exact (hbound a ht0).trans_lt ht
lemma sT {q: ℝ→ ℝ} {l u v c: ℝ}
    (hq: QcC ℝ q) (hv: v ∈ Icc l u) (hqv: q v= 0)
    (hc: ∀ x ∈ Icc l u,c≤ Qad q x) :
    ∀ x ∈ Icc l u,c * |x-v| ≤ |q x| :=by
  intro x hx
  have h:=(QbW l u).mul_sub_le_image_sub_of_le_deriv
    hq.continuous.continuousOn hq.differentiableOn
    (fun x hx=>hc x (Qbo hx))
  rcases le_total v x with hp | hn
  · have hh:=h v hv x hx hp
    rw [hqv,QaQ] at hh
    rw [QaB (sub_nonneg.mpr hp)]
    exact hh.trans (Qbx _)
  · have hh:=h x hx v hv hn
    rw [hqv,zero_sub, ← neg_sub x v,mul_neg] at hh
    rw [QcN (sub_nonpos.mpr hn)]
    simpa only [mul_neg] using hh.trans (neg_le_abs _)
lemma jN {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    {k v: α→ ℝ} (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {l u R c κ C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hκ: 0 < κ) (hk: ∀ a,κ≤ k a)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hv: ∀ a,l+R≤ v a∧ v a≤ u-R)
    (hcrit: ∀ a,Qad (φ a) (v a) = 0)
    (hsecond0: ∀ a,Qam 2 (φ a) (v a) = 2 * Qag * k a)
    (hsecond: ∀ a x,x ∈ Icc l u→ c*k a≤ Qam 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc l u→ |Qam 3 (φ a) x| ≤ M*k a)
    (hAb: ∀ a x,x ∈ Icc l u→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc l u→ ‖Qad (A a) x‖ ≤ C₁) :
    QbA (fun t: ℝ=>fun a=>(Qat t: ℂ) *
      (∫ x in l..u,A a x * Qah (I * (t * φ a x: ℝ))) -
      Qah (I * (t * φ a (v a) : ℝ)) * ((Qat (k a) : ℂ)⁻¹ *
        (A a (v a) * Qah ((Qag: ℂ) / 4 * I))))
      (fun _=>0) atTop:=by
  let ψ: α→ ℝ→ ℝ:=fun a x=>φ a (x+v a)
  let B: α→ ℝ→ ℂ:=fun a x=>A a (x+v a)
  have hψ (a: α) : Qab ℝ 3 (ψ a) :=(hφ a).comp (contDiff_id.add QaY)
  have hB (a: α) : Qab ℝ 2 (B a) :=(hA a).comp (contDiff_id.add QaY)
  have hi (a: α) (x: ℝ) (hx: x ∈ Icc (-R) R) : x+v a ∈ Icc l u:=by
    constructor <;> have:=hv a <;> rcases hx with ⟨hx₁,hx₂⟩ <;> linarith
  have hcenter:=uN hψ hB hR hc hπ hκ hk hC₀ hC₁ hM₀
    (by intro a; simpa only [ψ,deriv_comp_add_const,Qba] using hcrit a)
    (by intro a; simpa only [ψ,QeD,Qba] using hsecond0 a)
    (by intro a x hx; simpa only [ψ,QeD] using hsecond a (x+v a) (hi a x hx))
    (by intro a x hx; simpa only [ψ,QeD] using hM a (x+v a) (hi a x hx))
    (by intro a x hx; exact hAb a (x+v a) (hi a x hx))
    (by intro a x hx; simpa only [B,deriv_comp_add_const] using hA'b a (x+v a) (hi a x hx))
  have htt (a: α) (t: ℝ) : (∫ x in -R..R,B a x * Qah (I * (t * ψ a x: ℝ))) =
      ∫ x in v a-R..v a+R,A a x * Qah (I * (t * φ a x: ℝ)) :=by
    simpa only [B,ψ,neg_add_eq_sub,QbR R (v a)] using
      intervalIntegral.integral_comp_add_right (a:= -R) (b:=R)
        (fun x=>A a x * Qah (I * (t * φ a x: ℝ))) (v a)
  simp_rw [htt] at hcenter
  have hpos (a: α) (x: ℝ) (hx: x ∈ Icc l u) : 0≤ Qam 2 (φ a) x:=
    (Qbp hc (hκ.trans_le (hk a))).le.trans (hsecond a x hx)
  have hco (a: α) (x: ℝ) (hx: x ∈ Icc l u) : c*κ*|x-v a| ≤ |Qad (φ a) x| :=by
    apply sT
      (((hφ a).deriv' : Qab ℝ 2 (Qad (φ a))).differentiable (by norm_num))
      (c:=c*κ) (v:=v a) (by constructor <;> have:=hv a <;> linarith) (hcrit a) _ x hx
    intro y hy
    have:=(QaF (hk a) hc.le).trans (hsecond a y hy)
    simpa only [QcU,Qdo,Qeh] using this
  have hleftsub (a: α) : Icc l (v a-R) ⊆ Icc l u:=
    Icc_subset_Icc Qbf (by have:=hv a; linarith)
  have hrightsub (a: α) : Icc (v a+R) u ⊆ Icc l u:=
    Icc_subset_Icc (by have:=hv a; linarith) Qbf
  have hleft:=jG hφ hA (Qbp (Qbp hc hκ) hR) hC₀ hC₁
    (l:=fun _=>l) (u:=fun a=>v a-R) (D:=u-l)
    (by intro a; have:=hv a; linarith) (by intro a; have:=hv a; linarith)
    (fun a x hx=>hpos a x (hleftsub a hx))
    (by intro a x hx
        apply le_trans _ (hco a x (hleftsub a hx))
        apply QaF _ (Qbp hc hκ).le
        rw [QcN (by rcases hx with ⟨h₁,h₂⟩; linarith)]
        rcases hx with ⟨h₁,h₂⟩; linarith)
    (fun a x hx=>hAb a x (hleftsub a hx)) (fun a x hx=>hA'b a x (hleftsub a hx))
  have hright:=jG hφ hA (Qbp (Qbp hc hκ) hR) hC₀ hC₁
    (l:=fun a=>v a+R) (u:=fun _=>u) (D:=u-l)
    (by intro a; have:=hv a; linarith) (by intro a; have:=hv a; linarith)
    (fun a x hx=>hpos a x (hrightsub a hx))
    (by intro a x hx
        apply le_trans _ (hco a x (hrightsub a hx))
        apply QaF _ (Qbp hc hκ).le
        rw [QaB (by rcases hx with ⟨h₁,h₂⟩; linarith)]
        rcases hx with ⟨h₁,h₂⟩; linarith)
    (fun a x hx=>hAb a x (hrightsub a hx)) (fun a x hx=>hA'b a x (hrightsub a hx))
  convert (hleft.add hcenter).add hright using 1
  · ext t a
    dsimp only [Pi.add_apply,B,ψ,Qba]
    have hF: Qac (fun x=>A a x * Qah (I * (t * φ a x: ℝ))) :=by fun_prop
    have hs:=QdG
      (hF.intervalIntegrable (μ:=volume) (a:=l) (b:=v a-R))
      (hF.intervalIntegrable (μ:=volume) (a:=v a-R) (b:=v a+R))
    have hs' :=QdG
      (hF.intervalIntegrable (μ:=volume) (a:=l) (b:=v a+R))
      (hF.intervalIntegrable (μ:=volume) (a:=v a+R) (b:=u))
    rw [← hs', ← hs]
    ring_nf
  · ext a; simp
lemma zL {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    {v: α→ ℝ} (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {l u R d D C₀ C₁ M: ℝ} (hR: 0 < R) (hd: 0 < d) (hdD: d≤ D)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hv: ∀ a,l+R≤ v a∧ v a≤ u-R)
    (hcrit: ∀ a,Qad (φ a) (v a) = 0)
    (hsecond: ∀ a x,x ∈ Icc l u→ d≤ Qam 2 (φ a) x)
    (hupper: ∀ a x,x ∈ Icc l u→ Qam 2 (φ a) x≤ D)
    (hM: ∀ a x,x ∈ Icc l u→ |Qam 3 (φ a) x| ≤ M)
    (hAb: ∀ a x,x ∈ Icc l u→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc l u→ ‖Qad (A a) x‖ ≤ C₁) :
    QbA (fun t: ℝ=>fun a=>(Qat t: ℂ) *
      (∫ x in l..u,A a x * Qah (I * (t * φ a x: ℝ))) -
      Qah (I * (t * φ a (v a) : ℝ)) *
        ((Qat (Qam 2 (φ a) (v a) / (2*Qag)) : ℂ)⁻¹ *
          (A a (v a) * Qah ((Qag: ℂ) / 4 * I))))
      (fun _=>0) atTop:=by
  have hπ: 0 < 2*Qag:=by positivity
  have hD: 0 < D:=hd.trans_le hdD
  have hv' (a: α) : v a ∈ Icc l u:=by
    constructor <;> have:=hv a <;> linarith
  let k: α→ ℝ:=fun a=>Qam 2 (φ a) (v a)/(2*Qag)
  have hk (a: α) : d/(2*Qag) ≤ k a:=
    Qdk (hsecond a (v a) (hv' a)) hπ.le
  have hk' (a: α) : k a≤ D/(2*Qag) :=
    Qdk (hupper a (v a) (hv' a)) hπ.le
  refine jN hφ hA hR (c:=d*(2*Qag)/D)
    (QbJ (Qbp hd hπ) hD) ?_ (QbJ hd hπ) hk hC₀ hC₁
    (M:=M/(d/(2*Qag))) (Qdn hM₀ (QbJ hd hπ).le) hv hcrit ?_ ?_ ?_ hAb hA'b
  · exact (QbT hD).mpr (by nlinarith)
  · intro a
    field_simp
  · intro a x hx
    calc
      d*(2*Qag)/D*k a≤ d*(2*Qag)/D*(D/(2*Qag)) :=
        QaF (hk' a) (by positivity)
      _= d:=by field_simp
      _≤ _:=hsecond a x hx
  · intro a x hx
    apply (hM a x hx).trans
    calc
      M= (M/(d/(2*Qag)))*(d/(2*Qag)) :=by field_simp
      _≤ _:=QaF (hk a) (by positivity)
lemma vN {Φ: ℝ→ ℝ} (hΦ: QcC ℝ Φ) (s x: ℝ) :
    Qad (fun x=> Φ x-s*x) x= Qad Φ x-s:=by
  rw [deriv_fun_sub (f:= Φ) (g:=fun x=>s*x) (hΦ x) (by fun_prop)]
  simp
lemma uF {Φ: ℝ→ ℝ} {n: ℕ}
    (hΦ: Qab ℝ n Φ) (hn: 2≤ n) (s x: ℝ) :
    Qam n (fun x=> Φ x-s*x) x= Qam n Φ x:=by
  rw [iteratedDeriv_fun_sub (f:= Φ) (g:=fun x=>s*x) hΦ.contDiffAt (by fun_prop)]
  have hl: Qam n (fun x: ℝ=>s*x) x= 0:=by
    calc
      _= s * Qam n (id: ℝ→ ℝ) x:=Qeg s id
      _= 0:=by simp [iteratedDeriv_id,show n ≠ 0 by omega,show n ≠ 1 by omega]
  rw [hl,QaQ]
def aD (Φ: ℝ→ ℝ) (A: ℝ→ ℂ) (l u s t: ℝ) : ℂ:=
  if s ∈ Icc (Qad Φ l) (Qad Φ u) then
    let v:=Qds (Qad Φ) (Icc l u) s
    Qah (I * (t*(Φ v-s*v) : ℝ)) *
      ((Qat (Qam 2 Φ v/(2*Qag)) : ℂ)⁻¹ *
        (A v * Qah ((Qag: ℂ)/4*I)))
  else 0
lemma aM {Φ: ℝ→ ℝ} (hΦ: Qab ℝ 2 Φ)
    {a b: ℝ} (hab: a≤ b) {s: ℝ} (hs: s ∈ Icc (Qad Φ a) (Qad Φ b)) :
    Qds (Qad Φ) (Icc a b) s ∈ Icc a b∧
      Qad Φ (Qds (Qad Φ) (Icc a b) s) = s:=by
  have hh:=intermediate_value_Icc hab (hΦ.continuous_deriv (by norm_num)).continuousOn hs
  exact Function.invFunOn_pos hh
lemma rH {A: ℝ→ ℂ} {a b: ℝ}
    (hA: QaS A ⊆ Ioc a b) (Φ: ℝ→ ℝ) (t: ℝ) :
    (∫ x in a..b,A x * Qah (I * (t*Φ x: ℝ))) =
      ∫ x,A x * Qah (I * (t*Φ x: ℝ)) :=by
  apply QeC
  intro x hx
  apply hA
  exact (mul_ne_zero_iff.mp hx).1
lemma zP {α: Type*} {Φ: ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hΦ: Qab ℝ 3 Φ) (hA: ∀ a,Qab ℝ 2 (A a))
    {a b R d C₀ C₁: ℝ} (hab: a≤ b) (hR: 0 < R) (hd: 0 < d)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁)
    (hsecond: ∀ x ∈ Icc (a-2*R) (b+2*R),d≤ Qam 2 Φ x)
    (hAb: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖Qad (A z) x‖ ≤ C₁)
    (hsupp: ∀ z,QaS (A z) ⊆ Ioc a b) :
    QbA (fun t: ℝ=>fun p: α ×
      {s: ℝ // s ∉ Icc (Qad Φ (a-R)) (Qad Φ (b+R))} =>
      (Qat t: ℂ) * (∫ x,A p.1 x * Qah (I * (t*(Φ x-p.2.val*x) : ℝ))))
        (fun _=>0) atTop:=by
  let β:=α × {s: ℝ // s ∉ Icc (Qad Φ (a-R)) (Qad Φ (b+R))}
  let φ: β→ ℝ→ ℝ:=fun p x=> Φ x-p.2.val*x
  let B: β→ ℝ→ ℂ:=fun p=>A p.1
  have hφ (p: β) : Qab ℝ 3 (φ p) :=hΦ.sub (contDiff_const.mul Qbm)
  have hB (p: β) : Qab ℝ 2 (B p) :=hA p.1
  have hi: Icc a b ⊆ Icc (a-2*R) (b+2*R) :=by
    apply Icc_subset_Icc <;> linarith
  have hq: QcC ℝ (Qad Φ) :=
    (hΦ.deriv' : Qab ℝ 2 (Qad Φ)).differentiable (by norm_num)
  have hmv:=(QbW (a-2*R) (b+2*R)).mul_sub_le_image_sub_of_le_deriv
    hq.continuous.continuousOn hq.differentiableOn
    (fun x hx=>show d≤ Qad (Qad Φ) x from by
      simpa only [QcU,Qdo,Qeh] using
        hsecond x (Qbo hx))
  have hlo: a-R ∈ Icc (a-2*R) (b+2*R) :=by constructor <;> linarith
  have hhi: b+R ∈ Icc (a-2*R) (b+2*R) :=by constructor <;> linarith
  have hsep (p: β) (x: ℝ) (hx: x ∈ Icc a b) : d*R≤ |Qad (φ p) x| :=by
    rw [vN (hΦ.differentiable (by norm_num))]
    have hp:=p.2.property
    simp only [mem_Icc,not_and_or,not_le] at hp
    rcases hp with hp | hp
    · have hm:=hmv (a-R) hlo x (hi hx) (by rcases hx with ⟨h₁,h₂⟩; linarith)
      have hd' : d*R≤ Qad Φ x-p.2.val:=by
        have hxx: R≤ x-(a-R) :=by rcases hx with ⟨h₁,h₂⟩; linarith
        have:=QaF hxx hd.le
        linarith
      exact hd'.trans (Qbx _)
    · have hm:=hmv x (hi hx) (b+R) hhi (by rcases hx with ⟨h₁,h₂⟩; linarith)
      have hd' : d*R≤ -(Qad Φ x-p.2.val) :=by
        have hxx: R≤ b+R-x:=by rcases hx with ⟨h₁,h₂⟩; linarith
        have:=QaF hxx hd.le
        linarith
      exact hd'.trans (neg_le_abs _)
  have hu:=jG hφ hB (Qbp hd hR) hC₀ hC₁
    (l:=fun _=>a) (u:=fun _=>b) (D:=b-a)
    (fun _=>hab) (fun _=>Qbf)
    (by intro p x hx
        rw [uF (hΦ.of_le (by norm_num)) (by norm_num)]
        exact hd.le.trans (hsecond x (hi hx))) hsep
    (fun p x hx=>hAb p.1 x (hi hx)) (fun p x hx=>hA'b p.1 x (hi hx))
  convert hu using 1
  ext t p
  rw [rH (hsupp p.1)]
lemma tT {α: Type*} {Φ: ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hΦ: Qab ℝ 3 Φ) (hA: ∀ a,Qab ℝ 2 (A a))
    {a b R d D C₀ C₁ M: ℝ} (hab: a≤ b) (hR: 0 < R) (hd: 0 < d) (hdD: d≤ D)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hsecond: ∀ x ∈ Icc (a-2*R) (b+2*R),d≤ Qam 2 Φ x)
    (hupper: ∀ x ∈ Icc (a-2*R) (b+2*R),Qam 2 Φ x≤ D)
    (hM: ∀ x ∈ Icc (a-2*R) (b+2*R), |Qam 3 Φ x| ≤ M)
    (hAb: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖Qad (A z) x‖ ≤ C₁)
    (hsupp: ∀ z,QaS (A z) ⊆ Ioc a b) :
    QbA (fun t: ℝ=>fun p: α ×
      {s: ℝ // s ∈ Icc (Qad Φ (a-R)) (Qad Φ (b+R))} =>
      (Qat t: ℂ) * (∫ x,A p.1 x * Qah (I * (t*(Φ x-p.2.val*x) : ℝ))) -
        aD Φ (A p.1) (a-R) (b+R) p.2.val t)
        (fun _=>0) atTop:=by
  let β:=α × {s: ℝ // s ∈ Icc (Qad Φ (a-R)) (Qad Φ (b+R))}
  let φ: β→ ℝ→ ℝ:=fun p x=> Φ x-p.2.val*x
  let B: β→ ℝ→ ℂ:=fun p=>A p.1
  let v: β→ ℝ:=fun p=>Qds (Qad Φ) (Icc (a-R) (b+R)) p.2.val
  have hv (p: β) : v p ∈ Icc (a-R) (b+R) ∧ Qad Φ (v p) = p.2.val:=
    aM (hΦ.of_le (by norm_num)) (by linarith) p.2.property
  have hφ (p: β) : Qab ℝ 3 (φ p) :=hΦ.sub (contDiff_const.mul Qbm)
  have hB (p: β) : Qab ℝ 2 (B p) :=hA p.1
  have h2 (p: β) (x: ℝ) : Qam 2 (φ p) x= Qam 2 Φ x:=
    uF (hΦ.of_le (by norm_num)) (by norm_num) p.2.val x
  have h3 (p: β) (x: ℝ) : Qam 3 (φ p) x= Qam 3 Φ x:=
    uF hΦ (by norm_num) p.2.val x
  have hu:=zL hφ hB hR hd hdD hC₀ hC₁ hM₀
    (l:=a-2*R) (u:=b+2*R) (v:=v)
    (by intro p; constructor <;> have:=(hv p).1 <;> rcases this with ⟨h₁,h₂⟩ <;> linarith)
    (by intro p; rw [vN (hΦ.differentiable (by norm_num)), (hv p).2,Qcw])
    (by intro p x hx; rw [h2]; exact hsecond x hx)
    (by intro p x hx; rw [h2]; exact hupper x hx)
    (by intro p x hx; rw [h3]; exact hM x hx)
    (fun p x hx=>hAb p.1 x hx) (fun p x hx=>hA'b p.1 x hx)
  have hs (p: β) : QaS (B p) ⊆ Ioc (a-2*R) (b+2*R) :=by
    intro x hx
    have hh:=hsupp p.1 hx
    constructor <;> rcases hh with ⟨h₁,h₂⟩ <;> linarith
  simp_rw [rH (hs _),h2] at hu
  convert hu using 1
  ext t p
  simp only [aD,if_pos p.2.property]
  rfl
lemma kN {α: Type*} {Φ: ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hΦ: Qab ℝ 3 Φ) (hA: ∀ a,Qab ℝ 2 (A a))
    {a b R d D C₀ C₁ M: ℝ} (hab: a≤ b) (hR: 0 < R) (hd: 0 < d) (hdD: d≤ D)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hsecond: ∀ x ∈ Icc (a-2*R) (b+2*R),d≤ Qam 2 Φ x)
    (hupper: ∀ x ∈ Icc (a-2*R) (b+2*R),Qam 2 Φ x≤ D)
    (hM: ∀ x ∈ Icc (a-2*R) (b+2*R), |Qam 3 Φ x| ≤ M)
    (hAb: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖Qad (A z) x‖ ≤ C₁)
    (hsupp: ∀ z,QaS (A z) ⊆ Ioc a b) :
    QbA (fun t: ℝ=>fun p: α × ℝ=>
      (Qat t: ℂ) * (∫ x,A p.1 x * Qah (I * (t*(Φ x-p.2*x) : ℝ))) -
        aD Φ (A p.1) (a-R) (b+R) p.2 t)
        (fun _=>0) atTop:=by
  have hin:=tT hΦ hA hab hR hd hdD hC₀ hC₁ hM₀
    hsecond hupper hM hAb hA'b hsupp
  have hout:=zP hΦ hA hab hR hd hC₀ hC₁ hsecond hAb hA'b hsupp
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hin ε hε,
    Metric.tendstoUniformly_iff.mp hout ε hε] with t ht₁ ht₂
  intro p
  by_cases hp: p.2 ∈ Icc (Qad Φ (a-R)) (Qad Φ (b+R))
  · exact ht₁ (p.1, ⟨p.2,hp⟩)
  · simpa only [aD,if_neg hp,QaQ] using ht₂ (p.1, ⟨p.2,hp⟩)
lemma oX {Φ: ℝ→ ℝ} {A: ℝ→ ℂ} {l u s t: ℝ}
    (hs: s ∈ Icc (Qad Φ l) (Qad Φ u)) :
    ‖aD Φ A l u s t‖ =
      (Qat (Qam 2 Φ (Qds (Qad Φ) (Icc l u) s) /
        (2*Qag)))⁻¹ * ‖A (Qds (Qad Φ) (Icc l u) s)‖ :=by
  simp only [aD,if_pos hs,QaC,norm_inv]
  simp [Complex.norm_exp,mul_re,Qav,QaB (QdK _)]
end PkT
end
end
end OAI
namespace OAI
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology
namespace PkT
lemma iJ {Ω: Type*} [Qcx Ω]
    [FirstCountableTopology Ω] [LocallyCompactSpace Ω]
    {f: Ω→ Qaa→ ℂ} (hf: Qac f.uncurry) (j: ℤ) :
    Qac (fun a=>Qax (f a) j) :=by
  have hh: Qac (fun p: Ω × Qaa=>Qal (-j) p.2*f p.1 p.2) :=
    ((Qal (-j)).continuous.comp Qbi).mul hf
  simpa only [Qax,QaK,setIntegral_univ] using
    (QcV (μ:=Qaf)
      (f:=fun a θ=>Qal (-j) θ*f a θ) hh QbB)
def uB (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (a θ: Qaa) : ℂ:=
  A (θ,a)*Qal m (H θ)
def iA (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (j: ℤ) (a: Qaa) : ℂ:=
  Qax (uB m H A a) j
def sB (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ)
    (χ: ℤ→ Qaa→ ℝ) (ψ: Qaa→ ℝ) (x: dA) : ℂ:=
  ∑ j ∈ S, (ψ x.2.1:ℂ)*(χ j x.2.1:ℂ)*iA m H A j x.2.1*
    Qal m x.2.2*Qal j x.1
lemma jC {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A) :
    Qac (uB m H A).uncurry:=by
  exact (hA.comp QcW).mul ((Qal m).continuous.comp (hH.comp Qbi))
lemma eB {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A) (j: ℤ) :
    Qac (iA m H A j) :=
  iJ (jC hH hA) j
lemma kW (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (x: dA) :
    kA m A ((aB H).symm x) =
      uB m H A x.2.1 x.1*Qal m x.2.2:=by
  change A (x.1,x.2.1)*Qal m (x.2.2-(-H x.1)) =
    (A (x.1,x.2.1)*Qal m (H x.1))*Qal m x.2.2
  simp only [sub_neg_eq_add,QdE,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  ring
lemma uT (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ)
    (χ: ℤ→ Qaa→ ℝ) (ψ: Qaa→ ℝ) (x: dA) :
    ‖(ψ x.2.1:ℂ)*kA m A ((aB H).symm x)-
      sB m H A S χ ψ x‖^2=
    ψ x.2.1^2*‖uB m H A x.2.1 x.1-
      ∑ j ∈ S, (χ j x.2.1:ℂ)*iA m H A j x.2.1*Qal j x.1‖^2:=by
  rw [kW]
  have he: (ψ x.2.1:ℂ)*
      (uB m H A x.2.1 x.1*Qal m x.2.2)-
      sB m H A S χ ψ x=
      (ψ x.2.1:ℂ)*Qal m x.2.2*(uB m H A x.2.1 x.1-
        ∑ j ∈ S, (χ j x.2.1:ℂ)*iA m H A j x.2.1*Qal j x.1) :=by
    unfold sB
    rw [QbG,QcJ]
    congr 1
    · ring
    · apply Qbg rfl
      intro j _; ring
  rw [he,QaC,QaC,show ‖Qal m x.2.2‖ = 1 from QbY _,QaN,
    QbH,QbQ,Qav,sq_abs]
lemma lO {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A)
    (S: Finset ℤ) (χ: ℤ→ Qaa→ ℝ) (hχ: ∀ j,Qac (χ j))
    (ψ: Qaa→ ℝ) (hψ: Qac ψ) :
    (∫ x: dA,
      ‖(ψ x.2.1:ℂ)*kA m A ((aB H).symm x)-
        sB m H A S χ ψ x‖^2 ∂fA) =
    ∫ a: Qaa,ψ a^2*(∫ θ: Qaa,
      ‖uB m H A a θ-
        ∑ j ∈ S, (χ j a:ℂ)*iA m H A j a*Qal j θ‖^2
          ∂Qaf) ∂Qaf:=by
  let E: Qaa→ Qaa→ ℝ:=fun a θ=>ψ a^2*
    ‖uB m H A a θ-
      ∑ j ∈ S, (χ j a:ℂ)*iA m H A j a*Qal j θ‖^2
  have hE: Qac E.uncurry:=by
    apply ((hψ.comp QaA).pow 2).mul
    apply Continuous.pow
    apply Continuous.norm
    apply (jC hH hA).sub
    apply QaE
    intro j _hj
    exact (((Complex.continuous_ofReal.comp (hχ j)).comp QaA).mul
      ((eB hH hA j).comp QaA)).mul
      ((Qal j).continuous.comp Qbi)
  simp_rw [uT]
  change (∫ x: dA,E x.2.1 x.1 ∂fA) = _
  have hit: Integrable (fun x: dA=>E x.2.1 x.1) fA:=
    (hE.comp (continuous_snd.fst.prodMk QaA)).integrable_of_hasCompactSupport
      (Qap _)
  rw [integral_prod _ hit]
  have hinner (θ: Qaa) :
      (∫ p: Qaa × Qaa,E p.1 θ ∂pA) =
        ∫ a: Qaa,E a θ ∂Qaf:=by
    rw [integral_prod]
    · simp
    · exact (hE.comp (continuous_fst.prodMk Qbv)).integrable_of_hasCompactSupport
        (Qap _)
  simp_rw [hinner]
  rw [integral_integral_swap]
  · congr 1; funext a
    exact integral_const_mul _ _
  · exact (hE.comp QcW).integrable_of_hasCompactSupport
      (Qap _)
end PkT
namespace PkT
lemma fP {m j: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} {a: Qaa} {o: ℝ}
    {H₀: ℝ→ ℝ} {A₀: ℝ→ ℂ}
    (hH: ∀ x: ℝ,H (x: Qaa) = (H₀ x: Qaa))
    (hA: ∀ x ∈ Ioc o (o+1),A ((x: Qaa),a) = A₀ x)
    (hAs: QaS A₀ ⊆ Ioc o (o+1)) :
    iA m H A j a=
      ∫ x: ℝ,A₀ x*Qah (QcX*((2*Qag*((m:ℝ)*H₀ x-j*x)):ℝ)) :=by
  unfold iA
  rw [fourierCoeff_eq_intervalIntegral _ _ o]
  simp only [one_div,inv_one,one_smul]
  have he (x: ℝ) (hx: x ∈ Ioc o (o+1)) :
      Qal (-j) (x: Qaa) • uB m H A a (x: Qaa) =
        A₀ x*Qah (QcX*((2*Qag*((m:ℝ)*H₀ x-j*x)):ℝ)) :=by
    simp only [uB,hA x hx,hH x,QaK,fourier_coe_apply]
    simp only [QcK,div_one,QbZ]
    rw [show Qah (2*Qag*QcX*(-(j:ℂ))*(x:ℂ))*
        (A₀ x*Qah (2*Qag*QcX*(m:ℂ)*(H₀ x:ℂ))) =
        A₀ x*(Qah (2*Qag*QcX*(-(j:ℂ))*(x:ℂ))*
          Qah (2*Qag*QcX*(m:ℂ)*(H₀ x:ℂ))) by ring,
      ← Qed]
    congr 2
    push_cast
    ring
  calc
    _= ∫ x in o..o+1,A₀ x*Qah (QcX*((2*Qag*((m:ℝ)*H₀ x-j*x)):ℝ)) :=by
      rw [intervalIntegral.integral_of_le (by linarith: o≤ o+1),
        intervalIntegral.integral_of_le (by linarith: o≤ o+1)]
      exact setIntegral_congr_fun Qcm he
    _= _:=QeC (by
      intro x hx
      exact hAs (mul_ne_zero_iff.mp hx).1)
end PkT
namespace PkT
open Function
def lA (I: Set ℝ) (J g D q: ℝ→ ℝ) (y: ℝ) : ℝ:=
  (J '' I).indicator (fun y=>q (g y)/|D (g y)|) y
lemma mO {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hg: ∀ x ∈ I,g (J x) = x) {x: ℝ} (hx: x ∈ I) :
    lA I J g D q (J x) = q x/|D x| :=by
  simp only [lA,indicator_of_mem (mem_image_of_mem J hx),hg x hx]
def bA (I: Set ℝ) (J: ℝ→ ℝ) (A: ℝ→ ℂ) : ℝ→ ℝ:=
  lA I J (invFunOn J I) (Qad J) (fun u=> ‖A u‖^2)
lemma nO {Φ J: ℝ→ ℝ} {A: ℝ→ ℂ} {l u: ℝ}
    (hΦ: Qab ℝ 2 Φ) (hJ: Qac J) (hlu: l≤ u)
    (hfirst: ∀ x,Qad Φ x= 2*Qag*J x)
    (hsecond: ∀ x,Qam 2 Φ x= 2*Qag*Qad J x)
    (hpos: ∀ x ∈ Icc l u,0 < Qad J x) (s t: ℝ) :
    ‖aD Φ A l u (2*Qag*s) t‖^2= bA (Icc l u) J A s:=by
  have hk: 0 < 2*Qag:=by positivity
  have hmono: StrictMonoOn J (Icc l u) :=QcY (QbW _ _)
    hJ.continuousOn (fun x hx=>hpos x (Qbo hx))
  have himage: J '' Icc l u= Icc (J l) (J u) :=
    hJ.continuousOn.image_Icc_of_monotoneOn hlu hmono.monotoneOn
  have hsiff: 2*Qag*s ∈ Icc (Qad Φ l) (Qad Φ u) ↔ s ∈ J '' Icc l u:=by
    rw [hfirst l,hfirst u,himage]
    simp only [mem_Icc,mul_le_mul_iff_right₀ hk]
  by_cases hs: s ∈ J '' Icc l u
  · have hsΦ:=hsiff.mpr hs
    let v:=invFunOn J (Icc l u) s
    have hv: v ∈ Icc l u:=(invFunOn_pos hs).1
    have hvJ: J v= s:=(invFunOn_pos hs).2
    have hw:=aM hΦ hlu hsΦ
    have hinv: invFunOn (Qad Φ) (Icc l u) (2*Qag*s) = v:=by
      apply hmono.injOn hw.1 hv
      rw [hfirst] at hw
      exact (QdL hk.ne' hw.2).trans hvJ.symm
    have hp:=hpos v hv
    have hb: Qam 2 Φ v/(2*Qag) = Qad J v:=by
      rw [hsecond]
      field_simp
    rw [oX hsΦ,hinv,hb,QbH,inv_pow,Real.sq_sqrt hp.le]
    simp only [bA,lA,indicator_of_mem hs,QaD hp,v]
    ring
  · have hsΦ:=mt hsiff.mp hs
    simp only [aD,if_neg hsΦ,norm_zero,zero_pow (by norm_num: 2 ≠ 0),
      bA,lA,indicator_of_notMem hs]
lemma lW {P V: ℝ→ ℝ} {m: ℝ}
    (hP: QcC ℝ P) (hV: QcC ℝ V) (hPV: Qad P= V) :
    (∀ x,Qad (fun x=>2*Qag*m*P x) x= 2*Qag*(m*V x)) ∧
    (∀ x,Qam 2 (fun x=>2*Qag*m*P x) x=
      2*Qag*Qad (fun x=>m*V x) x) :=by
  have hd: Qad (fun x=>2*Qag*m*P x) = fun x=>2*Qag*m*V x:=by
    funext x
    rw [QcZ (2*Qag*m) (hP x),hPV]
  refine ⟨fun x=>by rw [hd]; ring,?_⟩
  intro x
  simp only [QcU,Qeh,hd]
  rw [QcZ (2*Qag*m) (hV x),QcZ m (hV x)]
  ring
lemma uG {f: Qaa→ ℂ} (hf: Qac f) :
    QaM (fun j: ℤ=> ‖Qax f j‖^2) :=by
  let F: C(Qaa,ℂ) := ⟨f,hf⟩
  have hh:=(hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 Qaf ℂ F)).summable
  simpa only [fourierCoeff_toLp,F,ContinuousMap.coe_mk] using hh
lemma lN {f: Qaa→ Qaa→ ℂ}
    (hf: Qac f.uncurry) :
    QaM (fun j: ℤ=> ∫ a: Qaa, ‖Qax (f a) j‖^2
      ∂Qaf) :=by
  have hfi (a: Qaa) : Qac (f a) :=hf.comp (continuous_const.prodMk QaR)
  have hj (j: ℤ) : Integrable (fun a=> ‖Qax (f a) j‖^2) Qaf:=
    ((iJ hf j).norm.pow 2).integrable_of_hasCompactSupport
      (Qap _)
  have hec: Qac (fun a: Qaa=> ∫ θ: Qaa, ‖f a θ‖^2
      ∂Qaf) :=by
    simpa only [setIntegral_univ] using
      (QcV (μ:=Qaf)
        (f:=fun a θ=> ‖f a θ‖^2) (by exact hf.norm.pow 2) QbB)
  have hei:=hec.integrable_of_hasCompactSupport (μ:=Qaf) (Qap _)
  apply summable_of_sum_le (c:= ∫ a: Qaa,
    (∫ θ: Qaa, ‖f a θ‖^2 ∂Qaf) ∂Qaf)
  · intro j
    exact integral_nonneg (fun _=>Qaw _)
  · intro S
    rw [← integral_finsetSum _ (fun j _=>hj j)]
    apply integral_mono (integrable_finsetSum S (fun j _=>hj j)) hei
    intro a
    dsimp only
    rw [← sG (hfi a)]
    exact (uG (hfi a)).sum_le_tsum S (fun _ _=>Qaw _)
lemma pK {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A) :
    QaM (fun j: ℤ=> ∫ a: Qaa, ‖iA m H A j a‖^2
      ∂Qaf) :=by
  exact lN (jC hH hA)
lemma cD {J: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hIo: Qao I) (hinj: InjOn J I) {x d: ℝ} (hx: x ∈ I)
    (hd: Qbt J d x) (hd0: d ≠ 0) :
    Qcn ℝ ((⊤:ℕ∞):Qae ℕ∞) (invFunOn J I) (J x) :=by
  let e:=hJ.contDiffAt.toOpenPartialHomeomorph J (hd.hasFDerivAt_equiv hd0) (by simp)
  have he: (e: ℝ→ ℝ) = J:=rfl
  have hxs: x ∈ e.source:=hJ.contDiffAt.mem_toOpenPartialHomeomorph_source
    (hd.hasFDerivAt_equiv hd0) (by simp)
  have hyt: J x ∈ e.target:=by simpa only [he] using e.map_source hxs
  have hix: e.symm (J x) = x:=by simpa only [he] using e.left_inv hxs
  have hi: Qcn ℝ ((⊤:ℕ∞):Qae ℕ∞) e.symm (J x) :=by
    apply e.contDiffAt_symm_deriv hd0 hyt
    · simpa only [he,hix] using hd
    · simpa only [he,hix] using hJ.contDiffAt (x:=x)
  have hnear: ∀ᶠ y in 𝓝 (J x),e.symm y ∈ I:=by
    apply hi.continuousAt.eventually
    change I ∈ 𝓝 (e.symm (J x))
    rw [hix]
    exact hIo.mem_nhds hx
  apply hi.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hyt,hnear] with y hy hyI
  have hr: J (e.symm y) = y:=by simpa only [he] using e.right_inv hy
  have hp:=invFunOn_pos (show y ∈ J '' I from ⟨e.symm y,hyI,hr⟩)
  exact hinj hp.1 hyI (hp.2.trans hr.symm)
lemma mB {J: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hIo: Qao I) (hd: ∀ x ∈ I,Qad J x ≠ 0) : Qao (J '' I) :=by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x,hx,rfl⟩
  have hdx:=(hJ.differentiable (by simp) x).hasDerivAt
  let e:=hJ.contDiffAt.toOpenPartialHomeomorph J (hdx.hasFDerivAt_equiv (hd x hx)) (by simp)
  have he: (e: ℝ→ ℝ) = J:=rfl
  have hxs: x ∈ e.source:=hJ.contDiffAt.mem_toOpenPartialHomeomorph_source
    (hdx.hasFDerivAt_equiv (hd x hx)) (by simp)
  have hyt: J x ∈ e.target:=by simpa only [he] using e.map_source hxs
  have hix: e.symm (J x) = x:=by simpa only [he] using e.left_inv hxs
  have hnear: ∀ᶠ y in 𝓝 (J x),e.symm y ∈ I:=by
    apply (e.continuousAt_symm hyt).eventually
    change I ∈ 𝓝 (e.symm (J x))
    rw [hix]
    exact hIo.mem_nhds hx
  filter_upwards [e.open_target.mem_nhds hyt,hnear] with y hy hyI
  exact ⟨e.symm y,hyI,by simpa only [he] using e.right_inv hy⟩
def kC {Ω: Type*} (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × Ω→ ℝ)
    (p: ℝ × Ω) : ℝ:=by
  classical
  exact if p.1 ∈ J '' I then F (invFunOn J I p.1,p.2)/|Qad J (invFunOn J I p.1)| else 0
lemma dK {Ω: Type*} [Qcx Ω]
    {I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × Ω→ ℝ} :
    support (kC I J F) ⊆ (fun p: ℝ × Ω=>(J p.1,p.2)) '' Qak F:=by
  rintro ⟨s,a⟩ hh
  have hs: s ∈ J '' I:=by
    by_contra hn
    exact hh (by simp [kC,hn])
  have hp:=invFunOn_pos hs
  refine ⟨(invFunOn J I s,a),Qaq F ?_,?_⟩
  · intro hz
    exact hh (by simp [kC,hs,hz])
  · simp only [hp.2]
lemma aQ {Ω: Type*} [Qcx Ω] [T2Space Ω]
    {I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × Ω→ ℝ}
    (hJ: Qac J) (hc: Qaj F) : Qaj (kC I J F) :=by
  apply QcD (hc.image (by fun_prop: Qac (fun p: ℝ × Ω=>(J p.1,p.2))))
  intro p hp
  by_contra hn
  exact hp (dK hn)
lemma gN {Ω: Type*} [Qcx Ω] [T2Space Ω]
    {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × Ω→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qac F) (hc: Qaj F) (hs: Qak F ⊆ I ×ˢ univ) :
    Qac (kC I J F) :=by
  classical
  let g:=invFunOn J I
  let M:=(fun p: ℝ × Ω=>(J p.1,p.2)) '' Qak F
  have hM: Qaz M:=hc.image (by fun_prop)
  have hzero {p: ℝ × Ω} (hp: p ∉ M) : kC I J F p= 0:=
    notMem_support.mp (fun hn=>hp (dK hn))
  have hD: Qac (Qad J) :=hJ.continuous_deriv (by simp)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp: p ∈ M
  · rcases hp with ⟨⟨x,a⟩,hx,rfl⟩
    have hxI: x ∈ I:=(hs hx).1
    have hy: J x ∈ J '' I:=mem_image_of_mem J hxI
    have hgi:=(cD hJ hIo hinj hxI
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hxI)).continuousAt
    have hge: g (J x) = x:=by
      exact hinj (invFunOn_pos hy).1 hxI (invFunOn_pos hy).2
    have hgi' : QdM (fun p: ℝ × Ω=>g p.1) (J x,a) :=
      hgi.comp_of_eq continuousAt_fst rfl
    have hin: QdM (fun p: ℝ × Ω=>(g p.1,p.2)) (J x,a) :=
      hgi'.prodMk continuousAt_snd
    have hDen: QdM (fun p: ℝ × Ω=> |Qad J (g p.1)|) (J x,a) :=
      (hD.continuousAt.comp hgi').abs
    have hquot: QdM (fun p: ℝ × Ω=>F (g p.1,p.2) / |Qad J (g p.1)|) (J x,a) :=by
      apply (hF.continuousAt.comp hin).div hDen
      simpa only [hge] using abs_ne_zero.mpr (hd x hxI)
    apply hquot.congr_of_eventuallyEq
    have hnear: ∀ᶠ p: ℝ × Ω in 𝓝 (J x,a),p.1 ∈ J '' I:=
      continuous_fst.continuousAt.eventually ((mB hJ hIo hd).mem_nhds hy)
    filter_upwards [hnear] with p hp
    simp only [kC,if_pos hp,g]
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact hzero hq
lemma jL {Ω: Type*} {C I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × Ω→ ℝ}
    (hIC: I ⊆ C) (hinj: InjOn J C) (hs: support F ⊆ I ×ˢ univ) :
    kC C J F= kC I J F:=by
  classical
  funext p
  have him: J '' I ⊆ J '' C:=image_mono hIC
  by_cases hp: p.1 ∈ J '' C
  · have hc:=invFunOn_pos hp
    by_cases hpi: p.1 ∈ J '' I
    · have hi:=invFunOn_pos hpi
      have hinv: invFunOn J C p.1= invFunOn J I p.1:=
        hinj hc.1 (hIC hi.1) (hc.2.trans hi.2.symm)
      simp [kC,hp,hpi,hinv]
    · have hz: F (invFunOn J C p.1,p.2) = 0:=by
        by_contra hn
        exact hpi ⟨_, (hs hn).1,hc.2⟩
      simp [kC,hp,hpi,hz]
  · have hpi: p.1 ∉ J '' I:=fun h=>hp (him h)
    simp [kC,hp,hpi]
lemma vT (C: Set ℝ) (J: ℝ→ ℝ)
    (A: Qaa→ ℝ→ ℂ) :
    (fun p: ℝ × Qaa=>bA C J (A p.2) p.1) =
      kC C J (fun p: ℝ × Qaa=> ‖A p.2 p.1‖^2) :=by
  classical
  funext p
  by_cases hp: p.1 ∈ J '' C <;> simp [bA,lA,kC,hp]
lemma rM {J: ℝ→ ℝ}
    {A: Qaa→ ℝ→ ℂ} {l u R: ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hA: Qac A.uncurry) (hs: ∀ a,support (A a) ⊆ Icc l u)
    (hR: 0 < R) (hd: ∀ x ∈ Icc (l-R) (u+R),0 < Qad J x) :
    Qac (fun p: ℝ × Qaa=>bA (Icc (l-R) (u+R)) J (A p.2) p.1) ∧
    Qaj (fun p: ℝ × Qaa=>bA (Icc (l-R) (u+R)) J (A p.2) p.1) :=by
  let F: ℝ × Qaa→ ℝ:=fun p=> ‖A p.2 p.1‖^2
  have hF: Qac F:=(hA.comp (continuous_snd.prodMk QaA)).norm.pow 2
  have hFs: support F ⊆ Icc l u ×ˢ (univ: Set Qaa) :=by
    intro p hp
    refine ⟨hs p.2 ?_,mem_univ _⟩
    by_contra hn
    have hz: A p.2 p.1= 0:=notMem_support.mp hn
    exact hp (by simp [F,hz])
  have hFt: Qak F ⊆ Icc l u ×ˢ (univ: Set Qaa) :=
    Qbn hFs (isClosed_Icc.prod QdN)
  have hc: Qaj F:=
    (isCompact_Icc.prod QbB).of_isClosed_subset (Qbh F) hFt
  let C:=Icc (l-R) (u+R)
  let I:=Ioo (l-R) (u+R)
  have hIC: I ⊆ C:=Ioo_subset_Icc_self
  have hinj: InjOn J C:=(QcY (QbW _ _)
    hJ.continuous.continuousOn (fun x hx=>hd x (Qbo hx))).injOn
  have hsub: Icc l u ⊆ I:=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hFtI: Qak F ⊆ I ×ˢ (univ: Set Qaa) :=
    fun p hp=> ⟨hsub (hFt hp).1,mem_univ _⟩
  have he:=jL hIC hinj (subset_trans QdZ hFtI)
  rw [vT]
  change Qac (kC C J F) ∧ Qaj (kC C J F)
  refine ⟨?_,aQ hJ.continuous hc⟩
  rw [he]
  exact gN hJ Qbr (hinj.mono hIC)
    (fun x hx=>(hd x (hIC hx)).ne') hF hc hFtI
open scoped NNReal
lemma pI {W: ℝ→ Qaa→ ℝ} (hc: Qaj W.uncurry)
    {n: ℕ} (hn: 0 < n) (e: ℝ) :
    ∃ S: Finset ℤ, ∀ j ∉ S, ∀ a,W ((j:ℝ)/n-e) a= 0:=by
  obtain ⟨R,hR⟩ :=(hc.image QaA).isBounded.subset_closedBall (0: ℝ)
  obtain ⟨K,hK⟩ :=QdO (R+|e|)
  refine ⟨Qci (-(K*n:ℤ)) (K*n),?_⟩
  intro j hj a
  by_contra hz
  have hh:=hR ⟨((j:ℝ)/n-e,a),Qaq _ hz,rfl⟩
  rw [Qda,QbX,Qav] at hh
  have hjn: (K:ℝ) < |(j:ℝ)/n| :=by
    have hk: (K*n:ℤ) < |j| :=by
      simpa only [Qcz,← abs_le,not_le] using hj
    have hk' : (K:ℝ)*n < |(j:ℝ)| :=by exact_mod_cast hk
    rw [Qbl,QaD (show (0:ℝ) < n by exact_mod_cast hn)]
    exact (lt_div_iff₀ (by exact_mod_cast hn)).mpr hk'
  have ht:=QcQ ((j:ℝ)/n-e) e
  rw [QcM] at ht
  linarith
lemma wN {W: ℝ→ Qaa→ ℝ}
    (hc: Qaj W.uncurry) {n: ℕ} (hn: 0 < n) (e: ℝ) :
    QaM (fun j: ℤ=> ∫ a: Qaa, |W ((j:ℝ)/n-e) a|
      ∂Qaf) :=by
  obtain ⟨S,hS⟩ :=pI hc hn e
  apply summable_of_ne_finset_zero (s:=S)
  intro j hj
  simp only [hS j hj,Qck,integral_zero]
lemma vG {c: ℤ→ Qaa→ ℂ}
    {W: ℝ→ Qaa→ ℝ} (hW: Qac W.uncurry)
    (hc: Qaj W.uncurry) (hcc: ∀ j,Qac (c j))
    (hcs: QaM (fun j: ℤ=> ∫ a: Qaa, ‖c j a‖^2 ∂Qaf))
    {n: ℕ} (hn: 0 < n) (e: ℝ) :
    QaM (fun j: ℤ=> ∫ a: Qaa,
      |‖c j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e) a| ∂Qaf) :=by
  have hp (j: ℤ) : Qac (fun a=>W ((j:ℝ)/n-e) a) :=
    hW.comp (continuous_const.prodMk QaR)
  have he (j: ℤ) : Integrable (fun a=> |‖c j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e) a|)
      Qaf:=
    (((hcc j).norm.pow 2).sub (continuous_const.mul (hp j))).abs.integrable_of_hasCompactSupport
      (Qap _)
  have hi (j: ℤ) : Integrable (fun a=> ‖c j a‖^2+(n:ℝ)⁻¹*|W ((j:ℝ)/n-e) a|)
      Qaf:=
    (((hcc j).norm.pow 2).add (continuous_const.mul (hp j).abs)).integrable_of_hasCompactSupport
      (Qap _)
  apply Qes (fun j=>integral_nonneg (fun a=>QaJ _))
    (f:=fun j=>(∫ a: Qaa, ‖c j a‖^2 ∂Qaf)+
      (n:ℝ)⁻¹*(∫ a: Qaa, |W ((j:ℝ)/n-e) a| ∂Qaf))
  · intro j
    rw [← integral_const_mul,← integral_add]
    · exact integral_mono (he j) (hi j) (fun a=>by
        calc
          _≤ |‖c j a‖^2|+|(n:ℝ)⁻¹*W ((j:ℝ)/n-e) a| :=abs_sub _ _
          _= _:=by rw [QaB (Qaw _),QaW,QaB (inv_nonneg.mpr (Qbb n))])
    · exact ((hcc j).norm.pow 2).integrable_of_hasCompactSupport (Qap _)
    · exact (continuous_const.mul (hp j).abs).integrable_of_hasCompactSupport (Qap _)
  · exact hcs.add ((wN hc hn e).mul_left _)
end PkT
namespace PkT
open Function
open scoped ComplexConjugate
lemma rJ (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (j: ℤ) (a: Qaa) :
    iA (-m) H (fun x=>conj (A x)) j a=
      conj (iA m H A (-j) a) :=by
  unfold iA Qax uB
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [QaK,Qbz,QbO,fourier_neg]
lemma wT (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (j: ℤ) (a: Qaa) :
    ‖iA (-m) H (fun x=>conj (A x)) j a‖ =
      ‖iA m H A (-j) a‖ :=by
  rw [rJ,Complex.norm_conj]
lemma ca (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (W: ℝ→ Qaa→ ℝ) (n: ℕ) :
    (∑' j: ℤ, ∫ a: Qaa,
      |‖iA (-m) H (fun x=>conj (A x)) j a‖^2-
        (n:ℝ)⁻¹*W (-(j:ℝ)/n) a| ∂Qaf) =
    (∑' j: ℤ, ∫ a: Qaa,
      |‖iA m H A j a‖^2-
        (n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂Qaf) :=by
  simp_rw [wT]
  simpa only [QbZ] using
    tsum_comp_neg (fun j: ℤ=> ∫ a: Qaa,
      |‖iA m H A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|
        ∂Qaf)
lemma qV {I: Set ℝ} {J: ℝ→ ℝ}
    (hinj: InjOn J I) (A: ℝ→ ℂ) (s: ℝ) :
    bA I (fun x=> -J x) (fun x=>conj (A x)) s=
      bA I J A (-s) :=by
  classical
  have hi: InjOn (fun x=> -J x) I:=fun x hx y hy he=>hinj hx hy (neg_injective he)
  by_cases hs: -s ∈ J '' I
  · obtain ⟨x,hx,hxs⟩ :=hs
    have hneg: -J x= s:=by linarith
    have hm: s ∈ (fun x=> -J x) '' I:= ⟨x,hx,hneg⟩
    have h₁: invFunOn (fun x=> -J x) I s= x:=by
      rw [← hneg]; exact hi.leftInvOn_invFunOn hx
    have h₂: invFunOn J I (-s) = x:=by
      rw [← hxs]; exact hinj.leftInvOn_invFunOn hx
    simp only [bA,lA,indicator_of_mem hm,
      indicator_of_mem (show -s ∈ J '' I from ⟨x,hx,hxs⟩),h₁,h₂,
      Complex.norm_conj]
    change ‖A x‖^2/|Qad (-J) x| = ‖A x‖^2/|Qad J x|
    rw [deriv.neg,abs_neg]
  · have hm: s ∉ (fun x=> -J x) '' I:=by
      rintro ⟨x,hx,he⟩
      exact hs ⟨x,hx,by linarith⟩
    simp only [bA,lA,indicator_of_notMem hm,indicator_of_notMem hs]
open Function
lemma abs_sub_eq_min (x y: ℝ) : |x-y| = x+y-2*min x y:=by
  rcases le_total x y with h|h <;> simp [h,QcN,QaB] <;> ring
lemma hasSum_floor_cells {h: ℤ→ ℝ} {n: ℝ} (hn: 0 < n)
    (hi: Integrable (fun s: ℝ=>n*h ⌊n*s⌋)) : HasSum h (∫ s,n*h ⌊n*s⌋) :=by
  have hi' : Integrable (fun s: ℝ=>h ⌊s⌋) :=by
    have:=(hi.comp_mul_left' (inv_ne_zero hn.ne')).div_const n
    refine this.congr (.of_forall fun s=> ?_)
    simp only [QdP hn.ne']; field_simp
  have hc (j: ℤ) : (∫ s in Ico (j:ℝ) (j+1),h ⌊s⌋) = h j:=by
    rw [setIntegral_congr_fun measurableSet_Ico (g:=fun _=>h j)
      (fun s hs=>by simp only [Int.floor_eq_iff.mpr hs]),setIntegral_const]
    simp
  have hs:=hasSum_integral_iUnion (fun j: ℤ=>measurableSet_Ico) (pairwise_disjoint_Ico_intCast ℝ)
    hi'.integrableOn
  simp only [hc,iUnion_Ico_intCast,Measure.restrict_univ] at hs
  have he: (∫ s,n*h ⌊n*s⌋) = ∫ x: ℝ,h ⌊x⌋ :=by
    rw [integral_const_mul,Measure.integral_comp_mul_left (fun s: ℝ=>h ⌊s⌋) n,
      QaD (inv_pos.mpr hn),QaK,QdP hn.ne']
  rw [he]; exact hs
lemma cell_tendsto (s: ℝ) : Tendsto (fun n: ℕ=>(⌊(n:ℝ)*s⌋ : ℝ)/n) atTop (𝓝 s) :=by
  apply QeV (g:=fun n: ℕ=>s - 1/(n:ℝ)) (h:=fun _=>s)
  · simpa using (QdQ (x:=s)).sub (tendsto_const_nhds.div_atTop
      (Qex (R:= ℝ)) : Tendsto (fun n: ℕ=>1/(n:ℝ)) atTop (𝓝 0))
  · exact QdQ
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp: 0 < (n:ℝ) :=by exact_mod_cast hn
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [QeE ((n:ℝ)*s)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [QbT (show 0 < (n:ℝ) by exact_mod_cast hn),QaT]; exact Int.floor_le _
lemma floor_scheffe {p: ℕ→ ℤ→ ℝ} {w: ℝ→ ℝ} {B S₀ S₁: ℝ}
    (hp0: ∀ n j,0≤ p n j) (hps: ∀ n,QaM (p n))
    (hpM: ∀ n, ∑' j,p n j= ∫ s,w s)
    (hw: Qac w) (hw0: ∀ s,0≤ w s) (hB: ∀ s,w s≤ B)
    (hS: ∀ s,w s ≠ 0→ s ∈ Icc S₀ S₁)
    (hpt: ∀ s,0 < w s→ Tendsto (fun n: ℕ=>(n:ℝ)*p n ⌊(n:ℝ)*s⌋) atTop (𝓝 (w s))) :
    Tendsto (fun n: ℕ=> ∑' j, |p n j-(n:ℝ)⁻¹*w (j/n)|) atTop (𝓝 0) ∧
    ∀ n: ℕ,0 < n→ QaM (fun j=> |p n j-(n:ℝ)⁻¹*w (j/n)|) ∧ ∑' j, |p n j-(n:ℝ)⁻¹*w (j/n)| ≤
      2*∫ s, (Icc S₀ (S₁+1)).indicator (fun _=>B) s:=by
  let bnd: ℝ→ ℝ:=(Icc S₀ (S₁+1)).indicator (fun _=>B)
  have hbi: Integrable bnd:=(integrableOn_const (by simp)).integrable_indicator Qdm
  let G: ℕ→ ℝ→ ℝ:=fun n s=>w (⌊(n:ℝ)*s⌋/n)
  let Hm: ℕ→ ℝ→ ℝ:=fun n s=>min ((n:ℝ)*p n ⌊(n:ℝ)*s⌋) (G n s)
  have hfl (n: ℕ) : Qai (fun s: ℝ=> ⌊(n:ℝ)*s⌋) :=
    Int.measurable_floor.comp (measurable_const_mul _)
  have hGm (n: ℕ) : Qai (G n) :=
    hw.measurable.comp ((measurable_of_countable (fun j: ℤ=>(j:ℝ))).comp (hfl n) |>.div_const _)
  have hpm (n: ℕ) : Qai (fun s: ℝ=>(n:ℝ)*p n ⌊(n:ℝ)*s⌋) :=
    ((measurable_of_countable (p n)).comp (hfl n)).const_mul _
  have hwb (s: ℝ) : w s≤ bnd s:=by
    by_cases h: w s= 0
    · rw [h]; exact QeF (fun _ _=>(hw0 s).trans (hB s)) s
    · have hs:=hS s h
      rw [show bnd s= B from indicator_of_mem (show s ∈ Icc S₀ (S₁+1) from ⟨hs.1,by linarith [hs.2]⟩) _]; exact hB s
  have hGb (n: ℕ) (hn: 0 < n) (s: ℝ) : G n s≤ bnd s:=by
    by_cases h: G n s= 0
    · rw [h]; exact QeF (fun _ _=>(hw0 0).trans (hB 0)) s
    · have hs:=hS _ h
      have hp: 0 < (n:ℝ) :=by exact_mod_cast hn
      have h1: (⌊(n:ℝ)*s⌋:ℝ)/n≤ s:=by
        rw [QbT hp,QaT]; exact Int.floor_le _
      have h2: s < (⌊(n:ℝ)*s⌋:ℝ)/n + 1:=by
        have h3: s < ((⌊(n:ℝ)*s⌋:ℝ)+1)/n:=by
          rw [lt_div_iff₀ hp,QaT]; exact QeE _
        have h4: ((⌊(n:ℝ)*s⌋:ℝ)+1)/n≤ (⌊(n:ℝ)*s⌋:ℝ)/n + 1:=by
          rw [add_div]; gcongr; rw [div_le_one hp]; exact_mod_cast hn
        linarith
      rw [show bnd s= B from indicator_of_mem (show s ∈ Icc S₀ (S₁+1) from ⟨by linarith [hs.1],by linarith [hs.2]⟩) _]
      exact hB _
  have hH0 (n: ℕ) (s: ℝ) : 0≤ Hm n s:=
    le_min (Qbq (Qbb _) (hp0 _ _)) (hw0 _)
  have hHG (n: ℕ) (s: ℝ) : Hm n s≤ G n s:=QcE _ _
  have hGi (n: ℕ) (hn: 0 < n) : Integrable (G n) :=
    hbi.mono' (hGm n).aestronglyMeasurable (.of_forall fun s=>by
      rw [Qav,QaB (hw0 _)]; exact hGb n hn s)
  have hHi (n: ℕ) (hn: 0 < n) : Integrable (Hm n) :=
    hbi.mono' ((hpm n).min (hGm n)).aestronglyMeasurable (.of_forall fun s=>by
      rw [Qav,QaB (hH0 n s)]; exact (hHG n s).trans (hGb n hn s))
  have hwi: Integrable w:=hbi.mono' hw.aestronglyMeasurable (.of_forall fun s=>by
      rw [Qav,QaB (hw0 _)]; exact hwb s)
  have hsum (n: ℕ) (hn: 0 < n) : HasSum (fun j=> |p n j-(n:ℝ)⁻¹*w (j/n)|)
      ((∫ s,w s)+(∫ s,G n s)-2*∫ s,Hm n s) :=by
    have hp: 0 < (n:ℝ) :=by exact_mod_cast hn
    have hq:=hasSum_floor_cells (h:=fun j: ℤ=>(n:ℝ)⁻¹*w (j/n)) hp
      (by simpa only [QdP hp.ne'] using hGi n hn)
    have hm:=hasSum_floor_cells (h:=fun j: ℤ=>min (p n j) ((n:ℝ)⁻¹*w (j/n))) hp
      (by simpa only [mul_min_of_nonneg _ _ hp.le,QdP hp.ne'] using hHi n hn)
    simp only [mul_min_of_nonneg _ _ hp.le,QdP hp.ne'] at hq hm
    have:=((hps n).hasSum.add hq).sub (hm.mul_left 2)
    rw [hpM n] at this
    simpa only [abs_sub_eq_min] using this
  have hlimG: Tendsto (fun n=> ∫ s,G n s) atTop (𝓝 (∫ s,w s)) :=
    tendsto_integral_filter_of_dominated_convergence bnd (.of_forall fun n=>(hGm n).aestronglyMeasurable)
      (by filter_upwards [eventually_gt_atTop 0] with n hn
          exact .of_forall fun s=>by
            rw [Qav,QaB (hw0 _)]; exact hGb n hn s) hbi
      (.of_forall fun s=>(hw.tendsto s).comp (cell_tendsto s))
  have hlimH: Tendsto (fun n=> ∫ s,Hm n s) atTop (𝓝 (∫ s,w s)) :=by
    refine tendsto_integral_filter_of_dominated_convergence bnd
      (.of_forall fun n=>((hpm n).min (hGm n)).aestronglyMeasurable)
      (by filter_upwards [eventually_gt_atTop 0] with n hn
          exact .of_forall fun s=>by
            rw [Qav,QaB (hH0 n s)]; exact (hHG n s).trans (hGb n hn s)) hbi
      (.of_forall fun s=> ?_)
    have hG:=(hw.tendsto s).comp (cell_tendsto s)
    rcases (hw0 s).lt_or_eq with h | h
    · simpa using (hpt s h).min hG
    · rw [← h] at hG ⊢
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le QdQ hG (hH0 ·  s) (hHG · s)
  refine ⟨?_,fun n hn=> ?_⟩
  · have hl:=(QdQ (x:= ∫ s,w s)).add hlimG |>.sub (hlimH.const_mul 2)
    rw [show (∫ s,w s)+(∫ s,w s)-2*(∫ s,w s) = 0 by ring] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hsum n hn).tsum_eq.symm
  · refine ⟨(hsum n hn).summable, ?_⟩
    rw [(hsum n hn).tsum_eq]
    have h1: 0≤ ∫ s,Hm n s:=integral_nonneg (hH0 n)
    have h2: (∫ s,w s) ≤ ∫ s,bnd s:=integral_mono hwi hbi hwb
    have h3: (∫ s,G n s) ≤ ∫ s,bnd s:=integral_mono (hGi n hn) hbi (hGb n hn)
    linarith
lemma moving_mass {C L: ℕ→ ℂ} {W: ℝ→ ℝ} {q: ℕ→ ℝ} {s: ℝ}
    (h: Tendsto (fun n=>C n-L n) atTop (𝓝 0)) (hq: Tendsto q atTop (𝓝 s))
    (hW: QdM W s) (hL: ∀ n, ‖L n‖^2= W (q n)) :
    Tendsto (fun n=> ‖C n‖^2) atTop (𝓝 (W s)) :=by
  have hw: Tendsto (fun n=> ‖L n‖^2) atTop (𝓝 (W s)) :=by
    simpa only [hL,Qbw] using hW.tendsto.comp hq
  have hl:=hw.sqrt
  simp only [QdJ (QaL _)] at hl
  have he: Tendsto (fun n=> ‖C n‖-‖L n‖) atTop (𝓝 0) :=by
    apply squeeze_zero_norm' _ (by simpa using h.norm)
    exact .of_forall fun n=>abs_norm_sub_norm_le _ _
  have hc:=he.add hl
  simp only [QcM,Qba] at hc
  simpa only [Real.sq_sqrt (ge_of_tendsto' hw (fun n=>Qaw _))] using hc.pow 2
lemma integral_stationaryWeight {I: Set ℝ} {J: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hI: QaX I) (hJI: QaX (J '' I))
    (hJ: ∀ x ∈ I,QbC J (Qad J x) I x) (hinj: InjOn J I)
    (hd: ∀ x ∈ I,Qad J x ≠ 0) (hs: support A ⊆ I) :
    (∫ y,bA I J A y) = ∫ x, ‖A x‖^2:=by
  unfold bA lA
  rw [integral_indicator hJI,integral_image_eq_integral_abs_deriv_smul hI hJ hinj]
  rw [setIntegral_congr_fun hI (g:=fun x=> ‖A x‖^2) (fun x hx=>by
    simp only [QaK,hinj.leftInvOn_invFunOn hx]
    field_simp [abs_ne_zero.mpr (hd x hx)])]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have: A x= 0:=by by_contra h; exact hx (hs h)
  simp [this]
lemma exactPassageCoeff_summed_positive'
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {P V: ℝ→ ℝ} {m: ℤ} {δ: ℕ→ ℝ} {H: ℕ→ Qaa→ Qaa}
    {o l u R: ℝ}
    (hm: 0 < m)
    (hH: ∀ n (x: ℝ),H n (x: Qaa) = ((n:ℝ)*(P x+δ n*x) : Qaa))
    (hA: ∀ a x,x ∈ Ioc o (o+1) → A ((x: Qaa),a) = A₀ a x)
    (hA₀: ∀ a,Qab ℝ 2 (A₀ a)) (hAc: Qac A₀.uncurry)
    (hAd: Qac (fun p: Qaa × ℝ=>Qad (A₀ p.1) p.2))
    (hsupp: ∀ a,QaS (A₀ a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hP: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) P)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (hPV: Qad P= V)
    (hd: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (hHc: ∀ n,Qac (H n)) (hAcont: Qac A) (hδt: Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n: ℕ=> ∑' j: ℤ, ∫ a: Qaa,
      |‖iA m (H n) A j a‖^2-
        (n:ℝ)⁻¹*bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
          (A₀ a) ((j:ℝ)/n)| ∂Qaf)
      atTop (𝓝 0) :=by
  let Φ: ℝ→ ℝ:=fun x=>2*Qag*(m:ℝ)*P x
  let J: ℝ→ ℝ:=fun x=>(m:ℝ)*V x
  let Ib: Set ℝ:=Icc (l-R) (u+R)
  let W: ℝ→ Qaa→ ℝ:=fun s a=>bA Ib J (A₀ a) s
  let K: Set ℝ:=Icc (l-2*R) (u+2*R)
  have hK: Qaz K:=isCompact_Icc
  have hKne: K.Nonempty:=nonempty_Icc.mpr (by linarith)
  have hΦ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Φ:=contDiff_const.mul hP
  have hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J:=contDiff_const.mul hV
  have hVd:=hV.differentiable (by simp)
  have he:=lW (m:=(m:ℝ)) (hP.differentiable (by simp)) hVd hPV
  have hIK: Ib ⊆ K:=Icc_subset_Icc (by linarith) (by linarith)
  have hJ' (x: ℝ) (hx: x ∈ K) : 0 < Qad J x:=by
    simp only [J,QcZ _ (hVd x)]
    exact Qbp (by exact_mod_cast hm) (hd x hx)
  have hpos (x: ℝ) (hx: x ∈ K) : 0 < Qam 2 Φ x:=by
    rw [he.2 x]; exact Qbp (by positivity) (hJ' x hx)
  have hinj: InjOn J Ib:=(QcY (QbW _ _) hJ.continuous.continuousOn
    (fun x hx=>hJ' x (hIK (Qbo hx)))).injOn
  have hW:=rM hJ hAc
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hR (fun x hx=>hJ' x (hIK hx))
  obtain ⟨B₀,hB₀⟩ :=hW.1.bddAbove_range_of_hasCompactSupport hW.2
  let B:=max B₀ 0
  have hB (s: ℝ) (a: Qaa) : W s a≤ B:=(hB₀ ⟨(s,a),rfl⟩).trans (QaU _ _)
  obtain ⟨S₀,hS₀⟩ :=(hW.2.image QaA).bddBelow
  obtain ⟨S₁,hS₁⟩ :=(hW.2.image QaA).bddAbove
  have hS (a: Qaa) (s: ℝ) (h: W s a ≠ 0) : s ∈ Icc S₀ S₁:=by
    have hm: s ∈ Qby '' Qak (fun p: ℝ × Qaa=>W p.1 p.2) :=
      ⟨(s,a),Qaq _ h,rfl⟩
    exact ⟨hS₀ hm,hS₁ hm⟩
  have hW0 (s: ℝ) (a: Qaa) : 0≤ W s a:=by
    exact QeF (fun _ _=>Qdn (Qaw _) (QaJ _)) s
  have hWc (a: Qaa) : Qac (fun s=>W s a) :=
    hW.1.comp (continuous_id.prodMk Qbv)
  obtain ⟨x₀,hx₀,hmin⟩ :=hK.exists_isMinOn hKne
    (hΦ.continuous_iteratedDeriv 2 (by exact WithTop.coe_le_coe.mpr le_top)).continuousOn
  obtain ⟨D,hD⟩ :=hK.exists_bound_of_continuousOn
    (hΦ.continuous_iteratedDeriv 2 (by exact WithTop.coe_le_coe.mpr le_top)).continuousOn
  obtain ⟨M,hM⟩ :=hK.exists_bound_of_continuousOn
    (hΦ.continuous_iteratedDeriv 3 (by exact WithTop.coe_le_coe.mpr le_top)).continuousOn
  obtain ⟨C₀,hC₀⟩ :=(isCompact_univ.prod hK).exists_bound_of_continuousOn hAc.continuousOn
  obtain ⟨C₁,hC₁⟩ :=(isCompact_univ.prod hK).exists_bound_of_continuousOn hAd.continuousOn
  have hst:=kN (α:=Qaa)
    (hΦ.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hA₀ hlu hR (hpos x₀ hx₀)
    (d:=Qam 2 Φ x₀) (D:=max 0 D) (C₀:=max 0 C₀) (C₁:=max 0 C₁) (M:=max 0 M)
    ((Qbx _).trans ((hD x₀ hx₀).trans (Qbc _ _)))
    (QaU _ _) (QaU _ _) (QaU _ _)
    (fun x hx=>hmin hx)
    (fun x hx=>(Qbx _).trans ((hD x hx).trans (Qbc _ _)))
    (fun x hx=>(hM x hx).trans (Qbc _ _))
    (fun a x hx=>(hC₀ (a,x) ⟨mem_univ _,hx⟩).trans (Qbc _ _))
    (fun a x hx=>(hC₁ (a,x) ⟨mem_univ _,hx⟩).trans (Qbc _ _)) hsupp
  have hcoef (n: ℕ) (hn: n ≠ 0) (j: ℤ) (a: Qaa) :
      iA m (H n) A j a= ∫ x,A₀ a x * Qah (I *
        ((n:ℝ)*(Φ x-(2*Qag*((j:ℝ)/n-(m:ℝ)*δ n))*x) : ℝ)) :=by
    rw [fP (H₀:=fun x=>(n:ℝ)*(P x+δ n*x)) (hH n) (hA a)
      ((hsupp a).trans (Ioc_subset_Ioc hlo huo))]
    have hn' : (n:ℝ) ≠ 0:=by exact_mod_cast hn
    congr 1; funext x
    rw [show 2*Qag*((m:ℝ)*((n:ℝ)*(P x+δ n*x))-j*x) =
      (n:ℝ)*(Φ x-(2*Qag*((j:ℝ)/n-(m:ℝ)*δ n))*x) by simp only [Φ]; field_simp; ring]
  have hlead (n: ℕ) (j: ℤ) (a: Qaa) :
      ‖aD Φ (A₀ a) (l-R) (u+R) (2*Qag*((j:ℝ)/n-(m:ℝ)*δ n)) n‖^2=
        W ((j:ℝ)/n-(m:ℝ)*δ n) a:=
    nO (hΦ.of_le (by exact WithTop.coe_le_coe.mpr le_top))
      hJ.continuous (by linarith) he.1 he.2 (fun x hx=>hJ' x (hIK hx)) _ _
  have hpt (a: Qaa) (s: ℝ) : Tendsto (fun n: ℕ=>
      (n:ℝ)*‖iA m (H n) A ⌊(n:ℝ)*s⌋ a‖^2) atTop (𝓝 (W s a)) :=by
    let q: ℕ→ ℝ:=fun n=>(⌊(n:ℝ)*s⌋:ℝ)/n-(m:ℝ)*δ n
    have hq: Tendsto q atTop (𝓝 s) :=by
      simpa using (cell_tendsto s).sub (hδt.const_mul (m:ℝ))
    have hlim: Tendsto (fun n: ℕ=>(Qat n: ℂ)*(∫ x,A₀ a x * Qah (I *
        ((n:ℝ)*(Φ x-(2*Qag*q n)*x) : ℝ))) -
        aD Φ (A₀ a) (l-R) (u+R) (2*Qag*q n) n) atTop (𝓝 0) :=by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Qex (R:= ℝ)).eventually
        (Metric.tendstoUniformly_iff.mp hst ε hε)] with n hn
      rw [dist_comm]; exact hn (a,2*Qag*q n)
    have hmm:=moving_mass hlim hq ((hWc a).continuousAt)
      (fun n=>by simpa [q] using hlead n ⌊(n:ℝ)*s⌋ a)
    apply hmm.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hcoef n hn.ne',QaC,QbH,QbQ,Qav,
      sq_abs,Real.sq_sqrt (Qbb _)]
  have hmass (n: ℕ) (a: Qaa) :
      HasSum (fun j: ℤ=> ‖iA m (H n) A j a‖^2) (∫ s,W s a) :=by
    have hc: Qac (uB m (H n) A a) :=
      (jC (hHc n) hAcont).comp (continuous_const.prodMk QaR)
    have hs: HasSum (fun j: ℤ=> ‖iA m (H n) A j a‖^2)
        (∫ θ, ‖uB m (H n) A a θ‖^2 ∂Qaf) :=by
      have h:=(uG hc).hasSum
      rw [sG hc] at h
      exact h
    convert hs using 1
    rw [integral_stationaryWeight Qdm
      (measurableSet_Icc.image_of_continuousOn_injOn hJ.continuous.continuousOn hinj)
      (fun x _=>((hJ.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt) hinj
      (fun x hx=>(hJ' x (hIK hx)).ne')
      ((hsupp a).trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))))]
    rw [show (Qaf: Measure Qaa) = volume by
      rw [QcS]; simp, ← UnitAddCircle.integral_preimage o]
    rw [setIntegral_congr_fun Qcm (g:=fun x=> ‖A₀ a x‖^2) (fun x hx=>by
      simp [uB,hA a x hx,QbY])]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=> ?_)).symm
    have: A₀ a x= 0:=by
      by_contra h; exact hx (Ioc_subset_Ioc hlo huo (hsupp a h))
    simp [this]
  have hsch (a: Qaa) :=floor_scheffe (p:=fun n j=> ‖iA m (H n) A j a‖^2)
    (w:=fun s=>W s a) (B:=B) (S₀:=S₀) (S₁:=S₁)
    (fun _ _=>Qaw _) (fun n=>(hmass n a).summable) (fun n=>(hmass n a).tsum_eq)
    (hWc a) (fun s=>hW0 s a) (fun s=>hB s a) (hS a) (fun s _=>hpt a s)
  let Kb: ℝ:=2*∫ s, (Icc S₀ (S₁+1)).indicator (fun _=>B) s
  let g: ℕ→ ℤ→ Qaa→ ℝ:=fun n j a=>
    |‖iA m (H n) A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|
  have hgc (n: ℕ) (j: ℤ) : Qac (g n j) :=
    (((eB (hHc n) hAcont j).norm.pow 2).sub
      (continuous_const.mul (hW.1.comp (continuous_const.prodMk QaR)))).abs
  have hEm (n: ℕ) : AEStronglyMeasurable (fun a=> ∑' j,g n j a) Qaf:=
    (Measurable.tsum (fun j=>(hgc n j).measurable)).aestronglyMeasurable
  have hEb (n: ℕ) (hn: 0 < n) (a: Qaa) : ‖∑' j,g n j a‖ ≤ Kb:=by
    rw [Qav,QaB (tsum_nonneg (fun j=>QaJ _))]
    exact ((hsch a).2 n hn).2
  have hswap: ∀ᶠ n: ℕ in atTop, (∑' j: ℤ, ∫ a,g n j a ∂Qaf) =
      ∫ a, ∑' j,g n j a ∂Qaf:=by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (hasSum_integral_of_dominated_convergence (g n) (fun j=>(hgc n j).aestronglyMeasurable)
      (fun j=> .of_forall fun a=>le_of_eq (Real.norm_of_nonneg (QaJ _)))
      (.of_forall fun a=>((hsch a).2 n hn).1)
      ((integrable_const Kb).mono' (hEm n) (.of_forall (hEb n hn)))
      (.of_forall fun a=>((hsch a).2 n hn).1.hasSum)).tsum_eq
  have hlim:=tendsto_integral_filter_of_dominated_convergence (μ:=Qaf)
    (fun _=>Kb) (.of_forall hEm) (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact .of_forall (hEb n hn)) (integrable_const Kb) (.of_forall fun a=>(hsch a).1)
  simp only [integral_zero] at hlim
  exact (hlim.congr' (hswap.mono fun n hn=>hn.symm))
open scoped ComplexConjugate
lemma cM
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {P V: ℝ→ ℝ} {m: ℤ} {δ: ℕ→ ℝ} {H: ℕ→ Qaa→ Qaa}
    {o l u R: ℝ}
    (hm: m ≠ 0)
    (hH: ∀ n (x: ℝ),H n (x: Qaa) = ((n:ℝ)*(P x+δ n*x) : Qaa))
    (hA: ∀ a x,x ∈ Ioc o (o+1) → A ((x: Qaa),a) = A₀ a x)
    (hA₀: ∀ a,Qab ℝ 2 (A₀ a)) (hAc: Qac A₀.uncurry)
    (hAd: Qac (fun p: Qaa × ℝ=>Qad (A₀ p.1) p.2))
    (hsupp: ∀ a,QaS (A₀ a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hP: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) P)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (hPV: Qad P= V)
    (hd: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (hHc: ∀ n,Qac (H n)) (hAcont: Qac A) (hδt: Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n: ℕ=> ∑' j: ℤ, ∫ a: Qaa,
      |‖iA m (H n) A j a‖^2-
        (n:ℝ)⁻¹*bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
          (A₀ a) ((j:ℝ)/n)| ∂Qaf)
      atTop (𝓝 0) :=by
  rcases lt_or_gt_of_ne hm with hm | hm
  · have hm' : 0 < -m:=neg_pos.mpr hm
    have hconjA₀ (a: Qaa) : Qab ℝ 2 (fun x=>conj (A₀ a x)) :=
      Complex.conjCLE.contDiff.comp (hA₀ a)
    have hconjAc: Qac (fun p: Qaa × ℝ=>conj (A₀ p.1 p.2)) :=
      Complex.continuous_conj.comp hAc
    have hconjAd: Qac (fun p: Qaa × ℝ=>
        Qad (fun x=>conj (A₀ p.1 x)) p.2) :=by
      simpa only [show ∀ z: ℂ,conj z= star z from fun _=>rfl,deriv.star]
        using hAd.star
    have hs:=exactPassageCoeff_summed_positive' (A:=fun x=>conj (A x))
      (A₀:=fun a x=>conj (A₀ a x)) hm' hH
      (fun a x hx=>congrArg (conj: ℂ→ ℂ) (hA a x hx))
      hconjA₀ hconjAc hconjAd
      (fun a x hx=>hsupp a (by simpa using hx))
      hlo huo hlu hR hP hV hPV hd hHc (Complex.continuous_conj.comp hAcont) hδt
    have hJ: InjOn (fun x=>(-m:ℝ)*V x) (Icc (l-R) (u+R)) :=by
      apply StrictMonoOn.injOn
      apply QcY (QbW _ _)
        ((contDiff_const.mul hV).continuous.continuousOn)
      intro x hx
      rw [QcZ _ (hV.differentiable (by simp) x)]
      exact Qbp (by exact_mod_cast hm') (hd x (by
        have hx' :=Qbo hx
        constructor <;> linarith [hx'.1,hx'.2]))
    have href (a: Qaa) (s: ℝ) :
        bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s=
        bA (Icc (l-R) (u+R)) (fun x=>(-m:ℝ)*V x)
          (fun x=>conj (A₀ a x)) (-s) :=by
      simpa only [neg_mul,Qbz,QdR] using
        qV hJ (fun x=>conj (A₀ a x)) s
    have he (n: ℕ) :
        (∑' j: ℤ, ∫ a: Qaa,
          |‖iA m (H n) A j a‖^2-
            (n:ℝ)⁻¹*bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
              (A₀ a) ((j:ℝ)/n)| ∂Qaf) =
        (∑' j: ℤ, ∫ a: Qaa,
          |‖iA (-m) (H n) (fun x=>conj (A x)) j a‖^2-
            (n:ℝ)⁻¹*bA (Icc (l-R) (u+R)) (fun x=>(-m:ℝ)*V x)
              (fun x=>conj (A₀ a x)) ((j:ℝ)/n)| ∂Qaf) :=by
      simp_rw [href]
      simpa only [Qbz,QdR,QbZ,neg_div] using
        ca (-m) (H n) (fun x=>conj (A x))
          (fun s a=>bA (Icc (l-R) (u+R)) (fun x=>(-m:ℝ)*V x)
            (fun x=>conj (A₀ a x)) s) n
    simpa only [he,QbZ] using hs
  · exact exactPassageCoeff_summed_positive' hm hH hA hA₀ hAc hAd hsupp hlo huo hlu hR
      hP hV hPV hd hHc hAcont hδt
end PkT
end
end OAI
namespace OAI
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace PkT
def oA (o: ℝ) (q: Qaa→ ℝ) : ℝ→ ℝ:=
  (Ioc o (o+1)).indicator (fun x=>q (x: Qaa))
lemma jK (o: ℝ) (q: Qaa→ ℝ) :
    (∫ x,oA o q x) = ∫ a,q a ∂Qaf:=by
  rw [oA,integral_indicator Qcm]
  have h:=Qez 1 o q
  simpa [QcS] using h
lemma tB {q: Qaa→ ℝ}
    (hq: Integrable q Qaf) (o: ℝ) :
    Integrable (oA o q) :=by
  have hmp: MeasurePreserving (fun x: ℝ=>(x: Qaa))
      (volume.restrict (Ioc o (o+1))) Qaf:=by
    simpa [QcS] using QeG 1 o
  have hi: IntegrableOn (fun x: ℝ=>q (x: Qaa)) (Ioc o (o+1)) :=
    (hmp.integrable_comp hq.aestronglyMeasurable).2 hq
  exact hi.integrable_indicator Qcm
lemma aR {Y: Type*} [Qas Y]
    {q: Qaa→ ℝ} (hq: Integrable q Qaf)
    {T: Qaa→ Y} (hT: Qai T) (o: ℝ) :
    ((volume: Measure ℝ).withDensityᵥ (oA o q)).map
      (fun x: ℝ=>T (x: Qaa)) =
    (AddCircle.haarAddCircle.withDensityᵥ q).map T:=by
  have hTm: Qai (fun x: ℝ=>T (x: Qaa)) :=hT.comp QbD
  ext s hs
  rw [VectorMeasure.map_apply _ hTm hs,VectorMeasure.map_apply _ hT hs,
    withDensityᵥ_apply (tB hq o) (hTm hs),
    withDensityᵥ_apply hq (hT hs)]
  rw [← integral_indicator (hTm hs),← integral_indicator (hT hs)]
  rw [← jK o ((T ⁻¹' s).indicator q)]
  congr 1
  funext x
  by_cases hx: x ∈ Ioc o (o+1) <;> by_cases hxs: T (x: Qaa) ∈ s <;>
    simp [oA,hx,hxs]
lemma uC {q: Qaa→ ℝ} {q₀: ℝ→ ℝ} {o: ℝ}
    (he: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hs: QaS q₀ ⊆ Ioc o (o+1)) : oA o q= q₀:=by
  funext x
  by_cases hx: x ∈ Ioc o (o+1)
  · simp [oA,hx,he x hx]
  · have hzero: q₀ x= 0:=by by_contra hn; exact hx (hs hn)
    simp [oA,hx,hzero]
lemma gE {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hI: QaX I) (himage: QaX (J '' I))
    (hJ: ∀ x ∈ I,QbC J (D x) I x) (hinj: InjOn J I)
    (hg: ∀ x ∈ I,g (J x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    (hq: IntegrableOn q I) : Integrable (lA I J g D q) :=by
  have he: IntegrableOn (lA I J g D q) (J '' I) :=by
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hI hJ hinj]
    apply hq.congr (ae_restrict_of_forall_mem hI (fun x hx=> ?_))
    rw [QaK,mO hg hx]
    field_simp [abs_ne_zero.mpr (hD x hx)]
  have hs: (J '' I).indicator (lA I J g D q) = lA I J g D q:=by
    funext y
    by_cases hy: y ∈ J '' I
    · exact indicator_of_mem hy _
    · simp [hy,lA]
  simpa only [hs] using he.integrable_indicator himage
lemma pU {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hI: QaX I) (himage: QaX (J '' I)) (hJm: Qai J)
    (hJ: ∀ x ∈ I,QbC J (D x) I x) (hinj: InjOn J I)
    (hg: ∀ x ∈ I,g (J x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    (hq: Integrable q) (hqs: QaS q ⊆ I) :
    ((volume: Measure ℝ).withDensityᵥ q).map J=
      (volume: Measure ℝ).withDensityᵥ (lA I J g D q) :=by
  have hK:=gE hI himage hJ hinj hg hD hq.integrableOn
  ext s hs
  rw [VectorMeasure.map_apply _ hJm hs,withDensityᵥ_apply hq (hJm hs),withDensityᵥ_apply hK hs]
  rw [← integral_indicator (hJm hs),← integral_indicator hs]
  have hleft: (∫ x, (J ⁻¹' s).indicator q x) = ∫ x in I, (J ⁻¹' s).indicator q x:=by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hqx: q x= 0:=by
      by_contra hh
      exact hx (hqs hh)
    by_cases hxs: x ∈ J ⁻¹' s <;> simp [hxs,hqx]
  have hright: (∫ y,s.indicator (lA I J g D q) y) =
      ∫ y in J '' I,s.indicator (lA I J g D q) y:=by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_cases hys: y ∈ s <;> simp [hys,lA,hy]
  rw [hleft,hright,integral_image_eq_integral_abs_deriv_smul hI hJ hinj]
  apply setIntegral_congr_fun hI
  intro x hx
  dsimp only
  rw [QaK]
  by_cases hxs: J x ∈ s
  · rw [indicator_of_mem (show x ∈ J ⁻¹' s from hxs),indicator_of_mem hxs,mO hg hx]
    field_simp [abs_ne_zero.mpr (hD x hx)]
  · rw [indicator_of_notMem (show x ∉ J ⁻¹' s from hxs),indicator_of_notMem hxs,mul_zero]
lemma qU {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {f: X→ ℝ} (hf: Integrable f μ)
    {T₁ T₂: X→ Y} (h₁: Qai T₁) (h₂: Qai T₂)
    (he: ∀ x,f x ≠ 0→ T₁ x= T₂ x) :
    (μ.withDensityᵥ f).map T₁= (μ.withDensityᵥ f).map T₂:=by
  classical
  ext s hs
  rw [VectorMeasure.map_apply _ h₁ hs,VectorMeasure.map_apply _ h₂ hs,
    withDensityᵥ_apply hf (h₁ hs),withDensityᵥ_apply hf (h₂ hs),
    ← integral_indicator (h₁ hs),← integral_indicator (h₂ hs)]
  congr 1
  funext x
  change (if T₁ x ∈ s then f x else 0) = (if T₂ x ∈ s then f x else 0)
  by_cases hx: f x= 0
  · simp [hx]
  · rw [he x hx]
lemma mH {q: Qaa→ ℝ} {q₀ J₀ g D: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: QaS q₀ ⊆ Ioc o (o+1)) (hqs: QaS q₀ ⊆ I)
    (hj: Qai J) (hj₀: Qai J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hI: QaX I) (himage: QaX (J₀ '' I))
    (hJ: ∀ x ∈ I,QbC J₀ (D x) I x) (hinj: InjOn J₀ I)
    (hg: ∀ x ∈ I,g (J₀ x) = x) (hD: ∀ x ∈ I,D x ≠ 0) :
    (AddCircle.haarAddCircle.withDensityᵥ q).map J=
      (volume: Measure ℝ).withDensityᵥ (lA I J₀ g D q₀) :=by
  have hlift:=uC hq₀ hq₀s
  have hi: Integrable q₀:=by rw [← hlift]; exact tB hq o
  rw [← aR hq hj o,hlift]
  rw [qU (T₁:=fun x: ℝ=>J (x: Qaa)) hi (hj.comp QbD) hj₀
    (fun x hx=>hJe x (hqs hx))]
  exact pU hI himage hj₀ hJ hinj hg hD hi hqs
lemma xT {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {f: X→ ℝ} {g: Y→ ℝ} {T: X→ Y}
    (hf: Integrable f μ) (hg: Integrable g ν) (hT: Qai T)
    (hmap: (μ.withDensityᵥ f).map T= ν.withDensityᵥ g) :
    (∫ y, |g y| ∂ν) ≤ ∫ x, |f x| ∂μ:=by
  have hv:=MeasureTheory.VectorMeasure.variation_map_le (μ:=μ.withDensityᵥ f) (φ:=T)
  rw [hmap,Measure.variation_withDensityᵥ hg,Measure.variation_withDensityᵥ hf] at hv
  have hh:=hv univ
  rw [Measure.map_apply hT MeasurableSet.univ] at hh
  simp only [preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
  have he (z: ℝ) : ‖z‖ₑ= Qau |z| :=Real.enorm_eq_ofReal_abs z
  simp_rw [he] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal hg.abs (Qbe (fun _=>QaJ _)),
    ← ofReal_integral_eq_lintegral_ofReal hf.abs (Qbe (fun _=>QaJ _))] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _=>QaJ _))).mp hh
lemma kL {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {f₁ f₂: X→ ℝ} {g₁ g₂: Y→ ℝ} {T: X→ Y}
    (hf₁: Integrable f₁ μ) (hf₂: Integrable f₂ μ)
    (hg₁: Integrable g₁ ν) (hg₂: Integrable g₂ ν) (hT: Qai T)
    (h₁: (μ.withDensityᵥ f₁).map T= ν.withDensityᵥ g₁)
    (h₂: (μ.withDensityᵥ f₂).map T= ν.withDensityᵥ g₂) :
    (∫ y, |g₁ y-g₂ y| ∂ν) ≤ ∫ x, |f₁ x-f₂ x| ∂μ:=by
  apply xT (hf₁.sub hf₂) (hg₁.sub hg₂) hT
  rw [withDensityᵥ_sub hf₁ hf₂,withDensityᵥ_sub hg₁ hg₂]
  have he:=map_sub (MeasureTheory.VectorMeasure.mapGm T) (μ.withDensityᵥ f₁) (μ.withDensityᵥ f₂)
  change (μ.withDensityᵥ f₁-μ.withDensityᵥ f₂).map T=
    (μ.withDensityᵥ f₁).map T-(μ.withDensityᵥ f₂).map T at he
  rw [he,h₁,h₂]
lemma bR {q: ℝ→ ℝ} (hq: Integrable q)
    {n: ℝ} (hn: 0 < n) (j: ℝ) :
    ((volume: Measure ℝ).withDensityᵥ (fun y=>n⁻¹*q y)).map (fun y=>(j+y)/n) =
      (volume: Measure ℝ).withDensityᵥ (fun t=>q (n*t-j)) :=by
  have hmap: Qai (fun y: ℝ=>(j+y)/n) :=by fun_prop
  have hq' : Integrable (fun t=>q (n*t-j)) :=by
    simpa only [Qcd] using
      (integrable_comp_mul_left_iff (fun x=>q (x+ -j)) hn.ne').2 (hq.comp_add_right (-j))
  ext s hs
  rw [VectorMeasure.map_apply _ hmap hs,withDensityᵥ_apply (hq.const_mul n⁻¹) (hmap hs),
    withDensityᵥ_apply hq' hs,integral_const_mul]
  let F: ℝ→ ℝ:=((fun y: ℝ=>(j+y)/n) ⁻¹' s).indicator q
  have he: (fun t=>F (n*t-j)) = s.indicator (fun t=>q (n*t-j)) :=by
    funext t
    by_cases ht: t ∈ s <;> simp [F,ht,hn.ne']
  rw [← integral_indicator (hmap hs),← integral_indicator hs,← he]
  change n⁻¹*(∫ y,F y) = ∫ t,F (n*t-j)
  rw [Measure.integral_comp_mul_left (fun x=>F (x-j)) n,integral_sub_right_eq_self]
  simp only [QaK,QaD (inv_pos.mpr hn)]
lemma mN {X: Type*} [Qas X]
    {μ: Measure X} {W: X→ ℝ} {q: ℝ→ ℝ} {J: X→ ℝ}
    (hW: Integrable W μ) (hq: Integrable q) (hJ: Qai J)
    (hpush: (μ.withDensityᵥ W).map J= (volume: Measure ℝ).withDensityᵥ q)
    {n: ℝ} (hn: 0 < n) (j: ℝ) :
    (μ.withDensityᵥ (fun a=>n⁻¹*W a)).map (fun a=>(j+J a)/n) =
      (volume: Measure ℝ).withDensityᵥ (fun t=>q (n*t-j)) :=by
  have haf: Qai (fun y: ℝ=>(j+y)/n) :=by fun_prop
  have hcomp (v: VectorMeasure X ℝ) :
      v.map (fun a=>(j+J a)/n) = (v.map J).map (fun y: ℝ=>(j+y)/n) :=by
    ext s hs
    have hcompm: Qai (fun a=>(j+J a)/n) :=haf.comp hJ
    rw [VectorMeasure.map_apply _ hcompm hs,
      VectorMeasure.map_apply _ haf hs,VectorMeasure.map_apply _ hJ (haf hs)]
    rfl
  rw [hcomp]
  have he: μ.withDensityᵥ (fun a=>n⁻¹*W a) = n⁻¹ • μ.withDensityᵥ W:=by
    ext s hs
    rw [withDensityᵥ_apply (hW.const_mul _) hs,smul_apply,withDensityᵥ_apply hW hs,
      integral_const_mul,QaK]
  have heq: (volume: Measure ℝ).withDensityᵥ (fun y=>n⁻¹*q y) =
      n⁻¹ • (volume: Measure ℝ).withDensityᵥ q:=by
    ext s hs
    rw [withDensityᵥ_apply (hq.const_mul _) hs,smul_apply,withDensityᵥ_apply hq hs,
      integral_const_mul,QaK]
  rw [he,VectorMeasure.map_smul,hpush,← heq]
  exact bR hq hn j
def rB (I: Set ℝ) (J g D q: ℝ→ ℝ) (s y: ℝ) : ℝ:=
  |s|⁻¹*lA I J g D q (y/s)
lemma kY {I: Set ℝ} (J g D q: ℝ→ ℝ) {s: ℝ} (hs: s ≠ 0) (y: ℝ) :
    lA I (fun x=>s*J x) (fun y=>g (y/s)) (fun x=>s*D x) q y=
      rB I J g D q s y:=by
  classical
  have he: y ∈ (fun x=>s*J x) '' I ↔ y/s ∈ J '' I:=by
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,by rw [← hxy]; field_simp⟩
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,by change s*J x= y; rw [hxy]; field_simp⟩
  by_cases hy: y/s ∈ J '' I
  · simp only [lA,rB,indicator_of_mem hy,
      indicator_of_mem (he.mpr hy),QaW]
    ring
  · simp only [lA,rB,indicator_of_notMem hy,
      indicator_of_notMem (fun h=>hy (he.mp h)),mul_zero]
lemma jJ {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hq: Integrable (lA I J g D q)) {s: ℝ} (hs: s ≠ 0) :
    Integrable (rB I J g D q s) :=
  ((integrable_comp_div_iff _ hs).2 hq).const_mul _
lemma mW {q: Qaa→ ℝ} {q₀ J₀ g D: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: QaS q₀ ⊆ Ioc o (o+1)) (hqs: QaS q₀ ⊆ I)
    (hj: Qai J) (hj₀: Qai J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hI: QaX I) (himage: QaX (J₀ '' I))
    (hJ: ∀ x ∈ I,QbC J₀ (D x) I x) (hinj: InjOn J₀ I)
    (hg: ∀ x ∈ I,g (J₀ x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    {s n: ℝ} (hs: s ≠ 0) (hn: 0 < n) (j: ℝ) :
    (AddCircle.haarAddCircle.withDensityᵥ (fun a=>n⁻¹*q a)).map
        (fun a=>(j+s*J a)/n) =
      (volume: Measure ℝ).withDensityᵥ
        (fun t=>rB I J₀ g D q₀ s (n*t-j)) :=by
  have hqi: Integrable q₀:=by
    rw [← uC hq₀ hq₀s]
    exact tB hq o
  have hK:=gE hI himage hJ hinj hg hD hqi.integrableOn
  have hsim: QaX ((fun x=>s*J₀ x) '' I) :=by
    have he: (fun x=>s*J₀ x) '' I= (fun y: ℝ=>s*y) '' (J₀ '' I) :=by
      rw [image_image]
    rw [he]
    exact (Homeomorph.mulLeft₀ s hs).measurableEmbedding.measurableSet_image.mpr himage
  have hp:=mH (g:=fun y=>g (y/s)) hq hq₀ hq₀s hqs
    (measurable_const.mul hj) (measurable_const.mul hj₀)
    (fun x hx=>congrArg (fun y=>s*y) (hJe x hx)) hI hsim
    (fun x hx=>(hJ x hx).const_mul s)
    (fun x hx y hy he=>hinj hx hy (QdL hs he))
    (fun x hx=>show g (s*J₀ x/s) = x by simpa [hs] using hg x hx)
    (fun x hx=>Qcj hs (hD x hx))
  have he: lA I (fun x=>s*J₀ x) (fun y=>g (y/s)) (fun x=>s*D x) q₀=
      rB I J₀ g D q₀ s:=funext (kY _ _ _ _ hs)
  change (AddCircle.haarAddCircle.withDensityᵥ q).map (fun a=>s*J a) =
    (volume: Measure ℝ).withDensityᵥ
      (lA I (fun x=>s*J₀ x) (fun y=>g (y/s)) (fun x=>s*D x) q₀) at hp
  rw [he] at hp
  exact mN hq (jJ hK hs)
    (measurable_const.mul hj) hp hn j
lemma yT {Y ι: Type*} [Qas Y] {ν: Measure Y}
    (S: Finset ι) {f: ι→ Y→ ℝ} (hf: ∀ i ∈ S,Integrable (f i) ν) :
    (∫ y, |∑ i ∈ S,f i y| ∂ν) ≤ ∑ i ∈ S, ∫ y, |f i y| ∂ν:=by
  calc
    _≤ ∫ y, ∑ i ∈ S, |f i y| ∂ν:=by
      apply integral_mono_of_nonneg
      · exact Qbe (fun _=>QaJ _)
      · exact integrable_finsetSum _ (fun i hi=>(hf i hi).abs)
      · exact Qbe (fun y=>Qei _ _)
    _= _:=integral_finsetSum _ (fun i hi=>(hf i hi).abs)
lemma lY {q w χ ψ: ℝ} (hq: 0≤ q)
    (hχ: 0≤ χ∧ χ≤ 1) (hχw: w ≠ 0→ χ= 1)
    (hψ: 0≤ ψ∧ ψ≤ 1) :
    |ψ^2*χ^2*q-ψ^2*w| ≤ |q-w| :=by
  have hχ2: χ^2≤ 1:=by nlinarith [hχ.1,hχ.2]
  have hψ2: ψ^2≤ 1:=by nlinarith [hψ.1,hψ.2]
  have hh: |χ^2*q-w| ≤ |q-w| :=by
    by_cases hw: w= 0
    · rw [hw,QaQ,QaQ,QaB hq,QaB (Qbq (Qaw _) hq)]
      exact QeH hq hχ2
    · simp [hχw hw]
  calc
    _= ψ^2*|χ^2*q-w| :=by rw [QbU,← QbG,QaW,QaB (Qaw _)]
    _≤ |χ^2*q-w| :=QeH (QaJ _) hψ2
    _≤ _:=hh
def nA (I: Set ℝ) (J g D q₀: ℝ→ ℝ) (n j t: ℝ) : ℝ:=
  rB I J g D (fun a=>n*q₀ a) (j/n) (n*t-j)
lemma zD {I: Set ℝ} {J g D q₀: ℝ→ ℝ}
    (hI: QaX I) (himage: QaX (J '' I))
    (hJ: ∀ x ∈ I,QbC J (D x) I x) (hinj: InjOn J I)
    (hg: ∀ x ∈ I,g (J x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    (hq: Integrable q₀) {n j: ℝ} (hn: 0 < n) (hj: j ≠ 0) :
    Integrable (nA I J g D q₀ n j) :=by
  have hi:=jJ
    (gE hI himage hJ hinj hg hD (hq.const_mul n).integrableOn)
    (div_ne_zero hj hn.ne')
  change Integrable (fun t=>rB I J g D (fun a=>n*q₀ a) (j/n) (n*t-j))
  simpa only [Qcd] using
    (integrable_comp_mul_left_iff (fun x=>
      rB I J g D (fun a=>n*q₀ a) (j/n) (x+ -j)) hn.ne').2
      (hi.comp_add_right (-j))
lemma gP {q: Qaa→ ℝ} {q₀ J₀ g D: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: QaS q₀ ⊆ Ioc o (o+1)) (hqs: QaS q₀ ⊆ I)
    (hj: Qai J) (hj₀: Qai J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hI: QaX I) (himage: QaX (J₀ '' I))
    (hJ: ∀ x ∈ I,QbC J₀ (D x) I x) (hinj: InjOn J₀ I)
    (hg: ∀ x ∈ I,g (J₀ x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    {n j: ℝ} (hn: 0 < n) (hjn: j ≠ 0) :
    (AddCircle.haarAddCircle.withDensityᵥ q).map
        (fun a=>(j+(j/n)*J a)/n) =
      (volume: Measure ℝ).withDensityᵥ (nA I J₀ g D q₀ n j) :=by
  have hsupp (L: Set ℝ) (hh: QaS q₀ ⊆ L) :
      QaS (fun a=>n*q₀ a) ⊆ L:=by
    intro x hx
    apply hh
    intro hz
    exact hx (by simp only [hz,mul_zero])
  have hp:=mW (q:=fun a=>n*q a) (q₀:=fun a=>n*q₀ a)
    (s:=j/n) (hq.const_mul n) (fun x hx=>congrArg (fun y=>n*y) (hq₀ x hx))
    (hsupp _ hq₀s) (hsupp _ hqs) hj hj₀ hJe hI himage hJ hinj hg hD
    (div_ne_zero hjn hn.ne') hn j
  change _= (volume: Measure ℝ).withDensityᵥ
    (fun t=>rB I J₀ g D (fun a=>n*q₀ a) (j/n) (n*t-j))
  simpa only [← QbU,inv_mul_cancel₀ hn.ne',QaZ] using hp
end PkT
noncomputable section
open Set Function Filter
open scoped Topology NNReal
namespace PkT
def aC (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × ℝ→ ℝ) (p: ℝ × ℝ) : ℝ:=by
  classical
  exact if p.1 ∈ J '' I then F (invFunOn J I p.1,p.2) / |Qad J (invFunOn J I p.1)| else 0
lemma eK {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ} :
    support (aC I J F) ⊆ (fun p: ℝ × ℝ=>(J p.1,p.2)) '' Qak F:=by
  rintro ⟨s,a⟩ hh
  have hs: s ∈ J '' I:=by
    by_contra hn
    exact hh (by simp [aC,hn])
  have hp:=invFunOn_pos hs
  refine ⟨(invFunOn J I s,a),Qaq F ?_,?_⟩
  · intro hz
    exact hh (by simp [aC,hs,hz])
  · simp only [hp.2]
lemma bQ {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qac J) (hc: Qaj F) : Qaj (aC I J F) :=by
  apply QcD (hc.image (by fun_prop: Qac (fun p: ℝ × ℝ=>(J p.1,p.2))))
  intro p hp
  by_contra hn
  exact hp (eK hn)
lemma wK {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hc: Qaj F)
    (hs: Qak F ⊆ I ×ˢ univ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (aC I J F) :=by
  classical
  let g:=invFunOn J I
  let M:=(fun p: ℝ × ℝ=>(J p.1,p.2)) '' Qak F
  have hM: Qaz M:=hc.image (by fun_prop)
  have hzero {p: ℝ × ℝ} (hp: p ∉ M) : aC I J F p= 0:=
    notMem_support.mp (fun hn=>hp (eK hn))
  have hD: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Qad J) :=by
    exact hJ.deriv'
  rw [Qdl]
  intro p
  by_cases hp: p ∈ M
  · rcases hp with ⟨⟨x,a⟩,hx,rfl⟩
    have hxI: x ∈ I:=(hs hx).1
    have hy: J x ∈ J '' I:=mem_image_of_mem J hxI
    have hgi:=cD hJ hIo hinj hxI
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hxI)
    have hge: g (J x) = x:=by
      exact hinj (invFunOn_pos hy).1 hxI (invFunOn_pos hy).2
    have hin: Qcn ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=>(g p.1,p.2)) (J x,a) :=
      (hgi.comp (J x,a) Qej).prodMk contDiffAt_snd
    have hDen: Qcn ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=> |Qad J (g p.1)|) (J x,a) :=by
      have hh: Qcn ℝ ((⊤:ℕ∞):Qae ℕ∞)
          (fun p: ℝ × ℝ=>Qad J (g p.1)) (J x,a) :=
        hD.contDiffAt.comp (J x,a) (hgi.comp (J x,a) Qej)
      exact (contDiffAt_abs (by simpa only [hge] using hd x hxI)).comp (J x,a) hh
    have hquot: Qcn ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=>F (g p.1,p.2) / |Qad J (g p.1)|) (J x,a) :=by
      apply (hF.contDiffAt.comp _ hin).div hDen
      simpa only [hge] using abs_ne_zero.mpr (hd x hxI)
    apply hquot.congr_of_eventuallyEq
    have hnear: ∀ᶠ p: ℝ × ℝ in 𝓝 (J x,a),p.1 ∈ J '' I:=
      continuous_fst.continuousAt.eventually ((mB hJ hIo hd).mem_nhds hy)
    filter_upwards [hnear] with p hp
    simp only [aC,if_pos hp,g]
  · apply (Qdt (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact hzero hq
lemma rR {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qac J) (hc: Qaj F) :
    ∃ A D: ℝ,0≤ A∧ 0≤ D∧
      (∀ s a,A < |s| → aC I J F (s,a) = 0) ∧
      (∀ s a,D < |a| → aC I J F (s,a) = 0) :=by
  have hC:=bQ (I:=I) hJ hc
  obtain ⟨R,hR⟩ :=hC.isBounded.subset_closedBall (0: ℝ × ℝ)
  refine ⟨max R 0,max R 0,Qbc _ _,Qbc _ _,?_,?_⟩
  · intro s a hs
    by_contra hn
    have hh:=hR (Qaq _ hn)
    rw [Qda,QbX,Prod.norm_def] at hh
    have hab: |s| ≤ R:=by simpa only [Qav] using (QaU ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hab.trans (QaU _ _))) hs
  · intro s a hs
    by_contra hn
    have hh:=hR (Qaq _ hn)
    rw [Qda,QbX,Prod.norm_def] at hh
    have hab: |a| ≤ R:=by simpa only [Qav] using (Qbc ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hab.trans (QaU _ _))) hs
def nB (F: ℝ × ℝ→ ℝ) (L β s y: ℝ) : ℝ:=
  (|s| * L)⁻¹ * F (s,(y/s-β)/L)
lemma eD {F: ℝ × ℝ→ ℝ} {L β A s y: ℝ}
    (hF: ∀ s a,A < |s| → F (s,a) = 0) (hs: A < |s|) :
    nB F L β s y= 0:=by simp [nB,hF _ _ hs]
lemma xE {F: ℝ × ℝ→ ℝ} {L β A D s y: ℝ}
    (hL: 0 < L) (_hA: 0≤ A) (hD: 0≤ D)
    (hFs: ∀ s a,A < |s| → F (s,a) = 0)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0)
    (hy: A*(L*D+|β|) < |y|) : nB F L β s y= 0:=by
  by_cases hs: s= 0
  · simp [nB,hs]
  by_cases hsA: A < |s|
  · exact eD hFs hsA
  have hsA' : |s| ≤ A:=Qdu hsA
  have hh: D < |(y/s-β)/L| :=by
    by_contra hn
    have hn' :=Qdu hn
    rw [Qbl,QaD hL,QbT hL] at hn'
    have hb:=QcQ (y/s-β) β
    rw [QcM] at hb
    have hx: |y/s| ≤ L*D+|β| :=by linarith
    rw [Qbl,QbT (abs_pos.mpr hs)] at hx
    have hright: (L*D+|β|)*|s| ≤ (L*D+|β|)*A:=
      QaF hsA' (by positivity)
    nlinarith
  simp [nB,hFa _ _ hh]
lemma cQ {F: ℝ × ℝ→ ℝ} {L β A D: ℝ}
    (hL: 0 < L) (hA: 0≤ A) (hD: 0≤ D)
    (hFs: ∀ s a,A < |s| → F (s,a) = 0)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) :
    Qaj (QbN (nB F L β)) :=by
  apply QcD
    ((isCompact_Icc (a:= -A) (b:=A)).prod
      (isCompact_Icc (a:= -(A*(L*D+|β|))) (b:=A*(L*D+|β|))))
  rintro ⟨s,y⟩ hp
  simp only [mem_prod,mem_Icc,← abs_le,not_and_or,not_le] at hp
  rcases hp with hs | hy
  · exact eD hFs hs
  · exact xE hL hA hD hFs hFa hy
lemma fI {F: ℝ × ℝ→ ℝ} {L β ε: ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hε: 0 < ε)
    (hz: ∀ s a, |s| < ε→ F (s,a) = 0) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (QbN (nB F L β)) :=by
  rw [Qdl]
  rintro ⟨s,y⟩
  by_cases hs: s= 0
  · have he: ∀ᶠ p: ℝ × ℝ in 𝓝 (s,y), |p.1| < ε:=by
      have hc: Qac (fun p: ℝ × ℝ=> |p.1|) :=by fun_prop
      apply hc.continuousAt.eventually (Qdr ?_)
      simpa [hs] using hε
    apply (Qdt (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with p hp
    simp [QbN,nB,hz _ _ hp]
  · have ha: Qcn ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=> |p.1|) (s,y) :=by
      exact (contDiffAt_abs hs).comp (s,y) Qej
    have hin: Qcn ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=>(p.1,(p.2/p.1-β)/L)) (s,y) :=by
      exact contDiffAt_fst.prodMk (((contDiffAt_snd.div Qej hs).sub Qdt).div_const L)
    by_cases hL: L= 0
    · have he: QbN (nB F L β) = fun _=>(0:ℝ) :=by
        funext p; simp [QbN,nB,hL]
      rw [he]
      exact Qdt
    · exact ((ha.mul Qdt).inv (Qcj (abs_ne_zero.mpr hs) hL)).mul
        (hF.contDiffAt.comp (s,y) hin)
lemma dM {F: ℝ × ℝ→ ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hc: Qaj F) : ∃ C: ℝ≥0,Qca C F:=by
  obtain ⟨C,hC⟩ :=(hc.fderiv (𝕜:= ℝ)).exists_bound_of_continuous
    (hF.continuous_fderiv (by simp))
  refine ⟨⟨max C 0,Qbc _ _⟩, ?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by simp))
  intro p
  exact (hC p).trans (QaU _ _)
lemma iP {K: ℝ→ ℝ→ ℝ}
    (hK: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (QbN K))
    (hc: Qaj (QbN K)) :
    ∃ C: ℝ≥0, ∀ y,Qca C (fun s=>K s y) :=by
  obtain ⟨C,hC⟩ :=dM hK hc
  refine ⟨C,fun y=> ?_⟩
  have hp: Qca 1 (fun s: ℝ=>(s,y)) :=by
    simpa using (LipschitzWith.id.prodMk (LipschitzWith.const y))
  simpa only [QaN,Qbw,QbN] using hC.comp hp
end PkT
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace PkT
private def fF (x: ℝ) (M: ℕ) : Finset ℤ:=
  Qci (⌊x⌋-(M:ℤ)-1) (⌊x⌋+(M:ℤ)+1)
private lemma eM {x: ℝ} {M: ℕ} {j: ℤ}
    (hj: |x-j| ≤ M) : j ∈ fF x M:=by
  have hf:=Int.floor_le x
  have hf' :=QeE x
  have ha:=abs_le.mp hj
  simp only [fF,Qcz]
  constructor
  · have: (⌊x⌋:ℝ)-(M:ℝ)-1≤ j:=by linarith
    exact_mod_cast this
  · have: (j:ℝ) ≤ (⌊x⌋:ℝ)+(M:ℝ)+1:=by linarith
    exact_mod_cast this
private lemma da (x: ℝ) (M: ℕ) :
    (fF x M).card= 2*M+3:=by
  rw [fF,Int.card_Icc]
  have he: ⌊x⌋+(M:ℤ)+1+1-(⌊x⌋-(M:ℤ)-1) = ((2*M+3:ℕ):ℤ) :=by push_cast; ring
  rw [he,Int.toNat_natCast]
end PkT
namespace PkT
def gB (K: ℝ→ ℝ→ ℝ) (P: ℕ) (h: ℤ) (n: ℕ) (t: ℝ) : ℝ:=
  ∑' k: ℤ,K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P)
def sA (K: ℝ→ ℝ→ ℝ) (P: ℕ) (h: ℤ) (n: ℕ) (t: ℝ) : ℝ:=
  ∑' k: ℤ,K t ((n:ℝ)*t-h-k*P)
lemma va {P M n: ℕ} {h k: ℤ} {t: ℝ}
    (hP: 0 < P) (hy: |(n:ℝ)*t-h-k*P| ≤ M) :
    k ∈ fF (((n:ℝ)*t-h)/P) M:=by
  have hP' : (0:ℝ) < P:=by exact_mod_cast hP
  have hP1: (1:ℝ) ≤ P:=by exact_mod_cast hP
  apply eM
  rw [show ((n:ℝ)*t-h)/P-k= ((n:ℝ)*t-h-k*P)/P by field_simp,
    Qbl,QaD hP']
  apply (QbT hP').mpr
  exact hy.trans (by nlinarith [Qbb (α:= ℝ) M])
lemma zT {K: ℝ→ ℝ→ ℝ} {C: ℝ≥0} {P M n: ℕ} {h: ℤ}
    (hK: ∀ y,Qca C (fun s=>K s y))
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0)
    (hP: 0 < P) (hn: 0 < n) (t: ℝ) :
    |gB K P h n t-sA K P h n t| ≤
      (2*(M:ℝ)+3)*C*M/n:=by
  classical
  have hn' : (0:ℝ) < n:=by exact_mod_cast hn
  let S:=fF (((n:ℝ)*t-h)/P) M
  have hc (k: ℤ) (hk: k ∉ S) : (M:ℝ) < |(n:ℝ)*t-h-k*P| :=by
    by_contra hh
    exact hk (va hP (not_lt.mp hh))
  have hs: gB K P h n t=
      ∑ k ∈ S,K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) :=
    QdS (fun k hk=>hKy _ _ (hc k hk))
  have hf: sA K P h n t=
      ∑ k ∈ S,K t ((n:ℝ)*t-h-k*P) :=
    QdS (fun k hk=>hKy _ _ (hc k hk))
  rw [hs,hf,← Qdb]
  calc
    _≤ ∑ k ∈ S, |K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P)-
      K t ((n:ℝ)*t-h-k*P)| :=Qei _ _
    _≤ ∑ _k ∈ S, (C:ℝ)*M/n:=by
      apply Qcb
      intro k _hk
      by_cases hk: |(n:ℝ)*t-h-k*P| ≤ M
      · have hd: |((h:ℝ)+(k:ℝ)*P)/(n:ℝ)-t| ≤ (M:ℝ)/n:=by
          rw [show ((h:ℝ)+(k:ℝ)*P)/(n:ℝ)-t= -((n:ℝ)*t-h-k*P)/n by field_simp; ring,
            Qbl,abs_neg,QaD hn']
          exact Qdk hk hn'.le
        calc
          _≤ (C:ℝ)*|((h:ℝ)+(k:ℝ)*P)/n-t| :=by
            simpa only [Real.dist_eq] using (hK ((n:ℝ)*t-h-k*P)).dist_le_mul (((h:ℝ)+(k:ℝ)*P)/n) t
          _≤ (C:ℝ)*((M:ℝ)/n) :=QaF hd C.coe_nonneg
          _= _:=by ring
      · rw [hKy _ _ (Qco hk),hKy _ _ (Qco hk),Qcw,Qck]
        positivity
    _= _:=by rw [Qdv,Qdw,da]; push_cast; ring
lemma kF {K: ℝ→ ℝ→ ℝ} {A t: ℝ}
    (hKs: ∀ s y,A < |s| → K s y= 0) (ht: A < |t|) (P n: ℕ) (h: ℤ) :
    sA K P h n t= 0:=by
  unfold sA
  simp only [hKs _ _ ht,tsum_zero]
lemma sJ {K: ℝ→ ℝ→ ℝ} {A t: ℝ} {M n: ℕ}
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0)
    (hn: 0 < n) (ht: A+M < |t|) (P: ℕ) (h: ℤ) :
    gB K P h n t= 0:=by
  have hn' : (0:ℝ) < n:=by exact_mod_cast hn
  have hn1: (1:ℝ) ≤ n:=by exact_mod_cast hn
  unfold gB
  suffices he: ∀ k: ℤ,K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) = 0 by
    simp only [he,tsum_zero]
  intro k
  by_cases hs: A < |((h:ℝ)+(k:ℝ)*P)/(n:ℝ)|
  · exact hKs _ _ hs
  apply hKy
  by_contra hh
  have hk: |(n:ℝ)*t-h-k*P| ≤ M:=not_lt.mp hh
  have ht' : |t| ≤ |((h:ℝ)+(k:ℝ)*P)/(n:ℝ)|+|(n:ℝ)*t-h-k*P|/(n:ℝ) :=by
    calc
      _= |((h:ℝ)+(k:ℝ)*P)/(n:ℝ)+((n:ℝ)*t-h-k*P)/(n:ℝ)| :=by congr 1; field_simp; ring
      _≤ _:=by simpa only [Qbl,QaD hn'] using (QcQ (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) (((n:ℝ)*t-h-k*P)/(n:ℝ)))
  have hdiv: |(n:ℝ)*t-h-k*P|/(n:ℝ) ≤ (M:ℝ) :=by
    apply (QbT hn').mpr
    exact hk.trans (by nlinarith)
  linarith [not_lt.mp hs]
end PkT
namespace PkT
private lemma kU {P: ℕ} (hP: 0 < P) (h k: ℤ) :
    |(k:ℝ)| ≤ |(h:ℝ)+k*P|+|(h:ℝ)| :=by
  have hP1: (1:ℝ) ≤ P:=by exact_mod_cast hP
  calc
    _≤ |(k:ℝ)| * P:=by nlinarith [QaJ (k:ℝ)]
    _= |(h:ℝ)+k*P-h| :=by rw [show (h:ℝ)+k*P-h= k*P by ring,QaW,QaB (show (0:ℝ) ≤ P from Qbb P)]
    _≤ _:=abs_sub _ _
lemma jP {K: ℝ→ ℝ→ ℝ} {A: ℝ} {n P: ℕ} (h: ℤ)
    (hK: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0) (hn: 0 < n) (hP: 0 < P) :
    Qac (gB K P h n) :=by
  classical
  have hn' : (0:ℝ) < n:=by exact_mod_cast hn
  obtain ⟨B,hB⟩ :=Qcy ((n:ℝ)*A+|(h:ℝ)|)
  let S:=fF 0 B
  have he (t: ℝ) : gB K P h n t=
      ∑ k ∈ S,K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) :=by
    apply QdS
    intro k hk
    apply hKs
    by_contra hh
    have ha: |(h:ℝ)+k*P| ≤ (n:ℝ)*A:=by
      have hh' : |(h:ℝ)+k*P|/(n:ℝ) ≤ A:=by simpa only [Qbl,QaD hn'] using not_lt.mp hh
      have:=(QbT hn').mp hh'
      nlinarith
    have hk' : |(k:ℝ)| < B:=Qbd (kU hP h k) (by linarith)
    exact hk (eM (by simpa only [zero_sub,abs_neg] using hk'.le))
  rw [show gB K P h n= fun t=>
      ∑ k ∈ S,K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) from funext he]
  apply QaE
  intro k _
  exact hK.comp (show Qac (fun t: ℝ=>(((h:ℝ)+(k:ℝ)*P)/(n:ℝ), (n:ℝ)*t-h-k*P)) by fun_prop)
lemma tJ {K: ℝ→ ℝ→ ℝ} {A: ℝ} {M n P: ℕ} (h: ℤ)
    (hK: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0) (hP: 0 < P) :
    Qac (sA K P h n) :=by
  classical
  obtain ⟨B,hB⟩ :=Qcy ((n:ℝ)*A+M+|(h:ℝ)|)
  let S:=fF 0 B
  have he (t: ℝ) : sA K P h n t=
      ∑ k ∈ S,K t ((n:ℝ)*t-h-k*P) :=by
    apply QdS
    intro k hk
    by_cases hs: A < |t|
    · exact hKs _ _ hs
    apply hKy
    by_contra hh
    have ha: |(h:ℝ)+k*P| ≤ (n:ℝ)*A+M:=by
      calc
        _= |(n:ℝ)*t-((n:ℝ)*t-h-k*P)| :=by congr 1; ring
        _≤ |(n:ℝ)*t|+|(n:ℝ)*t-h-k*P| :=abs_sub _ _
        _≤ _:=by
          rw [QaW,QaB (Qbb n)]
          exact Qbu (QaF (not_lt.mp hs) (Qbb n)) (not_lt.mp hh)
    have hk' : |(k:ℝ)| < B:=Qbd (kU hP h k) (by linarith)
    exact hk (eM (by simpa only [zero_sub,abs_neg] using hk'.le))
  rw [show sA K P h n= fun t=> ∑ k ∈ S,K t ((n:ℝ)*t-h-k*P) from funext he]
  apply QaE
  intro k _
  exact hK.comp (show Qac (fun t: ℝ=>(t, (n:ℝ)*t-h-k*P)) by fun_prop)
lemma tL {K: ℝ→ ℝ→ ℝ} {A: ℝ} {M n P: ℕ} (h: ℤ)
    (hK: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0) (hn: 0 < n) (hP: 0 < P) :
    Integrable (fun t=> |gB K P h n t-sA K P h n t|) :=by
  apply ((jP h hK hKs hn hP).sub
    (tJ h hK hKs hKy hP)).abs.integrable_of_hasCompactSupport
  apply QcD (K:=Icc (-(A+M)) (A+M)) isCompact_Icc
  intro t ht
  have hab: A+M < |t| :=Qco (by simpa only [abs_le,mem_Icc,not_and_or] using ht)
  have htA: A < |t| :=Qbd (QeI (Qbb M)) hab
  change |gB K P h n t-sA K P h n t| = 0
  rw [sJ hKs hKy hn hab,kF hKs htA,Qcw,Qck]
lemma sM {K: ℝ→ ℝ→ ℝ} {C: ℝ≥0} {A: ℝ} {M n P: ℕ} (h: ℤ)
    (hA: 0≤ A) (hK: ∀ y,Qca C (fun s=>K s y))
    (hCont: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0)
    (hn: 0 < n) (hP: 0 < P) :
    (∫ t, |gB K P h n t-sA K P h n t|) ≤
      (2*(A+M))*((2*(M:ℝ)+3)*C*M/n) :=by
  let B:=A+M
  have hB: 0≤ B:=by dsimp [B]; positivity
  have hi:=tL h hCont hKs hKy hn hP
  have hs: QaS (fun t=> |gB K P h n t-sA K P h n t|) ⊆ Icc (-B) B:=by
    intro t ht
    by_contra hh
    have hab: B < |t| :=Qco (by simpa only [abs_le,mem_Icc,not_and_or] using hh)
    have htA: A < |t| :=Qbd (by dsimp [B]; exact QeI (Qbb M)) hab
    exact ht (by dsimp only; rw [sJ hKs hKy hn hab,
      kF hKs htA,Qcw,Qck])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (-B) B)
    (f:=fun t=> |gB K P h n t-sA K P h n t|) (fun x hx=>by
      by_contra he
      exact hx (hs he))]
  calc
    _≤ ∫ _ in Icc (-B) B, (2*(M:ℝ)+3)*C*M/n:=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) Qdm
        (fun t _=>zT hK hKy hP hn t)
    _= _:=by
      rw [setIntegral_const,QeJ (by linarith: -B≤ B)]
      simp only [QaK]
      dsimp [B]
      ring
lemma nN {K: ℝ→ ℝ→ ℝ} {C: ℝ≥0} {A: ℝ} {M P: ℕ} (h: ℤ)
    (hA: 0≤ A) (hK: ∀ y,Qca C (fun s=>K s y))
    (hCont: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0) (hP: 0 < P) :
    Tendsto (fun n: ℕ=> ∫ t, |gB K P h n t-sA K P h n t|) atTop (𝓝 0) :=by
  apply squeeze_zero' (Eventually.of_forall (fun _=>integral_nonneg (fun _=>QaJ _)))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact sM h hA hK hCont hKs hKy hn hP
  · simpa only [mul_zero] using (tendsto_const_nhds.mul
      (tendsto_const_div_atTop_nhds_zero_nat ((2*(M:ℝ)+3)*C*M)))
end PkT
namespace PkT
lemma rU {F: ℝ × ℝ→ ℝ} {L β A D ε: ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hL: 0 < L) (hA: 0≤ A) (hD: 0≤ D) (hε: 0 < ε)
    (hz: ∀ s a, |s| < ε→ F (s,a) = 0)
    (hFs: ∀ s a,A < |s| → F (s,a) = 0)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0)
    {P: ℕ} (hP: 0 < P) (h: ℤ) :
    Tendsto (fun n: ℕ=> ∫ t,
      |gB (nB F L β) P h n t -
        sA (nB F L β) P h n t|) atTop (𝓝 0) :=by
  have hSm:=fI (L:=L) (β:=β) hF hε hz
  have hCp:=cQ (β:=β) hL hA hD hFs hFa
  obtain ⟨C,hC⟩ :=iP hSm hCp
  obtain ⟨M,hM⟩ :=QdO (A*(L*D+|β|))
  apply nN h hA hC hSm.continuous
    (fun s y hs=>eD hFs hs) (M:=M) _ hP
  intro s y hy
  exact xE hL hA hD hFs hFa (Qbd hM hy)
def vB (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × ℝ→ ℝ) : ℝ→ ℝ→ ℝ:=
  nB (fun p=>aC I J F (p.2,p.1)) 1 0
lemma wG (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × ℝ→ ℝ) (s y: ℝ) :
    vB I J F s y= |s|⁻¹*aC I J F (y/s,s) :=by
  simp [vB,nB]
lemma oO {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hc: Qaj F)
    (hs: Qak F ⊆ I ×ˢ univ) {ε: ℝ} (hε: 0 < ε)
    (hz: ∀ a s, |s| < ε→ F (a,s) = 0) {P: ℕ} (hP: 0 < P) (h: ℤ) :
    Tendsto (fun n: ℕ=> ∫ t,
      |gB (vB I J F) P h n t-
        sA (vB I J F) P h n t|) atTop (𝓝 0) :=by
  have hSm:=wK hJ hIo hinj hd hF hc hs
  obtain ⟨D,A,hD,hA,hx,ha⟩ :=rR (I:=I) hJ.continuous hc
  apply rU (hSm.comp (contDiff_snd.prodMk QbE)) (by norm_num) hA hD hε _
    (fun s a hs=>ha a s hs) (fun s a hs=>hx a s hs) hP h
  intro s a hs
  change aC I J F (a,s) = 0
  simp [aC,hz _ _ hs]
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma dQ (I: Set ℝ) (J: ℝ→ ℝ)
    (F: ℝ × ℝ→ ℝ) {n: ℝ} (hn: n ≠ 0) (j t: ℝ) :
    nA I J (invFunOn J I) (Qad J)
      (fun a=>n⁻¹*F (a,j/n)) n j t=
      vB I J F (j/n) (n*t-j) :=by
  classical
  rw [wG]
  unfold nA rB lA aC
  by_cases hy: (n*t-j)/(j/n) ∈ J '' I
  · simp only [hy, ↓reduceIte,if_true,indicator_of_mem, ← QbU,mul_inv_cancel₀ hn,QaZ]
  · simp [hy]
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma tM
    (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × ℝ→ ℝ)
    {n: ℕ} (hn: 0 < n) (P: ℕ) (h: ℤ) (S: Finset ℤ)
    (hS: ∀ k ∉ S, ∀ a,F (a,((h+k*(P:ℤ):ℤ):ℝ)/n) = 0) (t: ℝ) :
    (∑ k ∈ S,nA I J (invFunOn J I) (Qad J)
      (fun a=>(n:ℝ)⁻¹*F (a,((h+k*(P:ℤ):ℤ):ℝ)/n)) n ((h+k*(P:ℤ):ℤ):ℝ) t) =
      gB (vB I J F) P h n t:=by
  have hn' : (n:ℝ) ≠ 0:=by exact_mod_cast hn.ne'
  simp_rw [dQ I J F hn']
  unfold gB
  have he (k: ℤ) : (n:ℝ)*t-((h+k*(P:ℤ):ℤ):ℝ) = (n:ℝ)*t-h-k*P:=by push_cast; ring
  simp_rw [he,Int.cast_add,Int.cast_mul,Qdc]
  symm
  apply QdS
  intro k hk
  rw [wG]
  have hz (a: ℝ) : F (a,((h:ℝ)+k*P)/n) = 0:=by
    simpa only [Int.cast_add,Int.cast_mul,Qdc] using hS k hk a
  simp [aC,hz]
lemma mY {X: Type*} [Qas X] {μ: Measure X}
    {f g h: X→ ℝ} (hfg: Integrable (fun x=> |f x-g x|) μ)
    (hgh: Integrable (fun x=> |g x-h x|) μ) :
    (∫ x, |f x-h x| ∂μ) ≤ (∫ x, |f x-g x| ∂μ)+(∫ x, |g x-h x| ∂μ) :=by
  calc
    _≤ ∫ x, |f x-g x|+|g x-h x| ∂μ:=integral_mono_of_nonneg
      (Eventually.of_forall (fun _=>QaJ _)) (hfg.add hgh)
      (Eventually.of_forall (fun x=>by
        calc
          |f x-h x| = |(f x-g x)+(g x-h x)| :=by congr 1; ring
          _≤ _:=QcQ _ _))
    _= _:=integral_add hfg hgh
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma ea {E: ℤ→ ℝ} (hE: QaM E) (hE0: ∀ j,0≤ E j)
    {P: ℕ} (hP: 0 < P) (h: ℤ) (S: Finset ℤ) :
    (∑ k ∈ S,E (h+k*(P:ℤ))) ≤ ∑' j: ℤ,E j:=by
  have hinj: Injective (fun k: ℤ=>h+k*(P:ℤ)) :=by
    intro k l he
    exact mul_right_cancel₀ (show (P:ℤ) ≠ 0 by exact_mod_cast hP.ne')
      (Qek he)
  rw [← Finset.sum_image (fun k _ l _ he=>hinj he)]
  exact Summable.sum_le_tsum _ (fun j _=>hE0 j) hE
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma yE {Ω: Type*} {C I: Set ℝ}
    {J: ℝ→ ℝ} {A: Ω→ ℝ→ ℂ}
    (hIC: I ⊆ C) (hi: InjOn J C) (hs: ∀ a,support (A a) ⊆ I) :
    (fun p: ℝ × Ω=>bA C J (A p.2) p.1) =
      kC I J (fun p: ℝ × Ω=> ‖A p.2 p.1‖^2) :=by
  have he (C: Set ℝ) :
      (fun p: ℝ × Ω=>bA C J (A p.2) p.1) =
      kC C J (fun p: ℝ × Ω=> ‖A p.2 p.1‖^2) :=by
    funext p
    simp only [bA,lA,kC]
    split_ifs with h <;> simp [h]
  rw [he]
  apply jL hIC hi
  intro p hp
  refine ⟨hs p.2 ?_,mem_univ _⟩
  intro hz
  apply hp
  simp [hz]
lemma lD {J: ℝ→ ℝ}
    {A: Qaa→ ℝ→ ℂ} {l u R: ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hA: Qac A.uncurry) (hs: ∀ a,support (A a) ⊆ Icc l u)
    (hR: 0 < R) (hi: InjOn J (Icc (l-R) (u+R)))
    (hd: ∀ x ∈ Ioo (l-R) (u+R),Qad J x ≠ 0) :
    Qac (fun p: ℝ × Qaa=>bA (Icc (l-R) (u+R)) J (A p.2) p.1) ∧
    Qaj (fun p: ℝ × Qaa=>bA (Icc (l-R) (u+R)) J (A p.2) p.1) :=by
  let F: ℝ × Qaa→ ℝ:=fun p=> ‖A p.2 p.1‖^2
  have hF: Qac F:=(hA.comp (continuous_snd.prodMk QaA)).norm.pow 2
  have hFs: support F ⊆ Icc l u ×ˢ (univ: Set Qaa) :=by
    intro p hp
    refine ⟨hs p.2 ?_,mem_univ _⟩
    intro hz
    exact hp (by simp [F,show A p.2 p.1= 0 from hz])
  have hFt: Qak F ⊆ Icc l u ×ˢ (univ: Set Qaa) :=
    Qbn hFs (isClosed_Icc.prod QdN)
  have hc: Qaj F:=
    (isCompact_Icc.prod QbB).of_isClosed_subset (Qbh F) hFt
  have hsub: Icc l u ⊆ Ioo (l-R) (u+R) :=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [yE Ioo_subset_Icc_self hi (fun a=>(hs a).trans hsub)]
  exact ⟨gN hJ Qbr (hi.mono Ioo_subset_Icc_self) hd hF hc
    (fun p hp=> ⟨hsub (hFt hp).1,mem_univ _⟩),aQ hJ.continuous hc⟩
lemma aS {C I: Set ℝ} {J: ℝ→ ℝ} {B: ℝ × ℝ→ ℂ}
    (hIC: I ⊆ C) (hi: InjOn J C)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hB: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) B) (hc: Qaj B)
    (hs: Qak B ⊆ I ×ˢ univ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>bA C J (fun x=>B (x,p.2)) p.1) ∧
    Qaj (fun p: ℝ × ℝ=>bA C J (fun x=>B (x,p.2)) p.1) :=by
  let F: ℝ × ℝ→ ℝ:=fun p=> ‖B p‖^2
  have hFt: Qak F ⊆ Qak B:=by
    apply closure_mono
    intro p hp hz
    exact hp (by simp [F,show B p= 0 from hz])
  have hFc: Qaj F:=hc.of_isClosed_subset (Qbh F) hFt
  have hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F:=hB.norm_sq (𝕜:= ℂ)
  have hA (a: ℝ) : support (fun x=>B (x,a)) ⊆ I:=by
    intro x hx
    exact (hs (Qaq B hx)).1
  have he:=yE (A:=fun a x=>B (x,a)) hIC hi hA
  rw [he]
  change Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (aC I J F) ∧
    Qaj (aC I J F)
  exact ⟨wK hJ hIo (hi.mono hIC) hd hF hFc (hFt.trans hs),
    bQ hJ.continuous hFc⟩
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma kP {χ: ℝ→ Qaa→ ℝ}
    (hc: Qaj χ.uncurry) (hz: ∀ a,χ 0 a= 0)
    {n P: ℕ} (hn: 0 < n) (hP: 0 < P) (h: ℤ) :
    ∃ S: Finset ℤ, (∀ k ∈ S,h+k*(P:ℤ) ≠ 0) ∧
      ∀ k ∉ S, ∀ a,χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a= 0:=by
  classical
  obtain ⟨T,hT⟩ :=pI hc hn 0
  have hinj: Injective (fun k: ℤ=>h+k*(P:ℤ)) :=by
    intro k l he
    exact mul_right_cancel₀ (show (P:ℤ) ≠ 0 by exact_mod_cast hP.ne') (Qek he)
  have hf:=T.finite_toSet.preimage hinj.injOn
  refine ⟨hf.toFinset.filter (fun k=>h+k*(P:ℤ) ≠ 0),?_,?_⟩
  · intro k hk
    exact (Finset.mem_filter.mp hk).2
  · intro k hk a
    by_cases hj: h+k*(P:ℤ) = 0
    · simp [hj,hz]
    · have hk' : h+k*(P:ℤ) ∉ T:=by
        intro hkT
        exact hk (Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hkT,hj⟩)
      simpa using hT (h+k*(P:ℤ)) hk' a
noncomputable def vA (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (c: ℕ→ ℤ→ Qaa→ ℂ) (n: ℕ) (j: ℤ) (a: Qaa) : ℝ:=
  ψ a^2*χ ((j:ℝ)/n) a^2*‖c n j a‖^2
lemma lF {ψ: Qaa→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {c: ℕ→ ℤ→ Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry) (hc: ∀ n j,Qac (c n j))
    (n: ℕ) (j: ℤ) :
    Integrable (vA ψ χ c n j) Qaf:=by
  apply Continuous.integrable_of_hasCompactSupport _ (Qap _)
  exact ((hψ.pow 2).mul ((hχ.comp (continuous_const.prodMk QaR)).pow 2)).mul
    ((hc n j).norm.pow 2)
lemma aU {ψ: Qaa→ ℝ}
    {χ W: ℝ→ Qaa→ ℝ} {c: ℕ→ ℤ→ Qaa→ ℂ}
    (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1) (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (hχW: ∀ s a,W s a ≠ 0→ χ s a= 1)
    (hW: Qac W.uncurry) (hc: ∀ n j,Qac (c n j))
    (n: ℕ) (j: ℤ) :
    (∫ a, |vA ψ χ c n j a-ψ a^2*((n:ℝ)⁻¹*W ((j:ℝ)/n) a)|
      ∂Qaf) ≤
    ∫ a, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂Qaf:=by
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>QaJ _))
  · exact ((((hc n j).norm.pow 2).sub (continuous_const.mul
      (hW.comp (continuous_const.prodMk QaR)))).abs).integrable_of_hasCompactSupport
      (Qap _)
  · filter_upwards [] with a
    exact lY (Qaw _) (hχ _ a)
      (fun hh=>hχW _ a (fun hw=>hh (by rw [hw,mul_zero]))) (hψ a)
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma xB {V: ℝ→ ℝ} {m: ℤ} {l u R: ℝ}
    (hm: m ≠ 0) (hR: 0 < R)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hd: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x) :
    InjOn (fun x=>(m:ℝ)*V x) (Icc (l-R) (u+R)) ∧
      ∀ x ∈ Ioo (l-R) (u+R),Qad (fun x=>(m:ℝ)*V x) x ≠ 0:=by
  have hsub: Icc (l-R) (u+R) ⊆ Icc (l-2*R) (u+2*R) :=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hi: InjOn V (Icc (l-R) (u+R)) :=
    (QcY (QbW _ _) hV.continuous.continuousOn
      (fun x hx=>hd x (hsub (Qbo hx)))).injOn
  have hm' : (m:ℝ) ≠ 0:=by exact_mod_cast hm
  refine ⟨?_,?_⟩
  · intro x hx y hy he
    exact hi hx hy (QdL hm' he)
  · intro x hx
    rw [QcZ _ (hV.differentiable (by simp) x)]
    exact Qcj hm' (hd x (hsub (Ioo_subset_Icc_self hx))).ne'
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma eQ (C: Set ℝ) (J: ℝ→ ℝ) (A: ℝ→ ℂ) (c: ℂ) (s: ℝ) :
    bA C J (fun x=>c*A x) s= ‖c‖^2*bA C J A s:=by
  classical
  unfold bA lA
  simp only [QeK]
  split_ifs <;> simp [QbH,mul_div_assoc]
noncomputable def bB (C: Set ℝ) (J: ℝ→ ℝ)
    (A: ℝ × ℝ→ ℂ) (ψ: ℝ→ ℝ) (p: ℝ × ℝ) : ℝ:=
  ψ p.1^2*bA C J (fun x=>A (x,p.1)) p.2
lemma nW {C: Set ℝ} {J: ℝ→ ℝ}
    {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ} :
    bB C J A ψ= fun p: ℝ × ℝ=>
      bA C J (fun x=>(ψ p.1: ℂ)*A (x,p.1)) p.2:=by
  funext p
  rw [eQ]
  simp [bB,QbQ,Qav,sq_abs]
lemma rV {K: Set ℝ} {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ}
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) A)
    (hKA: ∀ p,A p ≠ 0→ p.1 ∈ K) (hK: Qaz K)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ) (hcψ: Qaj ψ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>(ψ p.2: ℂ)*A p) ∧
      Qaj (fun p: ℝ × ℝ=>(ψ p.2: ℂ)*A p) ∧
      Qak (fun p: ℝ × ℝ=>(ψ p.2: ℂ)*A p) ⊆ K ×ˢ Qak ψ:=by
  let B: ℝ × ℝ→ ℂ:=fun p=>(ψ p.2: ℂ)*A p
  have hB: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) B:=
    (Complex.ofRealCLM.contDiff.comp (hψ.comp QcB)).mul hA
  have hsB: Qak B ⊆ K ×ˢ Qak ψ:=by
    apply Qbn _ (hK.isClosed.prod (Qbh ψ))
    intro p hp
    have ha: A p ≠ 0:=fun hz=>hp (by simp [B,hz])
    have hψn: ψ p.2 ≠ 0:=fun hz=>hp (by simp [B,hz])
    exact ⟨hKA p ha,Qaq ψ hψn⟩
  have hcB: Qaj B:=
    (hK.prod hcψ).of_isClosed_subset (Qbh B) hsB
  exact ⟨hB,hcB,hsB⟩
lemma bS {C I K: Set ℝ} {J: ℝ→ ℝ}
    {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ}
    (hIC: I ⊆ C) (hi: InjOn J C)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) A)
    (hKA: ∀ p,A p ≠ 0→ p.1 ∈ K) (hK: Qaz K) (hKI: K ⊆ I)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ) (hcψ: Qaj ψ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (bB C J A ψ) ∧
      Qaj (bB C J A ψ) :=by
  let B: ℝ × ℝ→ ℂ:=fun p=>(ψ p.2: ℂ)*A p
  obtain ⟨hB,hcB,hsB⟩ :=rV hA hKA hK hψ hcψ
  have hsBI: Qak B ⊆ I ×ˢ univ:=fun p hp=> ⟨hKI (hsB hp).1,mem_univ _⟩
  have h:=aS (C:=C) (I:=I) (J:=J) (B:=B)
    hIC hi hJ hIo hd hB hcB hsBI
  let G: ℝ × ℝ→ ℝ:=fun p=>bA C J (fun x=>B (x,p.2)) p.1
  have hswap: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Qcp: ℝ × ℝ→ ℝ × ℝ) :=
    contDiff_snd.prodMk QbE
  have hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (G ∘ Qcp) :=h.1.comp hswap
  have hc: Qaj (G ∘ Qcp) :=
    h.2.comp_homeomorph (Qel ℝ ℝ)
  have he: bB C J A ψ= G ∘ Qcp:=nW
  rw [he]
  exact ⟨hs,hc⟩
lemma mF {C K: Set ℝ} {J: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hA: support A ⊆ K) : support (bA C J A) ⊆ J '' K:=by
  classical
  intro s hs
  have hsC: s ∈ J '' C:=by
    by_contra hn
    exact hs (by simp [bA,lA,hn])
  have hp:=invFunOn_pos hsC
  refine ⟨invFunOn J C s,hA ?_,hp.2⟩
  intro hz
  exact hs (by simp [bA,lA,hsC,show A (invFunOn J C s) = 0 from hz])
lemma kG {C K: Set ℝ} {J: ℝ→ ℝ}
    {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ}
    (hJ: Qac J) (hK: Qaz K) (hKA: ∀ p,A p ≠ 0→ p.1 ∈ K) :
    Qak (bB C J A ψ) ⊆ Qak ψ ×ˢ (J '' K) :=by
  apply Qbn _ ((Qbh ψ).prod (hK.image hJ).isClosed)
  intro p hp
  have hψn: ψ p.1 ≠ 0:=fun hz=>hp (by simp [bB,hz])
  have hWn: bA C J (fun x=>A (x,p.1)) p.2 ≠ 0:=
    fun hz=>hp (by simp [bB,hz])
  exact ⟨Qaq ψ hψn,
    mF (fun x hx=>hKA (x,p.1) hx) hWn⟩
lemma uM {C K: Set ℝ} {J: ℝ→ ℝ}
    {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ}
    (hJ: Qac J) (hK: Qaz K) (hKA: ∀ p,A p ≠ 0→ p.1 ∈ K)
    (h0: 0 ∉ J '' K) :
    ∃ ε > 0, ∀ a s, |s| < ε→ bB C J A ψ (a,s) = 0:=by
  obtain ⟨ε,hε,hball⟩ :=Metric.mem_nhds_iff.mp ((hK.image hJ).isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨ε,hε,?_⟩
  intro a s hs
  by_contra hh
  have hh' :=kG hJ hK hKA (Qaq _ hh)
  exact hball (by simpa [Metric.mem_ball,Real.dist_eq] using hs) hh'.2
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma pO {χ: ℝ→ Qaa→ ℝ}
    (hc: Qaj χ.uncurry) (hz: ∀ a,χ 0 a= 0)
    {P: ℕ} (hP: 0 < P) (h: ℤ) :
    ∃ S: ℕ→ Finset ℤ,
      (∀ n,0 < n→ ∀ k ∈ S n,h+k*(P:ℤ) ≠ 0) ∧
      ∀ n,0 < n→ ∀ k ∉ S n, ∀ a,χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a= 0:=by
  classical
  have hs (n: ℕ) : ∃ S: Finset ℤ,
      (0 < n→ ∀ k ∈ S,h+k*(P:ℤ) ≠ 0) ∧
      (0 < n→ ∀ k ∉ S, ∀ a,χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a= 0) :=by
    by_cases hn: 0 < n
    · obtain ⟨S,hS,hT⟩ :=kP hc hz hn hP h
      exact ⟨S,fun _=>hS,fun _=>hT⟩
    · exact ⟨∅,fun hh=>(hn hh).elim,fun hh=>(hn hh).elim⟩
  choose S hN hT using hs
  exact ⟨S,hN,hT⟩
lemma xG
    {V: ℝ→ ℝ} {m: ℤ} {l u R: ℝ} {A₀: Qaa→ ℝ→ ℂ} {ψ₀: ℝ→ ℝ}
    (hm: m ≠ 0) (hR: 0 < R)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hdV: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (hAr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1))
    (hsupp: ∀ a,support (A₀ a) ⊆ Icc l u)
    (hψ₀: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hcψ₀: Qaj ψ₀)
    (h0: 0 ∉ (fun x=>(m:ℝ)*V x) '' Icc l u) :
    let F:=bB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1) ψ₀
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F∧ Qaj F∧
      ∃ ε > 0, ∀ a s, |s| < ε→ F (a,s) = 0:=by
  dsimp only
  have hb:=xB hm hR hV hdV
  have hKI: Icc l u ⊆ Ioo (l-R) (u+R) :=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hKA: ∀ p: ℝ × ℝ,A₀ (p.2: Qaa) p.1 ≠ 0→ p.1 ∈ Icc l u:=
    fun p hp=>hsupp _ hp
  have h:=bS Ioo_subset_Icc_self hb.1 (contDiff_const.mul hV)
    Qbr hb.2 hAr hKA isCompact_Icc hKI hψ₀ hcψ₀
  exact ⟨h.1,h.2,uM
    (continuous_const.mul hV.continuous) isCompact_Icc hKA h0⟩
end PkT
noncomputable section
open MeasureTheory Set Function
open scoped Topology ENNReal
namespace PkT
def vC (q: ℝ→ ℝ) (x: ℝ) : ℝ:= ∑' k: ℤ,q (x+k)
def eA (q: ℝ→ ℝ) : Qaa→ ℝ:=
  AddCircle.liftIoc 1 0 (vC q)
lemma lL {q: ℝ→ ℝ} (hq: Qai q) :
    Qai (vC q) :=by
  exact Measurable.tsum (fun k=>hq.comp (measurable_id.add_const (k:ℝ)))
lemma lG {q: ℝ→ ℝ} (hq: Qai q) :
    Qai (eA q) :=by
  exact ((lL hq).comp measurable_subtype_coe).comp
    (QdT 1 0).measurable
lemma gF {q: ℝ→ ℝ} {x: ℝ} (hx: x ∈ Ioc 0 1) :
    eA q (x: Qaa) = vC q x:=by
  exact AddCircle.liftIoc_coe_apply (by simpa using hx)
private def fQ: ℤ ≃ AddSubgroup.zmultiples (1:ℝ) :=
  Equiv.ofInjective (fun n: ℤ=>n • (1:ℝ)) (zsmul_left_strictMono (by norm_num: 0 < (1:ℝ))).injective
lemma sV (q: ℝ→ ℝ) (hq: Integrable q) :
    (∫ x,q x) = ∑' k: ℤ, ∫ x in Ioc (0:ℝ) 1,q (x+k) :=by
  have h:=(isAddFundamentalDomain_Ioc (by norm_num: (0:ℝ)<1) 0).integral_eq_tsum'' q hq
  rw [← fQ.tsum_eq] at h
  have he (k: ℤ) (x: ℝ) : fQ k +ᵥ x= x+(k:ℝ) :=by
    change (k • (1:ℝ))+x= x+(k:ℝ)
    simp [QbR]
  simpa only [he,Qba] using h
lemma mL (q: ℝ→ ℝ≥0∞) :
    (∫⁻ x,q x) = ∑' k: ℤ, ∫⁻ x in Ioc (0:ℝ) 1,q (x+k) :=by
  have h:=(isAddFundamentalDomain_Ioc (by norm_num: (0:ℝ)<1) 0).lintegral_eq_tsum'' q
  rw [← fQ.tsum_eq] at h
  have he (k: ℤ) (x: ℝ) : fQ k +ᵥ x= x+(k:ℝ) :=by
    change (k • (1:ℝ))+x= x+(k:ℝ)
    simp [QbR]
  simpa only [he,Qba] using h
lemma rS {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    IntegrableOn (vC q) (Ioc 0 1) :=by
  refine ⟨(lL hm).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ x in Ioc (0:ℝ) 1, ‖vC q x‖ₑ) ≤
        ∫⁻ x in Ioc (0:ℝ) 1, ∑' k: ℤ, ‖q (x+k)‖ₑ:=
      lintegral_mono (fun x=>enorm_tsum_le_tsum_enorm)
    _= ∑' k: ℤ, ∫⁻ x in Ioc (0:ℝ) 1, ‖q (x+k)‖ₑ:=
      lintegral_tsum (fun k=>(hm.comp (measurable_id.add_const (k:ℝ))).enorm.aemeasurable)
    _= ∫⁻ x, ‖q x‖ₑ:=(mL (fun x=> ‖q x‖ₑ)).symm
    _ < ∞ :=hq.hasFiniteIntegral
lemma oW {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    (∫ x in Ioc (0:ℝ) 1,vC q x) = ∫ x,q x:=by
  change (∫ x in Ioc (0:ℝ) 1, ∑' k: ℤ,q (x+k)) = ∫ x,q x
  rw [integral_tsum]
  · exact (sV q hq).symm
  · exact fun k=>(hm.comp (measurable_id.add_const (k:ℝ))).aestronglyMeasurable
  · rw [← mL (fun x=> ‖q x‖ₑ)]
    exact hq.hasFiniteIntegral.ne
lemma uA {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    Integrable (eA q) Qaf:=by
  have hp: MeasurePreserving (fun x: ℝ=>(x:Qaa))
      (volume.restrict (Ioc (0:ℝ) 1)) Qaf:=by
    simpa [QcS] using QeG 1 0
  apply (hp.integrable_comp (lG hm).aestronglyMeasurable).1
  exact (rS hm hq).congr
    (ae_restrict_of_forall_mem Qcm (fun x hx=>(gF hx).symm))
lemma bU {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    (∫ a,eA q a ∂Qaf) = ∫ x,q x:=by
  have he:=Qez 1 0 (eA q)
  simp only [Qba,QcS,ENNReal.ofReal_one,
    one_smul] at he
  rw [← he]
  exact (setIntegral_congr_fun Qcm (fun x hx=>gF hx)).trans
    (oW hm hq)
lemma tV (x: ℝ) (k: ℤ) : ((x+k: ℝ):Qaa) = (x:Qaa) :=by
  have h: ((k:ℝ):Qaa) = 0:=
    (QdU 1).2 ⟨k,by simp⟩
  rw [QbS,h,Qcf]
lemma sS (q: ℝ→ ℝ) (s: Set Qaa) :
    eA (((fun x: ℝ=>(x:Qaa)) ⁻¹' s).indicator q) =
      s.indicator (eA q) :=by
  classical
  funext a
  let x: ℝ:=(Qcq 1 0 a).1
  have hx: x ∈ Ioc (0:ℝ) 1:=by simpa using (Qcq 1 0 a).2
  have ha: (x:Qaa) = a:=(Qcq 1 0).symm_apply_apply a
  rw [← ha]
  by_cases hs: (x:Qaa) ∈ s
  · simp only [indicator_of_mem hs,gF hx,vC]
    apply tsum_congr
    intro k
    exact indicator_of_mem (by simpa only [mem_preimage,tV] using hs) q
  · simp only [indicator_of_notMem hs,gF hx,vC]
    have hz (k: ℤ) : (((fun x: ℝ=>(x:Qaa)) ⁻¹' s).indicator q) (x+k) = 0:=
      indicator_of_notMem (by simpa only [mem_preimage,tV] using hs) q
    simp only [hz,tsum_zero]
lemma bC {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    ((volume: Measure ℝ).withDensityᵥ q).map (fun x: ℝ=>(x:Qaa)) =
      AddCircle.haarAddCircle.withDensityᵥ (eA q) :=by
  ext s hs
  rw [VectorMeasure.map_apply _ QbD hs,
    withDensityᵥ_apply hq (QbD hs),
    withDensityᵥ_apply (uA hm hq) hs,
    ← integral_indicator (QbD hs),← integral_indicator hs]
  rw [← sS]
  exact (bU (hm.indicator (QbD hs))
    (hq.indicator (QbD hs))).symm
lemma jI {q r: ℝ→ ℝ}
    (hqm: Qai q) (hqi: Integrable q) (hrm: Qai r) (hri: Integrable r) :
    (∫ a, |eA q a-eA r a| ∂Qaf) ≤
      ∫ x, |q x-r x| :=by
  exact kL hqi hri (uA hqm hqi)
    (uA hrm hri) QbD
    (bC hqm hqi) (bC hrm hri)
lemma cS {ι: Type*} {l: Filter ι} {q r: ι→ ℝ→ ℝ}
    (hqm: ∀ᶠ n in l,Qai (q n)) (hqi: ∀ᶠ n in l,Integrable (q n))
    (hrm: ∀ᶠ n in l,Qai (r n)) (hri: ∀ᶠ n in l,Integrable (r n))
    (ht: Filter.Tendsto (fun n=> ∫ x, |q n x-r n x|) l (𝓝 0)) :
    Filter.Tendsto (fun n=> ∫ a, |eA (q n) a-eA (r n) a|
      ∂Qaf) l (𝓝 0) :=by
  apply squeeze_zero' (Qbe (fun _=>integral_nonneg (fun _=>QaJ _))) ?_ ht
  filter_upwards [hqm,hqi,hrm,hri] with n hqm hqi hrm hri
  exact jI hqm hqi hrm hri
lemma pX (q: ℝ→ ℝ) (x: ℝ) (j: ℤ) :
    vC q (x+j) = vC q x:=by
  have h:=(Equiv.addLeft j).tsum_eq (fun k: ℤ=>q (x+k))
  change (∑' k: ℤ,q (x+(j:ℝ)+(k:ℝ))) = ∑' k: ℤ,q (x+(k:ℝ))
  rw [← h]
  apply tsum_congr
  intro k
  congr 1
  change x+(j:ℝ)+(k:ℝ) = x+((j+k:ℤ):ℝ)
  simp only [Int.cast_add,QcL]
lemma sU (q: ℝ→ ℝ) (x: ℝ) :
    eA q (x:Qaa) = ∑' k: ℤ,q (x+k) :=by
  let y: ℝ:=(Qcq 1 0 (x:Qaa)).1
  have hy: y ∈ Ioc (0:ℝ) 1:=by simpa using (Qcq 1 0 (x:Qaa)).2
  have hxy: (y:Qaa) = (x:Qaa) :=
    (Qcq 1 0).symm_apply_apply (x:Qaa)
  have hz: ((y-x:ℝ):Qaa) = 0:=by rw [Qce,hxy,Qcw]
  obtain ⟨k,hk⟩ :=(QdU 1).1 hz
  have he: y= x+(k:ℝ) :=by simpa only [QcR,QaN] using eq_add_of_sub_eq' hk.symm
  rw [← hxy,gF hy,he,pX]
  rfl
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma nF {I: Set ℝ} {J q: ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0) (hq: Qai q) :
    Qai (lA I J (invFunOn J I) (Qad J) q) :=by
  classical
  let S:=J '' I
  let g:=S.piecewise (invFunOn J I) (fun _=>0)
  have hS: Qao S:=mB hJ hIo hd
  have hgi: QbI (invFunOn J I) S:=by
    rintro y ⟨x,hx,rfl⟩
    exact (cD hJ hIo hinj hx
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hx)).continuousAt.continuousWithinAt
  have hg: Qai g:=hgi.measurable_piecewise continuous_const.continuousOn hS.measurableSet
  have he: lA I J (invFunOn J I) (Qad J) q=
      S.indicator (fun y=>q (g y)/|Qad J (g y)|) :=by
    funext y
    by_cases hy: y ∈ S
    · change S.indicator (fun y=>q (invFunOn J I y)/|Qad J (invFunOn J I y)|) y= _
      simp [g,hy]
    · change S.indicator (fun y=>q (invFunOn J I y)/|Qad J (invFunOn J I y)|) y= _
      simp only [indicator_of_notMem hy]
  rw [he]
  have hD: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Qad J) :=hJ.deriv'
  exact ((hq.comp hg).div ((hD.continuous.measurable.comp hg).abs)).indicator hS.measurableSet
lemma uJ {q: Qaa→ ℝ} (hq: Qai q) (o: ℝ) :
    Qai (oA o q) :=
  (hq.comp QbD).indicator Qcm
lemma vF {I: Set ℝ} {J q: ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0) (hq: Qai q) (n j: ℝ) :
    Qai (nA I J (invFunOn J I) (Qad J) q n j) :=by
  have hm:=nF hJ hIo hinj hd (hq.const_mul n)
  unfold nA rB
  exact (hm.comp ((measurable_const.mul measurable_id).sub_const j |>.div_const (j/n))).const_mul |j/n|⁻¹
lemma yG {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hc: Qaj F)
    (hs: Qak F ⊆ I ×ˢ univ) {ε: ℝ} (hε: 0 < ε)
    (hz: ∀ a s, |s| < ε→ F (a,s) = 0) :
    Qac (vB I J F).uncurry∧
      ∃ A > 0, ∃ M: ℕ,
        (∀ s y,A < |s| → vB I J F s y= 0) ∧
        ∀ s y, (M:ℝ) < |y| → vB I J F s y= 0:=by
  have hSm:=wK hJ hIo hinj hd hF hc hs
  obtain ⟨D,A,hD,hA,hx,ha⟩ :=rR (I:=I) hJ.continuous hc
  have hsmooth:=fI (L:=(1:ℝ)) (β:=(0:ℝ))
    (hSm.comp (contDiff_snd.prodMk QbE)) hε (show
      ∀ s a, |s| < ε→ aC I J F (a,s) = 0 from fun s a hh=>by
        simp [aC,hz _ _ hh])
  obtain ⟨M,hM⟩ :=QdO (A*((1:ℝ)*D+|(0:ℝ)|))
  refine ⟨hsmooth.continuous,max A 1,lt_max_of_lt_right Qdx,M,?_,?_⟩
  · intro s y hh
    exact eD (fun s a hh=>ha a s hh) (Qbd (QaU _ _) hh)
  · intro s y hy
    exact xE (by norm_num) hA hD
      (fun s a hh=>ha a s hh) (fun s a hh=>hx a s hh) (Qbd hM hy)
lemma aE {K: ℝ→ ℝ→ ℝ} {A: ℝ} {M n P: ℕ}
    (hK: Qac K.uncurry) (_hA: 0 < A)
    (hs: ∀ s y,A < |s| → K s y= 0)
    (hy: ∀ s y, (M:ℝ) < |y| → K s y= 0)
    ( _hn: 0 < n) (hP: 0 < P) (h: ℤ) :
    Qac (sA K P h n) ∧ Integrable (sA K P h n) :=by
  have hc:=tJ (n:=n) h hK hs hy hP
  refine ⟨hc,hc.integrable_of_hasCompactSupport ?_⟩
  apply QcD (isCompact_Icc (a:= -A) (b:=A))
  intro t ht
  apply kF hs
  by_contra hh
  exact ht ⟨(abs_le.mp (Qdu hh)).1,(abs_le.mp (Qdu hh)).2⟩
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma gD {J: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {c: ℕ→ ℤ→ Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry) (hc: ∀ n j,Qac (c n j))
    (o: ℝ) {n: ℕ} (hn: 0 < n) {j: ℤ} (hj: j ≠ 0) :
    Qai (nA I J (invFunOn J I) (Qad J)
      (oA o (vA ψ χ c n j)) n j) ∧
    Integrable (nA I J (invFunOn J I) (Qad J)
      (oA o (vA ψ χ c n j)) n j) :=by
  have hq: Qac (vA ψ χ c n j) :=
    ((hψ.pow 2).mul ((hχ.comp (continuous_const.prodMk QaR)).pow 2)).mul
      ((hc n j).norm.pow 2)
  exact ⟨vF hJ hIo hinj hd
      (uJ hq.measurable o) n j,
    zD hIo.measurableSet
      (mB hJ hIo hd).measurableSet
      (fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt) hinj
      (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd
      (tB (lF hψ hχ hc n j) o)
      (by exact_mod_cast hn) (by exact_mod_cast hj)⟩
lemma xN
    {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hcF: Qaj F)
    (hsF: Qak F ⊆ I ×ˢ univ) {ε: ℝ} (hε: 0 < ε)
    (hz: ∀ a s, |s| < ε→ F (a,s) = 0)
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {c: ℕ→ ℤ→ Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry) (hc: ∀ n j,Qac (c n j))
    (o: ℝ) {P: ℕ} (hP: 0 < P) (h: ℤ) (S: ℕ→ Finset ℤ)
    (hSN: ∀ n,0 < n→ ∀ k ∈ S n,h+k*(P:ℤ) ≠ 0)
    (ht: Tendsto (fun n: ℕ=> ∫ t, |(∑ k ∈ S n,
      nA I J (invFunOn J I) (Qad J)
        (oA o (vA ψ χ c n (h+k*(P:ℤ))))
        n ((h+k*(P:ℤ):ℤ):ℝ) t)-
      sA (vB I J F) P h n t|) atTop (𝓝 0)) :
    Tendsto (fun n: ℕ=> ∫ a, |eA (fun t=> ∑ k ∈ S n,
      nA I J (invFunOn J I) (Qad J)
        (oA o (vA ψ χ c n (h+k*(P:ℤ))))
        n ((h+k*(P:ℤ):ℤ):ℝ) t) a-
      eA (sA (vB I J F) P h n) a|
      ∂Qaf) atTop (𝓝 0) :=by
  obtain ⟨hK,A,hA,M,hsK,hyK⟩ :=yG hJ hIo hinj hd hF hcF hsF hε hz
  have hreg (n: ℕ) (hn: 0 < n) :=aE hK hA hsK hyK hn hP h
  apply cS (ht:=ht)
  · filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
    exact (S n).measurable_fun_sum (fun k hk=>
      (gD hJ hIo hinj hd hψ hχ hc o hn (hSN n hn k hk)).1)
  · filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
    exact integrable_finsetSum _ (fun k hk=>
      (gD hJ hIo hinj hd hψ hχ hc o hn (hSN n hn k hk)).2)
  · filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
    exact (hreg n hn).1.measurable
  · filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
    exact (hreg n hn).2
lemma aJ {X Y Z E: Type*} [Qas X] [Qas Y]
    [Qas Z] [AddCommMonoid E] [Qcx E]
    (ν: VectorMeasure X E) {f: X→ Y} {g: Y→ Z} (hf: Qai f) (hg: Qai g) :
    (ν.map f).map g= ν.map (g ∘ f) :=by
  ext s hs
  rw [VectorMeasure.map_apply _ hg hs,VectorMeasure.map_apply _ hf (hg hs),
    VectorMeasure.map_apply _ (hg.comp hf) hs]
  rfl
lemma cR {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf) (hqm: Qai q₀)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hIo: Qao I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n j: ℝ} (hn: 0 < n) (hjn: j ≠ 0) :
    (AddCircle.haarAddCircle.withDensityᵥ q).map
        (fun a=>(((j+(j/n)*J a)/n: ℝ) : Qaa)) =
      AddCircle.haarAddCircle.withDensityᵥ
        (eA (nA I J₀ (invFunOn J₀ I) (Qad J₀) q₀ n j)) :=by
  have hqi: Integrable q₀:=by
    rw [← uC hq₀ hq₀s]
    exact tB hq o
  have hD: ∀ x ∈ I,QbC J₀ (Qad J₀ x) I x:=
    fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hp:=gP hq hq₀ hq₀s hqs hj hJ.continuous.measurable hJe
    hIo.measurableSet (mB hJ hIo hd).measurableSet hD hinj
    (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hn hjn
  have h:=congrArg (fun ν: VectorMeasure ℝ ℝ=>ν.map (fun t: ℝ=>(t:Qaa))) hp
  have hf: Qai (fun a=>(j+(j/n)*J a)/n) :=
    (measurable_const.add (hj.const_mul _)).div_const n
  have hg: Qai (fun t: ℝ=>(t:Qaa)) :=QbD
  rw [aJ _ hf hg] at h
  rw [bC
    (vF hJ hIo hinj hd hqm n j)
    (zD hIo.measurableSet
      (mB hJ hIo hd).measurableSet hD hinj
      (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hqi hn hjn)] at h
  exact h
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma unfolded_diff_mass {I: Set ℝ} {J g D q w: ℝ→ ℝ} {n j: ℝ}
    (hI: QaX I) (hJ: ∀ x ∈ I,QbC J (D x) I x)
    (hinj: InjOn J I) (hg: ∀ x ∈ I,g (J x) = x) (hd: ∀ x ∈ I,D x ≠ 0)
    (hn: 0 < n) (hj: j ≠ 0) :
    (∫ t, |nA I J g D q n j t-nA I J g D w n j t|) =
      ∫ x in I, |q x-w x| :=by
  let B:=lA I J g D (fun x=> |q x-w x|)
  have hb: (∫ y,B y) = ∫ x in I, |q x-w x| :=by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=J '' I) (f:=B)
      (fun y hy=>by simp [B,lA,hy]),integral_image_eq_integral_abs_deriv_smul hI hJ hinj]
    apply setIntegral_congr_fun hI
    intro x hx
    dsimp only
    rw [QaK,show B (J x) = _ from mO hg hx]
    field_simp [hd x hx]
  let s:=j/n
  have h (t: ℝ) : |nA I J g D q n j t-nA I J g D w n j t| =
      (|s|⁻¹*n)*B ((n*t-j)/s) :=by
    unfold nA rB B lA
    by_cases hy: (n*t-j)/s ∈ J '' I
    · simp only [s] at hy ⊢
      simp only [indicator_of_mem hy, ← QbG, ← sub_div,QaW,abs_inv,abs_abs,
        QaD hn,Qbl]
      ring
    · simp only [s] at hy ⊢; simp [hy]
  simp_rw [h]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y=>B ((y-j)/s)),
    integral_sub_right_eq_self (fun y=>B (y/s)),Measure.integral_comp_div,hb]
  simp only [QaK,abs_inv,QaD hn]
  field_simp [s,hj,hn.ne']
lemma vM
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {Pr V: ℝ→ ℝ} {m: ℤ} {δ: ℕ→ ℝ} {H: ℕ→ Qaa→ Qaa}
    {o l u R: ℝ}
    (hm: m ≠ 0)
    (hH: ∀ n (x: ℝ),H n (x: Qaa) = ((n:ℝ)*(Pr x+δ n*x) : Qaa))
    (hA: ∀ a x,x ∈ Ioc o (o+1) → A ((x: Qaa),a) = A₀ a x)
    (hA₀: ∀ a,Qab ℝ 2 (A₀ a)) (hAc: Qac A₀.uncurry)
    (hAd: Qac (fun p: Qaa × ℝ=>Qad (A₀ p.1) p.2))
    (hAr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1))
    (hsupp: ∀ a,support (A₀ a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hPr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Pr)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (hPV: Qad Pr= V)
    (hdV: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (h0: 0 ∉ (fun x=>(m:ℝ)*V x) '' Icc l u)
    (hHc: ∀ n,Qac (H n)) (hAcont: Qac A) (hδt: Tendsto δ atTop (𝓝 0))
    {I: Set ℝ} {J₀: ℝ→ ℝ} {J: Qaa→ ℝ} {o' : ℝ}
    {χ: ℝ→ Qaa→ ℝ} {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀) (hIo: Qao I)
    (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    (hj: Qai J) (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hψ₀: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hcψ₀: Qaj ψ₀)
    (hsψ₀: Qak ψ₀ ⊆ Ioc o' (o'+1) ∩ I)
    (heψ: ∀ x ∈ Ioc o' (o'+1),ψ₀ x= ψ (x: Qaa))
    (hψc: Qac ψ) (hχc: Qac χ.uncurry) (hcχ: Qaj χ.uncurry)
    (hzχ: ∀ a,χ 0 a= 0)
    (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1) (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (hχW: ∀ s a,bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s ≠ 0→ χ s a= 1)
    {Q: ℕ} (hQ: 0 < Q) (h: ℤ) :
    let F:=bB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1) ψ₀
    ∃ S: ℕ→ Finset ℤ,
      (∀ n,0 < n→ ∀ k ∈ S n,h+k*(Q:ℤ) ≠ 0) ∧
      (∀ n,0 < n→ ∀ k ∉ S n, ∀ a,χ (((h+k*(Q:ℤ):ℤ):ℝ)/n) a= 0) ∧
      Tendsto (fun n: ℕ=> ∫ a, |eA (fun t=> ∑ k ∈ S n,
        nA I J₀ (invFunOn J₀ I) (Qad J₀)
          (oA o' (vA ψ χ
            (fun n j=>iA m (H n) A j) n (h+k*(Q:ℤ))))
          n ((h+k*(Q:ℤ):ℤ):ℝ) t) a-
        eA (sA (vB I J₀ F) Q h n) a|
        ∂Qaf) atTop (𝓝 0) :=by
  let B: ℝ × ℝ→ ℂ:=fun p=>A₀ (p.2: Qaa) p.1
  let F:=bB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) B ψ₀
  change ∃ S, _
  obtain ⟨hF,hcF,ε,hε,hz⟩ :=xG hm hR hV hdV hAr
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hψ₀ hcψ₀ h0
  have hKA: ∀ p: ℝ × ℝ,B p ≠ 0→ p.1 ∈ Icc l u:=
    fun p hp=>Ioc_subset_Icc_self (hsupp _ hp)
  have hsF: Qak F ⊆ (Ioc o' (o'+1) ∩ I) ×ˢ univ:=by
    intro p hp
    exact ⟨hsψ₀ (kG (continuous_const.mul hV.continuous)
      isCompact_Icc hKA hp).1,mem_univ _⟩
  have hFlift: ∀ x ∈ Ioc o' (o'+1), ∀ s,
      F (x,s) = ψ (x: Qaa)^2*
        bA (Icc (l-R) (u+R)) (fun u=>(m:ℝ)*V u) (A₀ (x: Qaa)) s:=by
    intro x hx s
    simp only [F,bB,heψ x hx,B]
  obtain ⟨S,hSN,hST⟩ :=pO hcχ hzχ hQ h
  refine ⟨S,hSN,hST,?_⟩
  have hsI: Qak F ⊆ I ×ˢ univ:=fun p hp=> ⟨(hsF hp).1.2,mem_univ _⟩
  let c:=fun n j=>iA m (H n) A j
  have hc (n j) : Qac (c n j) :=eB (hHc n) hAcont j
  apply xN hJ hIo hinj hd hF hcF hsI hε hz hψc hχc hc o' hQ h S hSN
  let W:=fun s a=>bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s
  have hbranch:=xB hm hR hV hdV
  have hW:=lD (contDiff_const.mul hV) hAc
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hR hbranch.1 hbranch.2
  have hmass:=cM hm hH hA hA₀ hAc hAd hsupp hlo huo hlu hR
    hPr hV hPV hdV hHc hAcont hδt
  have hfreeze:=oO hJ hIo hinj hd hF hcF hsI hε hz hQ h
  apply QeV QdQ
    (by simpa only [Qba] using hmass.add hfreeze)
  · exact .of_forall fun _=>integral_nonneg fun _=>QaJ _
  filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
  let i:=fun k: ℤ=>h+k*(Q:ℤ)
  let q:=vA ψ χ c n
  let w:=fun j: ℤ=>fun a=>ψ a^2*((n:ℝ)⁻¹*W ((j:ℝ)/n) a)
  let E:=fun j: ℤ=> ∫ a, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂Qaf
  let U:=fun j: ℤ=>fun v: Qaa→ ℝ=>nA I J₀
    (invFunOn J₀ I) (Qad J₀) (oA o' v) n j
  have hE: QaM E:=by
    simpa [E,W,c] using vG (W:=W) hW.1 hW.2 (hc n) (pK (hHc n) hAcont) hn 0
  have hiq (j: ℤ) :=lF hψc hχc hc n j
  have hiw (j: ℤ) : Integrable (w j) Qaf:=
    ((hψc.pow 2).mul (continuous_const.mul (hW.1.comp (continuous_const.prodMk QaR)))).integrable_of_hasCompactSupport
      (Qap _)
  have hD x (_: x ∈ I) :=(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt (s:=I)
  have hiU (k) (hk: k ∈ S n) {v} (hv: Integrable v Qaf) : Integrable (U (i k) v) :=
    zD hIo.measurableSet (mB hJ hIo hd).measurableSet
      hD hinj hinj.leftInvOn_invFunOn hd (tB hv o') (by exact_mod_cast hn)
      (by exact_mod_cast hSN n hn k hk)
  have he (j: ℤ) : oA o' (w j) = fun x=>(n:ℝ)⁻¹*F (x,(j:ℝ)/n) :=by
    apply uC
    · intro x hx; rw [hFlift x hx]; dsimp [w,W]; ring
    · intro x hx; exact (hsF (Qaq F (show F (x,(j:ℝ)/n) ≠ 0 from fun hz=>hx (by simp [hz])))).1.1
  have hoff (k: ℤ) (hk: k ∉ S n) (x: ℝ) : F (x,((i k:ℤ):ℝ)/n) = 0:=by
    by_contra hh
    rw [hFlift x (hsF (Qaq F hh)).1.1] at hh
    have h1:=hχW _ _ (right_ne_zero_of_mul hh)
    rw [hST n hn k hk] at h1; norm_num at h1
  have hlead (t: ℝ) : (∑ k ∈ S n,U (i k) (w (i k)) t) = gB (vB I J₀ F) Q h n t:=by
    dsimp only [U]; simp_rw [he]; exact tM I J₀ F hn Q h (S n) hoff t
  have hdiff (k) (hk: k ∈ S n) :=(hiU k hk (hiq (i k))).sub (hiU k hk (hiw (i k)))
  have hmass1 (k) (hk: k ∈ S n) : (∫ t, |U (i k) (q (i k)) t-U (i k) (w (i k)) t|) ≤ E (i k) :=by
    let j:=i k
    let d:=fun a=> |q j a-w j a|
    have hd' : Integrable (oA o' d) :=tB ((hiq j).sub (hiw j)).abs o'
    rw [show (∫ t, |U (i k) (q (i k)) t-U (i k) (w (i k)) t|) = _ from
      unfolded_diff_mass hIo.measurableSet hD hinj hinj.leftInvOn_invFunOn hd (by exact_mod_cast hn) (by exact_mod_cast hSN n hn k hk)]
    have hpt x: |oA o' (q j) x-oA o' (w j) x| = oA o' d x:=by
      by_cases hx: x ∈ Ioc o' (o'+1) <;> simp [oA,hx,d]
    simp_rw [show i k= j from rfl,hpt]
    apply (setIntegral_le_integral hd' (.of_forall fun x=>by rw [← hpt]; positivity)).trans
    rw [jK]
    exact aU hψ hχ hχW (W:=W) hW.1 hc n j
  obtain ⟨hK,A',hA',M,hKs,hKy⟩ :=yG hJ hIo hinj hd hF hcF hsI hε hz
  have hiLead:=integrable_finsetSum (S n) (fun k hk=>hiU k hk (hiw (i k)))
  have hiFine:=(aE hK hA' hKs hKy hn hQ h).2
  apply (mY ((integrable_finsetSum _ (fun k hk=>hiU k hk (hiq (i k)))).sub hiLead).abs
    (hiLead.sub hiFine).abs).trans
  apply Qbu
  swap
  · simp only [hlead]; exact Qbf
  simp_rw [← Qdb]
  exact (yT (S n) hdiff).trans
    ((Qcb hmass1).trans (ea hE (fun _=>integral_nonneg fun _=>QaJ _) hQ h (S n)))
end PkT
end
end
end
end
end
end OAI
namespace OAI
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology
open Set Function Filter
open scoped Topology NNReal
open MeasureTheory Filter Set
open MeasureTheory Set Function
open scoped Topology ENNReal
open scoped Topology BigOperators
open MeasureTheory Set Filter
open scoped Topology FourierTransform
open MeasureTheory Set Filter Asymptotics
open MeasureTheory Set Filter Function
namespace PkT
open MeasureTheory Set Filter Function
open scoped Topology BigOperators FourierTransform
lemma fM {A: Qaa→ ℝ→ ℂ}
    (hA: ∀ a x, ‖A a x‖ = ‖A 0 x‖) (C: Set ℝ) (V: ℝ→ ℝ) (a: Qaa) :
    bA C V (A a) = bA C V (A 0) :=by
  unfold bA
  congr 1
  funext x
  rw [hA a x]
end PkT
namespace PkT
open MeasureTheory Set Filter Function
open scoped Topology BigOperators FourierTransform
def rA (I: Set ℝ) (J₀: ℝ→ ℝ) (ψ: Qaa→ ℝ)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ) (n: ℕ) : Qaa→ ℝ:=
  eA (fun t=> ∑ j ∈ S,
    nA I J₀ (invFunOn J₀ I) (Qad J₀)
      (oA 0 (vA ψ χ
        (fun n j=>iA m (H n) A j) n j)) n j t)
lemma uL
    {I: Set ℝ} {J₀: ℝ→ ℝ} {ψ: Qaa→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ} {H: ℕ→ Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} {S: Finset ℤ} {n: ℕ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀) (hIo: Qao I)
    (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A)
    (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) :
    Integrable (rA I J₀ ψ χ m H A S n) Qaf:=by
  have hreg (j: ℤ) (hj: j ∈ S) :=gD hJ hIo hinj hd hψ hχ
    (fun n j=>eB (m:=m) (hH n) hA j) 0 hn (hS j hj)
  exact uA
    (QcF _ (fun j hj=>(hreg j hj).1))
    (integrable_finsetSum _ (fun j hj=>(hreg j hj).2))
lemma nH {X: Type*} [Qas X] {μ: Measure X}
    {f g h: X→ ℝ} (hf: Integrable f μ) (hg: Integrable g μ) (hh: Integrable h μ) :
    (∫ x, |f x-h x| ∂μ) ≤ (∫ x, |f x-g x| ∂μ)+(∫ x, |g x-h x| ∂μ) :=by
  calc
    _≤ ∫ x, |f x-g x|+|g x-h x| ∂μ:=
      integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
        (fun x=>abs_sub_le _ _ _)
    _= _:=integral_add (hf.sub hg).abs (hg.sub hh).abs
end PkT
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PkT
lemma ib {f: ℝ→ ℝ} (hf: Qab ℝ 1 f) (a: ℝ) :
    |f a - ∫ x in a..a+1,f x| ≤ ∫ x in a..a+1, |Qad f x| :=by
  have hc: Qac (fun x=> |Qad f x|) :=(hf.continuous_deriv (by norm_num)).abs
  have hbound (x: ℝ) (hx: x ∈ Icc a (a+1)) :
      |f a-f x| ≤ ∫ t in a..a+1, |Qad f t| :=by
    have hFTC:=intervalIntegral.integral_deriv_eq_sub
      (fun t _=>hf.differentiable (by norm_num) t)
      ((hf.continuous_deriv (by norm_num)).intervalIntegrable (a:=a) (b:=x))
    calc
      _= |∫ t in a..x,Qad f t| :=by rw [hFTC,abs_sub_comm]
      _≤ ∫ t in a..x, |Qad f t| :=by
        simpa only [Qav] using QeA hx.1 (f:=Qad f)
      _≤ ∫ t in a..a+1, |Qad f t| :=by
        exact intervalIntegral.integral_mono_interval Qbf hx.1 hx.2
          (Qbe (fun _=>QaJ _)) (hc.intervalIntegrable _ _)
  calc
    _= |∫ x in a..a+1, (f a-f x)| :=by
      rw [intervalIntegral.integral_sub Qcv (hf.continuous.intervalIntegrable _ _)]
      simp
    _≤ ∫ x in a..a+1, |f a-f x| :=by
      simpa only [Qav] using QeA (by linarith: a≤ a+1)
        (f:=fun x=>f a-f x)
    _≤ ∫ _ in a..a+1, (∫ t in a..a+1, |Qad f t|) :=
      intervalIntegral.integral_mono_on (by linarith) ((continuous_const.sub hf.continuous).abs.intervalIntegrable _ _)
        Qcv hbound
    _= _:=by simp
lemma kZ {f: ℝ→ ℝ} (hf: Qab ℝ 1 f)
    (hi: Integrable f) (hdi: Integrable (fun x=> |Qad f x|)) (a: ℝ) :
    QaM (fun j: ℤ=>f (a+j)) ∧
      |(∑' j: ℤ,f (a+j)) - ∫ x,f x| ≤ ∫ x, |Qad f x| :=by
  let c (j: ℤ) := ∫ x in (a+j)..(a+j+1),f x
  let b (j: ℤ) := ∫ x in (a+j)..(a+j+1), |Qad f x|
  let e (j: ℤ) :=f (a+j)-c j
  have hc: HasSum c (∫ x,f x) :=hi.hasSum_intervalIntegral a
  have hb: HasSum b (∫ x, |Qad f x|) :=hdi.hasSum_intervalIntegral a
  have heB (j: ℤ) : ‖e j‖ ≤ b j:=by
    exact ib hf (a+j)
  have he: QaM e:=hb.summable.of_norm_bounded heB
  have hid (j: ℤ) : e j+c j= f (a+j) :=by dsimp [e,c]; ring
  have hsum: HasSum (fun j: ℤ=>f (a+j)) ((∑' j,e j)+(∫ x,f x)) :=
    (he.hasSum.add hc).congr_fun (fun j=>(hid j).symm)
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq,add_sub_cancel_right]
  calc
    _≤ ∑' j, ‖e j‖ :=by simpa only [Qav] using norm_tsum_le_tsum_norm he.norm
    _≤ ∑' j,b j:=he.norm.tsum_le_tsum heB hb.summable
    _= _:=hb.tsum_eq
lemma lU {f: ℝ→ ℝ} (hf: Qab ℝ 1 f)
    (hi: Integrable f) (hdi: Integrable (fun x=> |Qad f x|))
    {h: ℝ} (hh: 0 < h) (a: ℝ) :
    QaM (fun j: ℤ=>f (a+h*j)) ∧
      |h*(∑' j: ℤ,f (a+h*j)) - ∫ x,f x| ≤ h*∫ x, |Qad f x| :=by
  let g: ℝ→ ℝ:=fun x=>f (h*x)
  have hg: Qab ℝ 1 g:=hf.comp (contDiff_const.mul Qbm)
  have hgi: Integrable g:=hi.comp_mul_left' hh.ne'
  have hd (x: ℝ) : Qad g x= Qad f (h*x)*h:=by
    simpa only [g,Qbw,QaN] using (((hf.differentiable (by norm_num) (h*x)).hasDerivAt).comp x
      ((hasDerivAt_id x).const_mul h)).deriv
  have hdgi: Integrable (fun x=> |Qad g x|) :=by
    simp_rw [hd,QaW,QaD hh]
    exact (hdi.comp_mul_left' hh.ne').mul_const h
  have hid (j: ℤ) : g (a/h+j) = f (a+h*j) :=by
    dsimp [g]; congr 1; field_simp
  obtain ⟨hs,hb⟩ :=kZ hg hgi hdgi (a/h)
  simp_rw [hid] at hs hb
  refine ⟨hs, ?_⟩
  have hgint: (∫ x,g x) = h⁻¹*(∫ x,f x) :=by
    exact (Measure.integral_comp_mul_left f h).trans (by rw [QaD (inv_pos.mpr hh)]; rfl)
  have hdint: (∫ x, |Qad g x|) = ∫ x, |Qad f x| :=by
    simp_rw [hd,QaW,QaD hh]
    rw [integral_mul_const,Measure.integral_comp_mul_left (fun x=> |Qad f x|) h]
    rw [QaD (inv_pos.mpr hh)]
    simp only [QaK]
    field_simp
  rw [hgint,hdint] at hb
  calc
    _= |h*((∑' j: ℤ,f (a+h*j)) - h⁻¹*(∫ x,f x))| :=by
      congr 1
      rw [QbG, ← QbU,mul_inv_cancel₀ hh.ne',QaZ]
    _= h*|(∑' j: ℤ,f (a+h*j)) - h⁻¹*(∫ x,f x)| :=by
      rw [QaW,QaD hh]
    _≤ _:=QaF hb hh.le
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma uV {f: ℝ→ ℝ} (hf: Qab ℝ 1 f)
    (hi: Integrable f) (hdi: Integrable (fun x=> |Qad f x|))
    {h: ℝ} (hh: h ≠ 0) (a: ℝ) :
    QaM (fun j: ℤ=>f (a+h*j)) ∧
      |(|h| *(∑' j: ℤ,f (a+h*j))) - ∫ x,f x| ≤ |h| *∫ x, |Qad f x| :=by
  rcases lt_or_gt_of_ne hh with hh | hh
  · obtain ⟨hs,hb⟩ :=lU hf hi hdi (h:= -h) (by linarith) a
    have he (j: ℤ) : f (a+h*j) = f (a+(-h)*(-j:ℤ)) :=by
      push_cast; congr 1; ring
    have ht: (∑' j: ℤ,f (a+h*j)) = ∑' j: ℤ,f (a+(-h)*j) :=by
      simp_rw [he]
      exact (Equiv.neg ℤ).tsum_eq (fun j: ℤ=>f (a+(-h)*j))
    refine ⟨?_,?_⟩
    · simpa only [Qbw,he] using hs.comp_injective (neg_injective: Injective (Neg.neg: ℤ→ ℤ))
    · rw [abs_of_neg hh,ht]
      exact hb
  · simpa only [QaD hh] using lU hf hi hdi hh a
lemma dS {f: ℝ→ ℝ} (hf: Qab ℝ 1 f)
    (hi: Integrable f) (hdi: Integrable (fun x=> |Qad f x|))
    {P s L: ℝ} (hP: 0 < P) (hs: s ≠ 0) (hL: 0 < L) (y β: ℝ) :
    QaM (fun j: ℤ=>(|s| *L)⁻¹*f (((y+j*P)/s-β)/L)) ∧
      |(∑' j: ℤ, (|s| *L)⁻¹*f (((y+j*P)/s-β)/L))-
          P⁻¹*(∫ a,f a)| ≤ (|s| *L)⁻¹*(∫ a, |Qad f a|) :=by
  have hh: P/(s*L) ≠ 0:=div_ne_zero hP.ne' (Qcj hs hL.ne')
  obtain ⟨hsum,hb⟩ :=uV hf hi hdi hh ((y/s-β)/L)
  have hi' (j: ℤ) : (y/s-β)/L+(P/(s*L))*j= ((y+j*P)/s-β)/L:=by ring
  simp_rw [hi'] at hsum hb
  have hab: |P/(s*L)| = P/(|s| *L) :=by rw [Qbl,QaW,QaD hP,QaD hL]
  rw [hab] at hb
  refine ⟨hsum.mul_left _,?_⟩
  rw [tsum_mul_left]
  calc
    _= |P⁻¹*((P/(|s| *L))*(∑' j: ℤ,f (((y+j*P)/s-β)/L)) - ∫ a,f a)| :=by
      generalize (∑' j: ℤ,f (((y+j*P)/s-β)/L)) = S
      congr 1; field_simp
    _= P⁻¹*|(P/(|s| *L))*(∑' j: ℤ,f (((y+j*P)/s-β)/L)) - ∫ a,f a| :=by
      rw [QaW,QaD (inv_pos.mpr hP)]
    _≤ P⁻¹*((P/(|s| *L))*(∫ a, |Qad f a|)) :=
      QaF hb (by positivity)
    _= _:=by field_simp
lemma tU {F: ℝ × ℝ→ ℝ} {P n: ℕ} {h: ℤ} {L s: ℝ}
    (hP: 0 < P) (hs: s ≠ 0) (hL: 0 < L) (β: ℝ)
    (hF: Qab ℝ 1 (fun a=>F (s,a)))
    (hi: Integrable (fun a=>F (s,a)))
    (hd: Integrable (fun a=> |Qad (fun a=>F (s,a)) a|)) :
    |sA (nB F L β) P h n s-
      (P:ℝ)⁻¹*(∫ a,F (s,a))| ≤
      (|s| *L)⁻¹*(∫ a, |Qad (fun a=>F (s,a)) a|) :=by
  have hh:=(dS (P:=(P:ℝ)) hF hi hd (by exact_mod_cast hP) hs hL
    ((n:ℝ)*s-h) β).2
  have he: sA (nB F L β) P h n s=
      ∑' j: ℤ, (|s| *L)⁻¹*F (s,((((n:ℝ)*s-h)+j*P)/s-β)/L) :=by
    unfold sA nB
    have ht:=(Equiv.neg ℤ).tsum_eq
      (fun j: ℤ=>(|s| *L)⁻¹*F (s,((((n:ℝ)*s-h)+j*P)/s-β)/L))
    convert ht using 1
    apply tsum_congr
    intro j
    simp only [Equiv.neg_apply,QbZ]
    congr 3; ring
  rw [he]
  exact hh
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma yN {F: ℝ × ℝ→ ℝ} {D: ℝ}
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (s: ℝ) :
    Qak (fun a=>F (s,a)) ⊆ Icc (-D) D:=by
  apply Qbn _ isClosed_Icc
  intro a ha
  by_contra hn
  exact ha (hFa s a (Qco (by simpa only [mem_Icc,← abs_le] using hn)))
lemma nY {F: ℝ × ℝ→ ℝ} {D: ℝ}
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (s: ℝ) :
    Qaj (fun a=>F (s,a)) :=
  isCompact_Icc.of_isClosed_subset QcP (yN hFa s)
lemma gQ {F: ℝ × ℝ→ ℝ} {D: ℝ} {C: ℝ≥0}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (hD: 0≤ D)
    (hC: Qca C F) (s: ℝ) :
    Integrable (fun a=>F (s,a)) ∧
    Integrable (fun a=> |Qad (fun a=>F (s,a)) a|) ∧
    (∫ a, |Qad (fun a=>F (s,a)) a|) ≤ 2*D*C:=by
  have hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun a=>F (s,a)) :=
    hF.comp ((QaY (c:=s)).prodMk Qbm)
  have hc:=nY hFa s
  have hfd: Qac (Qad (fun a=>F (s,a))) :=hf.continuous_deriv (by simp)
  have hdi: Integrable (fun a=> |Qad (fun a=>F (s,a)) a|) :=
    hfd.abs.integrable_of_hasCompactSupport (hc.deriv.comp_left (Qck))
  have hl: Qca C (fun a=>F (s,a)) :=by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hC.dist_le_mul (s,a) (s,b)
  refine ⟨hf.continuous.integrable_of_hasCompactSupport hc,hdi,?_⟩
  have hzero (a: ℝ) (ha: a ∉ Icc (-D) D) : Qad (fun a=>F (s,a)) a= 0:=by
    by_contra hn
    exact ha (yN hFa s (support_deriv_subset hn))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (-D) D)
    (f:=fun a=> |Qad (fun a=>F (s,a)) a|) (fun a ha=>by rw [hzero a ha,Qck])]
  calc
    _≤ ∫ _ in Icc (-D) D, (C:ℝ) :=
      setIntegral_mono_on hdi.integrableOn (integrableOn_const (by simp)) Qdm
        (fun a _=>by simpa only [← Qav] using norm_deriv_le_of_lipschitz (x₀:=a) hl)
    _= _:=by
      rw [setIntegral_const,QeJ (by linarith: -D≤ D)]
      simp only [QaK]
      ring
lemma sH {F: ℝ × ℝ→ ℝ} {D: ℝ}
    (hF: Qac F) (hFa: ∀ s a,D < |a| → F (s,a) = 0) :
    Qac (fun s=> ∫ a,F (s,a)) :=by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k:=Icc (-D) D) isCompact_Icc
  · exact hF.continuousOn
  · intro s a _ ha
    exact hFa s a (Qco (by simpa only [mem_Icc,← abs_le] using ha))
lemma tS {F: ℝ × ℝ→ ℝ} {P n: ℕ} {h: ℤ}
    {D ε L: ℝ} {C: ℝ≥0}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (hD: 0≤ D)
    (hC: Qca C F) (hε: 0 < ε)
    (hz: ∀ s a, |s| < ε→ F (s,a) = 0)
    (hP: 0 < P) (hL: 0 < L) (β s: ℝ) :
    |sA (nB F L β) P h n s-
      (P:ℝ)⁻¹*(∫ a,F (s,a))| ≤ (ε*L)⁻¹*(2*D*C) :=by
  by_cases hs: |s| < ε
  · have he: (∫ a,F (s,a)) = 0:=by simp [hz s _ hs]
    have hk: sA (nB F L β) P h n s= 0:=by
      unfold sA nB
      simp [hz s _ hs]
    rw [hk,he,mul_zero,Qcw,Qck]
    positivity
  · have hsε: ε≤ |s| :=Qdu hs
    have hs0: s ≠ 0:=by intro hh; simp [hh] at hsε; linarith
    obtain ⟨hi,hd,hb⟩ :=gQ hF hFa hD hC s
    calc
      _≤ (|s| *L)⁻¹*(∫ a, |Qad (fun a=>F (s,a)) a|) :=
        tU hP hs0 hL β
          ((hF.comp (contDiff_const.prodMk Qbm)).of_le (by simp)) hi hd
      _≤ (|s| *L)⁻¹*(2*D*C) :=QaF hb (by positivity)
      _≤ _:=QbV
        (inv_anti₀ (by positivity) (QbV hsε hL.le)) (by positivity)
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma fS {F: ℝ × ℝ→ ℝ} {P n: ℕ} {h: ℤ}
    {A D ε L: ℝ} {C: ℝ≥0}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hFs: ∀ s a,A < |s| → F (s,a) = 0) (hA: 0≤ A)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (hD: 0≤ D)
    (hC: Qca C F) (hε: 0 < ε)
    (hz: ∀ s a, |s| < ε→ F (s,a) = 0)
    (hn: 0 < n) (hP: 0 < P) (hL: 0 < L) (β: ℝ) :
    (∫ s, |sA (nB F L β) P h n s-
      (P:ℝ)⁻¹*(∫ a,F (s,a))|) ≤ (2*A)*((ε*L)⁻¹*(2*D*C)) :=by
  obtain ⟨M,hM⟩ :=QdO (A*(L*D+|β|))
  have hk:=aE (h:=h) (n:=n)
    (fI (L:=L) (β:=β) hF hε hz).continuous
    (show 0 < max A 1 from lt_max_of_lt_right Qdx)
    (fun s y hh=>eD hFs (Qbd (QaU _ _) hh))
    (fun s y hh=>xE hL hA hD hFs hFa (Qbd hM hh)) hn hP
  have hZ:=sH hF.continuous hFa
  have hcZ: Qaj (fun s=> ∫ a,F (s,a)) :=by
    apply QcD (isCompact_Icc (a:= -A) (b:=A))
    intro s hs
    have hab: A < |s| :=Qco (by simpa only [mem_Icc,← abs_le] using hs)
    simp [hFs s _ hab]
  have hi:=(hk.2.sub ((hZ.integrable_of_hasCompactSupport hcZ).const_mul (P:ℝ)⁻¹)).abs
  have hzero (s: ℝ) (hs: s ∉ Icc (-A) A) :
      |sA (nB F L β) P h n s-(P:ℝ)⁻¹*(∫ a,F (s,a))| = 0:=by
    have hab: A < |s| :=Qco (by simpa only [mem_Icc,← abs_le] using hs)
    rw [kF (fun s y hh=>eD hFs hh) hab]
    simp [hFs s _ hab]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (-A) A) hzero]
  calc
    _≤ ∫ _ in Icc (-A) A, (ε*L)⁻¹*(2*D*C) :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) Qdm
        (fun s _=>tS hF hFa hD hC hε hz hP hL β s)
    _= _:=by
      rw [setIntegral_const,QeJ (by linarith: -A≤ A)]
      simp only [QaK]
      ring
lemma xK {F: ℝ × ℝ→ ℝ} (hc: Qaj F) :
    ∃ A D: ℝ,0≤ A∧ 0≤ D∧
      (∀ s a,A < |s| → F (s,a) = 0) ∧ (∀ s a,D < |a| → F (s,a) = 0) :=by
  obtain ⟨R,hR⟩ :=hc.isBounded.subset_closedBall (0: ℝ × ℝ)
  refine ⟨max R 0,max R 0,Qbc _ _,Qbc _ _,?_,?_⟩
  · intro s a hs
    by_contra hn
    have hh:=hR (Qaq _ hn)
    rw [Qda,QbX,Prod.norm_def] at hh
    have hh' : |s| ≤ R:=by simpa only [Qav] using (QaU ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hh'.trans (QaU _ _))) hs
  · intro s a hs
    by_contra hn
    have hh:=hR (Qaq _ hn)
    rw [Qda,QbX,Prod.norm_def] at hh
    have hh' : |a| ≤ R:=by simpa only [Qav] using (Qbc ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hh'.trans (QaU _ _))) hs
lemma oY {F: ℝ × ℝ→ ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hcF: Qaj F)
    {ε: ℝ} (hε: 0 < ε) (hz: ∀ s a, |s| < ε→ F (s,a) = 0) :
    ∃ C: ℝ,0≤ C∧ ∀ {P n: ℕ},0 < P→ 0 < n→ ∀ h: ℤ, ∀ L: ℝ,0 < L→ ∀ β: ℝ,
      (∫ s, |sA (nB F L β) P h n s-
        (P:ℝ)⁻¹*(∫ a,F (s,a))|) ≤ C/L:=by
  obtain ⟨A,D,hA,hD,hFs,hFa⟩ :=xK hcF
  obtain ⟨C,hC⟩ :=dM hF hcF
  refine ⟨(2*A)*(2*D*C)/ε,by positivity,?_⟩
  intro P n hP hn h L hL β
  have hb:=fS (h:=h) hF hFs hA hFa hD hC hε hz hn hP hL β
  convert hb using 1; ring
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma fX {I: Set ℝ} {J: ℝ→ ℝ} {L β: ℝ}
    (hIo: Qao I) (he: ∀ a ∈ I,J a= L*a+β) {a: ℝ} (ha: a ∈ I) :
    Qad J a= L:=by
  have hev: J=ᶠ[𝓝 a] (fun x=>L*x+β) :=by
    filter_upwards [hIo.mem_nhds ha] with x hx using he x hx
  rw [hev.deriv_eq]
  simp
lemma qX {I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × ℝ→ ℝ} {L β: ℝ}
    (hIo: Qao I) (hL: 0 < L) (he: ∀ a ∈ I,J a= L*a+β)
    (hs: Qak F ⊆ I ×ˢ univ) (y s: ℝ) :
    aC I J F (y,s) = L⁻¹*F ((y-β)/L,s) :=by
  classical
  have hinj: InjOn J I:=by
    intro a ha b hb hab
    rw [he a ha,he b hb] at hab
    nlinarith
  by_cases hy: y ∈ J '' I
  · obtain ⟨a,ha,rfl⟩ :=hy
    have hg:=hinj.leftInvOn_invFunOn ha
    have ht: (J a-β)/L= a:=by rw [he a ha]; field_simp; ring
    rw [aC,if_pos (mem_image_of_mem J ha),hg,fX hIo he ha,
      QaD hL,ht]
    ring
  · have ha: (y-β)/L ∉ I:=by
      intro hh
      apply hy
      refine ⟨(y-β)/L,hh,?_⟩
      rw [he _ hh]
      field_simp
      ring
    have hz: F ((y-β)/L,s) = 0:=by
      by_contra hn
      exact ha (hs (Qaq _ hn)).1
    rw [aC,if_neg hy,hz,mul_zero]
lemma dR {I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × ℝ→ ℝ} {L β: ℝ}
    (hIo: Qao I) (hL: 0 < L) (he: ∀ a ∈ I,J a= L*a+β)
    (hs: Qak F ⊆ I ×ˢ univ) :
    vB I J F= nB (F ∘ Qcp) L β:=by
  funext s y
  rw [wG,qX hIo hL he hs]
  simp only [nB,Qbs,Prod.swap_prod_mk,mul_inv_rev]
  ring
lemma wF {F: ℝ × ℝ→ ℝ}
    (hF: Qac F) (hcF: Qaj F) :
    Qac (fun s=> ∫ a,F (s,a)) ∧ Integrable (fun s=> ∫ a,F (s,a)) :=by
  obtain ⟨A,D,_,_,hFs,hFa⟩ :=xK hcF
  have hZ:=sH hF hFa
  refine ⟨hZ,hZ.integrable_of_hasCompactSupport ?_⟩
  apply QcD (isCompact_Icc (a:= -A) (b:=A))
  intro s hs
  have hab: A < |s| :=Qco (by simpa only [mem_Icc,← abs_le] using hs)
  simp [hFs s _ hab]
lemma fa {F: ℝ × ℝ→ ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hcF: Qaj F)
    {ε: ℝ} (hε: 0 < ε) (hz: ∀ s a, |s| < ε→ F (s,a) = 0)
    {P n: ℕ} (hP: 0 < P) (hn: 0 < n) (h: ℤ) {L: ℝ} (hL: 0 < L) (β: ℝ) :
    Qac (sA (nB F L β) P h n) ∧
      Integrable (sA (nB F L β) P h n) :=by
  obtain ⟨A,D,hA,hD,hFs,hFa⟩ :=xK hcF
  obtain ⟨M,hM⟩ :=QdO (A*(L*D+|β|))
  apply aE
    (fI (L:=L) (β:=β) hF hε hz).continuous
    (show 0 < max A 1 from lt_max_of_lt_right Qdx)
    (fun s y hh=>eD hFs (Qbd (QaU _ _) hh))
    (fun s y hh=>xE hL hA hD hFs hFa (Qbd hM hh)) hn hP
lemma iQ {F: ℝ × ℝ→ ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hcF: Qaj F)
    {ε: ℝ} (hε: 0 < ε) (hz: ∀ a s, |s| < ε→ F (a,s) = 0) :
    ∃ C: ℝ,0≤ C∧ ∀ {I: Set ℝ} {J: ℝ→ ℝ} {P n: ℕ},
      Qao I→ Qak F ⊆ I ×ˢ univ→ 0 < P→ 0 < n →
      ∀ h: ℤ, ∀ L: ℝ,0 < L→ ∀ β: ℝ, (∀ a ∈ I,J a= L*a+β) →
      (∫ z, |eA (sA (vB I J F) P h n) z-
        eA (fun s=>(P:ℝ)⁻¹*(∫ a,F (a,s))) z| ∂Qaf) ≤ C/L:=by
  have hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (F ∘ Qcp) :=
    hF.comp (contDiff_snd.prodMk QbE)
  have hc: Qaj (F ∘ Qcp) :=hcF.comp_homeomorph (Qel ℝ ℝ)
  have hzf: ∀ s a, |s| < ε→ (F ∘ Qcp) (s,a) = 0:=fun s a hs=>hz a s hs
  obtain ⟨C,hC,hb⟩ :=oY hf hc hε hzf
  refine ⟨C,hC,?_⟩
  intro I J P n hIo hsF hP hn h L hL β he
  rw [dR hIo hL he hsF]
  have hq:=fa hf hc hε hzf hP hn h hL β
  have hr:=wF hf.continuous hc
  calc
    _≤ ∫ s, |sA (nB (F ∘ Qcp) L β) P h n s-
        (P:ℝ)⁻¹*(∫ a,F (a,s))| :=
      jI hq.1.measurable hq.2
        (measurable_const.mul hr.1.measurable) (hr.2.const_mul _)
    _≤ _:=hb hP hn h L hL β
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma yK
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {Pr V: ℝ→ ℝ} {m: ℤ} {δ: ℕ→ ℝ} {H: ℕ→ Qaa→ Qaa}
    {o l u R: ℝ}
    (hm: m ≠ 0)
    (hH: ∀ n (x: ℝ),H n (x: Qaa) = ((n:ℝ)*(Pr x+δ n*x) : Qaa))
    (hA: ∀ a x,x ∈ Ioc o (o+1) → A ((x: Qaa),a) = A₀ a x)
    (hA₀: ∀ a,Qab ℝ 2 (A₀ a)) (hAc: Qac A₀.uncurry)
    (hAd: Qac (fun p: Qaa × ℝ=>Qad (A₀ p.1) p.2))
    (hAr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1))
    (hsupp: ∀ a,support (A₀ a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hPr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Pr)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (hPV: Qad Pr= V)
    (hdV: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (h0: 0 ∉ (fun x=>(m:ℝ)*V x) '' Icc l u)
    (hHc: ∀ n,Qac (H n)) (hAcont: Qac A) (hδt: Tendsto δ atTop (𝓝 0))
    {I: Set ℝ} {o' : ℝ}
    {χ: ℝ→ Qaa→ ℝ} {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    (hIo: Qao I)
    (hψ₀: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hcψ₀: Qaj ψ₀)
    (hsψ₀: Qak ψ₀ ⊆ Ioc o' (o'+1) ∩ I)
    (heψ: ∀ x ∈ Ioc o' (o'+1),ψ₀ x= ψ (x: Qaa))
    (hψc: Qac ψ) (hχc: Qac χ.uncurry) (hcχ: Qaj χ.uncurry)
    (hzχ: ∀ a,χ 0 a= 0)
    (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1) (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (hχW: ∀ s a,bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s ≠ 0→ χ s a= 1)
    {Q: ℕ} (hQ: 0 < Q) (h: ℤ) :
    let F:=bB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1) ψ₀
    ∃ C: ℝ,0≤ C∧ ∀ L: ℝ,0 < L→ ∀ β: ℝ,
      ∀ (J₀: ℝ→ ℝ) (J: Qaa→ ℝ),
      (∀ a ∈ I,J₀ a= L*a+β) →
      Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀→ Qai J →
      (∀ x ∈ I,J (x: Qaa) = J₀ x) →
      ∃ S: ℕ→ Finset ℤ,
        (∀ n,0 < n→ ∀ k ∈ S n,h+k*(Q:ℤ) ≠ 0) ∧
        (∀ n,0 < n→ ∀ k ∉ S n, ∀ a,χ (((h+k*(Q:ℤ):ℤ):ℝ)/n) a= 0) ∧
        ∀ η: ℝ,0 < η→ ∀ᶠ n: ℕ in atTop,
          (∫ a, |eA (fun t=> ∑ k ∈ S n,
            nA I J₀ (invFunOn J₀ I) (Qad J₀)
              (oA o' (vA ψ χ
                (fun n j=>iA m (H n) A j) n (h+k*(Q:ℤ))))
              n ((h+k*(Q:ℤ):ℤ):ℝ) t) a-
            eA (fun s=>(Q:ℝ)⁻¹*(∫ a,F (a,s))) a|
            ∂Qaf) < C/L+η:=by
  let B: ℝ × ℝ→ ℂ:=fun p=>A₀ (p.2: Qaa) p.1
  let F:=bB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) B ψ₀
  change ∃ C, _
  obtain ⟨hF,hcF,ε,hε,hz⟩ :=xG hm hR hV hdV hAr
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hψ₀ hcψ₀ h0
  have hKA: ∀ p: ℝ × ℝ,B p ≠ 0→ p.1 ∈ Icc l u:=
    fun p hp=>Ioc_subset_Icc_self (hsupp _ hp)
  have hsF: Qak F ⊆ I ×ˢ univ:=by
    intro p hp
    exact ⟨(hsψ₀ (kG (continuous_const.mul hV.continuous)
      isCompact_Icc hKA hp).1).2,mem_univ _⟩
  obtain ⟨C,hC,hBound⟩ :=iQ hF hcF hε hz
  refine ⟨C,hC,?_⟩
  intro L hL β J₀ J he hJ hj hJe
  have hinj: InjOn J₀ I:=by
    intro a ha b hb hab
    rw [he a ha,he b hb] at hab
    nlinarith
  have hd: ∀ x ∈ I,Qad J₀ x ≠ 0:=fun x hx=>by
    rw [fX hIo he hx]
    exact hL.ne'
  obtain ⟨S,hSN,hST,ht⟩ :=vM hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hδt hJ hIo hinj hd hj hJe
    hψ₀ hcψ₀ hsψ₀ heψ hψc hχc hcχ hzχ hψ hχ hχW hQ h
  refine ⟨S,hSN,hST,?_⟩
  intro η hη
  have hηt:=ht.eventually (Qdr hη)
  have hu (n: ℕ) (hn: 0 < n) :
      Integrable (eA (fun t=> ∑ k ∈ S n,
        nA I J₀ (invFunOn J₀ I) (Qad J₀)
          (oA o' (vA ψ χ
            (fun n j=>iA m (H n) A j) n (h+k*(Q:ℤ))))
          n ((h+k*(Q:ℤ):ℤ):ℝ) t)) Qaf:=by
    apply uA
    · exact (S n).measurable_fun_sum (fun k hk=>(gD hJ hIo hinj hd
        hψc hχc (fun n j=>eB (hHc n) hAcont j)
        o' hn (hSN n hn k hk)).1)
    · exact integrable_finsetSum _ (fun k hk=>(gD hJ hIo hinj hd
        hψc hχc (fun n j=>eB (hHc n) hAcont j)
        o' hn (hSN n hn k hk)).2)
  obtain ⟨hK,AK,hAK,MK,hsK,hyK⟩ :=yG hJ hIo hinj hd hF hcF hsF hε hz
  have hv (n: ℕ) (hn: 0 < n) :=aE (h:=h) hK hAK hsK hyK hn hQ
  have hw:=wF ((hF.comp (contDiff_snd.prodMk QbE)).continuous)
    (hcF.comp_homeomorph (Qel ℝ ℝ))
  have hwi: Integrable (eA (fun s=>(Q:ℝ)⁻¹*(∫ a,F (a,s))))
      Qaf:=
    uA (measurable_const.mul hw.1.measurable) (hw.2.const_mul _)
  filter_upwards [hηt,eventually_gt_atTop (0: ℕ)] with n hn hn0
  have hbn:=hBound hIo hsF hQ hn0 h L hL β he
  exact (nH (hu n hn0)
    (uA (hv n hn0).1.measurable (hv n hn0).2) hwi).trans_lt
    (by linarith)
end PkT
end
end
section
noncomputable section
open Set Function
open scoped Topology
namespace PkT
theorem xH {ι X: Type*} [Finite ι]
    [Qcx X] [CompactSpace X] (m: ι→ ℤ) (φ: X→ ℝ)
    (hm: ∀ i,m i ≠ 0) (hφ: Qac φ) :
    ∃ c: ℕ,0 < c∧
      (∀ i x, (m i: ℝ) * ((c:ℝ) + φ x) ≠ 0) ∧
      (∀ i j x y, (m i: ℝ) * ((c:ℝ) + φ x) =
        (m j: ℝ) * ((c:ℝ) + φ y) → m i= m j) :=by
  obtain ⟨R,hR⟩ :=(isCompact_range hφ).isBounded.exists_norm_le
  obtain ⟨D,hD⟩ :=(Set.finite_range (fun i=>(m i: ℝ))).isCompact.isBounded.exists_norm_le
  let B:=max R 0
  let M:=max D 0
  have hB: 0≤ B:=Qbc _ _
  have hM: 0≤ M:=Qbc _ _
  have hφB x: |φ x| ≤ B:=(hR _ (mem_range_self x)).trans (QaU _ _)
  have hmM i: |(m i: ℝ)| ≤ M:=(hD _ (mem_range_self i)).trans (QaU _ _)
  obtain ⟨c,hc⟩ :=Qcy (2*M*B+B+1)
  have hMB: 0≤ M*B:=Qbq hM hB
  have hcB: B < (c:ℝ) :=by nlinarith
  have hcp: (0:ℝ) < c:=hB.trans_lt hcB
  refine ⟨c,by exact_mod_cast hcp,?_,?_⟩
  · intro i x
    apply Qcj (by exact_mod_cast hm i)
    have ht:=(abs_le.mp (hφB x)).1
    linarith
  · intro i j x y he
    by_contra hij
    have hd: 1≤ |((m i-m j: ℤ):ℝ)| :=by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
    have he' : ((m i:ℝ)-(m j:ℝ))*(c:ℝ) = (m j:ℝ)*φ y-(m i:ℝ)*φ x:=by
      nlinarith [he]
    have hh: |(m j:ℝ)*φ y-(m i:ℝ)*φ x| ≤ 2*M*B:=calc
      _≤ |(m j:ℝ)*φ y|+|(m i:ℝ)*φ x| :=abs_sub _ _
      _= |(m j:ℝ)| *|φ y|+|(m i:ℝ)| *|φ x| :=by rw [QaW,QaW]
      _≤ M*B+M*B:=Qbu
        (Qdq (hmM j) (hφB y) (QaJ _) hM)
        (Qdq (hmM i) (hφB x) (QaJ _) hM)
      _= 2*M*B:=by ring
    rw [← he',QaW,QaD hcp] at hh
    simp only [Int.cast_sub] at hd
    nlinarith
def tE (m: ℤ) (V: ℝ→ ℝ) (K: Set (ℝ × Qaa)) :
    Set (ℝ × Qaa) :=
  (fun p: ℝ × Qaa=>((m:ℝ)*V p.1,p.2)) '' K
lemma pW {m: ℤ} {V: ℝ→ ℝ} {K: Set (ℝ × Qaa)}
    (hV: Qac V) (hK: Qaz K) : Qaz (tE m V K) :=
  hK.image ((continuous_const.mul (hV.comp QaA)).prodMk Qbi)
lemma eR {m: ℤ} (hm: m ≠ 0) {V: ℝ→ ℝ} {I: Set ℝ}
    (hV: InjOn V I) {K L: Set (ℝ × Qaa)}
    (hK: K ⊆ I ×ˢ univ) (hL: L ⊆ I ×ˢ univ) (hd: Qar K L) :
    Qar (tE m V K) (tE m V L) :=by
  rw [Qem]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have he1:=congrArg Qby he
  have he2:=congrArg Prod.snd he
  have heV: V q.1= V p.1:=QdL (by exact_mod_cast hm) he1
  have hep: q= p:=Prod.ext (hV (hL hq).1 (hK hp).1 heV) he2
  exact Set.disjoint_left.mp hd hp (hep ▸ hq)
lemma zN {m n: ℤ} {V: ℝ→ ℝ}
    {K L: Set (ℝ × Qaa)}
    (hsep: ∀ p ∈ K, ∀ q ∈ L, (m:ℝ)*V p.1 ≠ (n:ℝ)*V q.1) :
    Qar (tE m V K) (tE n V L) :=by
  rw [Qem]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  exact hsep p hp q hq (congrArg Qby he).symm
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PkT
lemma yO {H: Qaa→ Qaa} (hH: Qai H)
    (f: dA→ ℝ) :
    (∫ x,f (aB H x) ∂fA) = ∫ x,f x ∂fA:=by
  let e: dA ≃ᵐ dA:=
    { toEquiv:=aB H
      measurable_toFun:=(iC hH).measurable
      measurable_invFun:=gI hH }
  exact (iC hH).integral_comp e.measurableEmbedding f
lemma aO {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A)
    (S: Finset ℤ) (χ W: ℤ→ Qaa→ ℝ) (hχc: ∀ j,Qac (χ j))
    (ψ: Qaa→ ℝ) (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    (hχ: ∀ j a,0≤ χ j a∧ χ j a≤ 1)
    (hW: ∀ j a,W j a ≠ 0→ j ∈ S∧ χ j a= 1)
    (hE: ∀ j,Integrable (fun a=> |‖iA m H A j a‖^2-W j a|)
      Qaf)
    (hp: ∀ᵐ a ∂Qaf,
      QaM (fun j=> |‖iA m H A j a‖^2-W j a|))
    (hs: QaM (fun j=> ∫ a, |‖iA m H A j a‖^2-W j a|
      ∂Qaf)) :
    (∫ x: dA,
      ‖(ψ x.2.2:ℂ)*kA m A x-sB m H A S χ ψ (aB H x)‖^2
        ∂fA) ≤
      ∑' j: ℤ, ∫ a, |‖iA m H A j a‖^2-W j a| ∂Qaf:=by
  have he:=yO hH.measurable (fun x: dA=>
    ‖(ψ x.2.1:ℂ)*kA m A ((aB H).symm x)-sB m H A S χ ψ x‖^2)
  simp only [Qeu] at he
  change (∫ x: dA,
      ‖(ψ x.2.2:ℂ)*kA m A x-sB m H A S χ ψ (aB H x)‖^2
        ∂fA) = _ at he
  rw [he,lO hH hA S χ hχc ψ hψc]
  let E: Qaa→ Qaa→ ℝ:=fun a θ=>
    ‖uB m H A a θ-
      ∑ j ∈ S, (χ j a:ℂ)*iA m H A j a*Qal j θ‖^2
  have hEc: Qac E.uncurry:=by
    apply Continuous.pow
    apply Continuous.norm
    apply (jC hH hA).sub
    apply QaE
    intro j _hj
    exact (((Complex.continuous_ofReal.comp (hχc j)).comp QaA).mul
      ((eB hH hA j).comp QaA)).mul
      ((Qal j).continuous.comp Qbi)
  have hIc: Qac (fun a=> ∫ θ,E a θ ∂Qaf) :=by
    simpa only [setIntegral_univ] using
      QcV (μ:=Qaf) hEc QbB
  have hIi: Integrable (fun a=> ∫ θ,E a θ ∂Qaf) Qaf:=
    hIc.integrable_of_hasCompactSupport (Qap _)
  calc
    _≤ ∫ a, ∫ θ,E a θ ∂Qaf ∂Qaf:=by
      apply integral_mono_of_nonneg
      · exact Qbe (fun a=>Qbq (Qaw _)
          (integral_nonneg (fun _=>Qaw _)))
      · exact hIi
      · filter_upwards [] with a
        exact QeH (integral_nonneg (fun _=>Qaw _))
          (by nlinarith [(hψ a).1,(hψ a).2])
    _≤ _:=nK
      (fun a=>(jC hH hA).comp (continuous_const.prodMk QaR)) S χ W hχ hW hE hp hs
lemma wM {c: ℤ→ Qaa→ ℂ}
    {W: ℝ→ Qaa→ ℝ} (hc: Qaj W.uncurry)
    (hcs: ∀ a,QaM (fun j=> ‖c j a‖^2)) {n: ℕ} (hn: 0 < n) (a: Qaa) :
    QaM (fun j: ℤ=> |‖c j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|) :=by
  obtain ⟨S,hS⟩ :=pI hc hn 0
  have hw: QaM (fun j: ℤ=> |(n:ℝ)⁻¹*W ((j:ℝ)/n) a|) :=by
    apply summable_of_ne_finset_zero (s:=S)
    intro j hj
    have hz: W ((j:ℝ)/n) a= 0:=by simpa using hS j hj a
    simp [hz]
  refine Qes (f:=fun j=> ‖c j a‖^2+|(n:ℝ)⁻¹*W ((j:ℝ)/n) a|)
    (fun _=>QaJ _) (fun j=> ?_) ((hcs a).add hw)
  have hh:=abs_sub_le (‖c j a‖^2) 0 ((n:ℝ)⁻¹*W ((j:ℝ)/n) a)
  have he: |‖c j a‖^2| = ‖c j a‖^2:=QaB (Qaw _)
  simpa only [QaQ,zero_sub,abs_neg,he] using hh
lemma qO
    {m: ℤ} {H: ℕ→ Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} {W: ℝ→ Qaa→ ℝ}
    (hH: ∀ n,Qac (H n)) (hA: Qac A)
    (hWc: Qac W.uncurry) (hWk: Qaj W.uncurry)
    (S: ℕ→ Finset ℤ) (χ: ℕ→ ℤ→ Qaa→ ℝ)
    (hχc: ∀ n j,Qac (χ n j)) (hχ: ∀ n j a,0≤ χ n j a∧ χ n j a≤ 1)
    (ψ: Qaa→ ℝ) (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    (hW: ∀ (n: ℕ),0 < n→ ∀ (j: ℤ) (a: Qaa),W ((j:ℝ)/n) a ≠ 0→ j ∈ S n∧ χ n j a= 1)
    (ht: Tendsto (fun n: ℕ=> ∑' j: ℤ, ∫ a: Qaa,
      |‖iA m (H n) A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|
        ∂Qaf) atTop (𝓝 0)) :
    Tendsto (fun n=> ∫ x: dA,
      ‖(ψ x.2.2:ℂ)*kA m A x-
        sB m (H n) A (S n) (χ n) ψ (aB (H n) x)‖^2
        ∂fA) atTop (𝓝 0) :=by
  apply squeeze_zero' (Qbe (fun _=>integral_nonneg (fun _=>Qaw _))) _ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hEc (j: ℤ) : Qac (fun a=>
      |‖iA m (H n) A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|) :=by
    exact (((eB (hH n) hA j).norm.pow 2).sub
      (continuous_const.mul (hWc.comp (continuous_const.prodMk QaR)))).abs
  apply aO (hH n) hA (S n) (χ n)
    (fun j a=>(n:ℝ)⁻¹*W ((j:ℝ)/n) a) (hχc n) ψ hψc hψ (hχ n)
  · intro j a ha
    exact hW n hn j a (fun hz=>ha (by simp [hz]))
  · intro j
    exact (hEc j).integrable_of_hasCompactSupport (Qap _)
  · apply Qbe
    intro a
    exact wM hWk
      (fun a=>uG
        ((jC (hH n) hA).comp (continuous_const.prodMk QaR))) hn a
  · simpa only [QaQ] using vG hWc hWk
      (eB (hH n) hA) (pK (hH n) hA) hn 0
lemma zK
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {P V: ℝ→ ℝ} {m: ℤ} {δ: ℕ→ ℝ} {H: ℕ→ Qaa→ Qaa}
    {o l u R: ℝ}
    (hm: m ≠ 0)
    (hH: ∀ n (x: ℝ),H n (x: Qaa) = ((n:ℝ)*(P x+δ n*x) : Qaa))
    (hA: ∀ a x,x ∈ Ioc o (o+1) → A ((x: Qaa),a) = A₀ a x)
    (hA₀: ∀ a,Qab ℝ 2 (A₀ a)) (hAc: Qac A₀.uncurry)
    (hAd: Qac (fun p: Qaa × ℝ=>Qad (A₀ p.1) p.2))
    (hsupp: ∀ a,QaS (A₀ a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hP: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) P)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (hPV: Qad P= V)
    (hd: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (hHc: ∀ n,Qac (H n)) (hAcont: Qac A) (hδt: Tendsto δ atTop (𝓝 0))
    {χ: ℝ→ Qaa→ ℝ} (hχc: Qac χ.uncurry)
    (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (ψ: Qaa→ ℝ) (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    (hχW: ∀ s a,bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
      (A₀ a) s ≠ 0→ χ s a= 1)
    (S: ℕ→ Finset ℤ)
    (hS: ∀ n,0 < n→ ∀ j ∉ S n, ∀ a,χ ((j:ℝ)/n) a= 0) :
    Tendsto (fun n=> ∫ x: dA,
      ‖(ψ x.2.2:ℂ)*kA m A x-
        sB m (H n) A (S n) (fun j=>χ ((j:ℝ)/n)) ψ
          (aB (H n) x)‖^2 ∂fA) atTop (𝓝 0) :=by
  have hbranch:=xB hm hR hV hd
  have hW:=lD (contDiff_const.mul hV) hAc
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hR hbranch.1 hbranch.2
  apply qO
    (W:=fun s a=>bA (Icc (l-R) (u+R))
      (fun x=>(m:ℝ)*V x) (A₀ a) s) hHc hAcont hW.1 hW.2 S
    (fun n j=>χ ((j:ℝ)/n))
    (fun _ _=>hχc.comp (continuous_const.prodMk QaR))
    (fun _ _ _=>hχ _ _) ψ hψc hψ
  · intro n hn j a hw
    have he:=hχW ((j:ℝ)/n) a hw
    refine ⟨?_,he⟩
    by_contra hj
    have hz:=hS n hn j hj a
    linarith
  · exact cM hm hH hA hA₀ hAc hAd hsupp hlo huo hlu hR
      hP hV hPV hd hHc hAcont hδt
end PkT
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology
noncomputable section
open Set Function Filter
open scoped Topology
namespace PkT
theorem bO {ι: Type*} [Finite ι]
    (K U: ι→ Set ℝ) (hK: ∀ i,Qaz (K i)) (hU: ∀ i,Qao (U i))
    (hKU: ∀ i,K i ⊆ U i) (hdisj: QaH (Qar on K)) :
    ∃ χ: ι→ ℝ→ ℝ,
      (∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (χ i) ∧ Qaj (χ i) ∧
        Qak (χ i) ⊆ U i∧ (∀ s,0≤ χ i s∧ χ i s≤ 1) ∧
        ∀ s ∈ K i,χ i=ᶠ[𝓝 s] 1) ∧
      QaH (fun i j=>Qar (Qak (χ i)) (Qak (χ j))) :=by
  have hd: QaH (fun i j=>Qar (𝓝ˢ (K i)) (𝓝ˢ (K j))) :=
    fun i j hij=>disjoint_nhdsSet_nhdsSet (hK i).isClosed (hK j).isClosed (hdisj hij)
  obtain ⟨O,hO,hOd⟩ :=hd.exists_mem_filter_of_disjoint
  have hv i: K i ⊆ interior (O i) ∩ U i:=
    subset_inter (subset_interior_iff_mem_nhdsSet.mpr (hO i)) (hKU i)
  choose χ hχ using fun i=>xO (hK i)
    (isOpen_interior.inter (hU i)) (hv i)
  refine ⟨χ,fun i=> ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1.trans inter_subset_right,
    (hχ i).2.2.2⟩,?_⟩
  intro i j hij
  exact (hOd hij).mono ((hχ i).2.2.1.trans (inter_subset_left.trans Qbo))
    ((hχ j).2.2.1.trans (inter_subset_left.trans Qbo))
lemma cO {χ: ℝ→ ℝ} (hc: Qaj χ) :
    Qaj (fun p: ℝ × Qaa=>χ p.1) :=by
  apply (hc.prod QbB).of_isClosed_subset QcP
  apply Qbn _ ((Qbh χ).prod QdN)
  intro p hp
  exact ⟨Qaq χ hp,mem_univ _⟩
theorem cU {ι: Type*}
    (χ: ι→ ℝ→ ℝ) (hc: ∀ i,Qaj (χ i)) (hz: ∀ i,χ i 0= 0)
    (hd: QaH (fun i j=>Qar (Qak (χ i)) (Qak (χ j)))) :
    ∃ S: ℕ→ ι→ Finset ℤ,
      (∀ n i, (0:ℤ) ∉ S n i) ∧
      (∀ n,QaH (fun i j=>Qar (S n i) (S n j))) ∧
      ∀ n,0 < n→ ∀ i j,j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0:=by
  classical
  have hex (n: ℕ) (i: ι) : ∃ S: Finset ℤ,
      (∀ j ∈ S,χ i ((j:ℝ)/n) ≠ 0) ∧
      (0 < n→ ∀ (j: ℤ),χ i ((j:ℝ)/n) ≠ 0→ j ∈ S) :=by
    by_cases hn: 0 < n
    · obtain ⟨S,_hS,hS'⟩ :=vI
        (cO (hc i)) (fun _=>hz i) n hn
      refine ⟨S.filter (fun j=>χ i ((j:ℝ)/n) ≠ 0),?_,?_⟩
      · intro j hj
        exact (Finset.mem_filter.mp hj).2
      · intro _ j hj
        apply Finset.mem_filter.mpr
        exact ⟨by by_contra hh; exact hj (hS' j hh 0),hj⟩
    · exact ⟨∅,by simp,fun hh=>(hn hh).elim⟩
  choose S hS hS' using hex
  refine ⟨S,?_,?_,?_⟩
  · intro n i hi
    exact hS n i 0 hi (by simp [hz])
  · intro n i j hij
    rw [Finset.disjoint_left]
    intro k hi hj
    exact Set.disjoint_left.mp (hd hij) (Qaq (χ i) (hS n i k hi))
      (Qaq (χ j) (hS n j k hj))
  · intro n hn i j
    exact ⟨hS n i j,hS' n i hn j⟩
lemma uU {ι: Type*} (m: ι→ ℤ) (V: ℝ→ ℝ)
    (I: Set ℝ) (K: ι→ Set ℝ) (hm: ∀ i,m i ≠ 0) (hi: InjOn V I)
    (hKI: ∀ i,K i ⊆ I)
    (hsep: ∀ i j, ∀ x ∈ I, ∀ y ∈ I, (m i:ℝ)*V x= (m j:ℝ)*V y→ m i= m j)
    (hdisj: ∀ i j,i ≠ j→ m i= m j→ Qar (K i) (K j)) :
    QaH (fun i j=>Qar ((fun x=>(m i:ℝ)*V x) '' K i)
      ((fun x=>(m j:ℝ)*V x) '' K j)) :=by
  intro i j hij
  rw [Qem]
  intro z hz hz'
  obtain ⟨x,hx,hxz⟩ :=hz
  obtain ⟨y,hy,hyz⟩ :=hz'
  have he: (m i:ℝ)*V x= (m j:ℝ)*V y:=hxz.trans hyz.symm
  have he' : m i= m j:=hsep i j x (hKI i hx) y (hKI j hy) he
  rw [he'] at he
  have hm' : (m j:ℝ) ≠ 0:=by exact_mod_cast hm j
  have hxy:=hi (hKI i hx) (hKI j hy) (QdL hm' he)
  exact Set.disjoint_left.mp (hdisj i j hij he') hx (hxy ▸ hy)
theorem vU {ι: Type*} [Finite ι]
    (m: ι→ ℤ) (V: ℝ→ ℝ) (I: Set ℝ) (K U: ι→ Set ℝ)
    (hm: ∀ i,m i ≠ 0) (hV: Qac V) (hi: InjOn V I)
    (hK: ∀ i,Qaz (K i)) (hKI: ∀ i,K i ⊆ I)
    (hzero: ∀ x ∈ I,V x ≠ 0)
    (hsep: ∀ i j, ∀ x ∈ I, ∀ y ∈ I, (m i:ℝ)*V x= (m j:ℝ)*V y→ m i= m j)
    (hdisj: ∀ i j,i ≠ j→ m i= m j→ Qar (K i) (K j))
    (hU: ∀ i,Qao (U i)) (hKU: ∀ i, (fun x=>(m i:ℝ)*V x) '' K i ⊆ U i) :
    ∃ (χ: ι→ ℝ→ ℝ) (S: ℕ→ ι→ Finset ℤ),
      (∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (χ i) ∧ Qaj (χ i) ∧
        Qak (χ i) ⊆ U i∧ (∀ s,0≤ χ i s∧ χ i s≤ 1) ∧
        ∀ s ∈ (fun x=>(m i:ℝ)*V x) '' K i,χ i=ᶠ[𝓝 s] 1) ∧
      QaH (fun i j=>Qar (Qak (χ i)) (Qak (χ j))) ∧
      (∀ n i, (0:ℤ) ∉ S n i) ∧
      (∀ n,QaH (fun i j=>Qar (S n i) (S n j))) ∧
      ∀ n,0 < n→ ∀ i j,j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0:=by
  let E i:=(fun x=>(m i:ℝ)*V x) '' K i
  have hE i: Qaz (E i) :=(hK i).image (continuous_const.mul hV)
  let O i:=U i ∩ {x: ℝ | x ≠ 0}
  have hO i: Qao (O i) :=(hU i).inter isOpen_compl_singleton
  have hEO i: E i ⊆ O i:=by
    intro z hz
    refine ⟨hKU i hz,?_⟩
    obtain ⟨x,hx,rfl⟩ :=hz
    exact Qcj (by exact_mod_cast hm i) (hzero _ (hKI i hx))
  obtain ⟨χ,hχ,hχd⟩ :=bO E O hE hO hEO
    (uU m V I K hm hi hKI hsep hdisj)
  have hz i: χ i 0= 0:=by
    by_contra h
    exact ((hχ i).2.2.1 (Qaq (χ i) h)).2 rfl
  obtain ⟨S,hS,hSd,hS'⟩ :=cU χ (fun i=>(hχ i).2.1) hz hχd
  exact ⟨χ,S,fun i=> ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1.trans inter_subset_left,
    (hχ i).2.2.2⟩,hχd,hS,hSd,hS'⟩
end PkT
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace PkT
namespace vV
lemma iG
    {E: Type} {G: Type*} [QaO E] [QaP ℝ E] [Qcu ℝ E]
    [QaO G] [QaP ℝ G] [Qdh G]
    {F: E × ℝ→ G} (hF: Qab ℝ 1 F) (a b: ℝ) (x: E) :
    HasFDerivAt (fun y=> ∫ t in a..b,F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (QbM ℝ E ℝ)) x:=by
  let D: E × ℝ→ E →L[ℝ] G:=fun p=>
    (fderiv ℝ F p).comp (QbM ℝ E ℝ)
  have hD: Qac D:=hF.continuous_fderiv (by norm_num) |>.clm_comp Qbv
  obtain ⟨C,hC⟩ :=((isCompact_closedBall x 1).prod (isCompact_uIcc (a:=a) (b:=b))).exists_bound_of_continuousOn hD.continuousOn
  refine QeP
    (F:=fun y t=>F (y,t)) (F' :=fun y t=>D (y,t))
    (bound:=fun _=>C) (Qer x (by norm_num: (0:ℝ)<1)) ?_ ?_ ?_ ?_
    Qcv ?_
  · exact Eventually.of_forall (fun y=>(hF.continuous.comp (continuous_const.prodMk QaR)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk QaR)).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk QaR)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    exact hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall (fun t y _=>by
      simpa [D,Qbw] using ((hF.differentiable one_ne_zero ((QbM ℝ E ℝ) y+(0,t))).hasFDerivAt).comp y
        ((QbM ℝ E ℝ).hasFDerivAt.add_const (0,t)))
lemma lH
    {E: Type} {G: Type*} [QaO E] [QaP ℝ E] [Qcu ℝ E]
    [QaO G] [QaP ℝ G] [Qdh G]
    (n: ℕ) {F: E × ℝ→ G} (hF: Qab ℝ n F) (a b: ℝ) :
    Qab ℝ n (fun y=> ∫ t in a..b,F (y,t)) :=by
  induction n generalizing G with
  | zero=>
    apply contDiff_zero.mpr
    exact QeQ
      (show Qac (QbN (fun y t=>F (y,t))) from hF.continuous) a b
  | succ n ih=>
    let D: E × ℝ→ E →L[ℝ] G:=fun p=>
      (fderiv ℝ F p).comp (QbM ℝ E ℝ)
    have hD: Qab ℝ n D:=(hF.fderiv_right (by simp)).clm_comp QaY
    have hder (x: E) :=iG (hF.of_le (by exact_mod_cast Nat.succ_pos n)) a b x
    rw [show ((n+1: ℕ) : Qae ℕ∞) = (n: Qae ℕ∞)+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(hder x).differentiableAt, ?_, ?_⟩
    · simp
    · have heq: fderiv ℝ (fun y=> ∫ t in a..b,F (y,t)) =
          fun y=> ∫ t in a..b,D (y,t) :=by
        funext y
        exact (hder y).fderiv
      rw [heq]
      exact ih hD
lemma lI
    {E: Type} {G: Type*} [QaO E] [QaP ℝ E] [Qcu ℝ E]
    [QaO G] [QaP ℝ G] [Qdh G]
    {F: E × ℝ→ G} (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (a b: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun y=> ∫ t in a..b,F (y,t)) :=by
  rw [contDiff_infty]
  intro n
  exact lH n (hF.of_le (by exact_mod_cast (le_top: (n: ℕ∞) ≤ ⊤))) a b
end vV
lemma wU {E: Type} [QaO E] [QaP ℝ E]
    [Qcu ℝ E] {f: E→ Qaa→ ℂ}
    (hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: E × ℝ=>f p.1 (p.2: Qaa))) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=>Qax (f x) j) :=by
  have hchar: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: E × ℝ=>(Qal (-j) (p.2: Qaa) : ℂ)) :=by
    simp only [fourier_coe_apply,QcK,div_one]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp QcB)).cexp
  have h:=vV.lI (hchar.mul hf) 0 1
  have he (x: E) : Qax (f x) j=
      ∫ t in (0:ℝ)..1, (Qal (-j) (t: Qaa) : ℂ) * f x t:=by
    simpa only [one_div_one,one_smul,Qba,QaK] using
      fourierCoeff_eq_intervalIntegral (f x) j 0
  simpa only [he] using h
lemma aL (m: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>(Qal m (x: Qaa) : ℂ)) :=by
  simp only [fourier_coe_apply,QcK,div_one]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
lemma yH {m: ℤ} {H: Qaa→ Qaa}
    {Hl: ℝ→ ℝ} {A: Qaa × Qaa→ ℂ}
    (hHl: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Hl)
    (hH: ∀ t: ℝ,H (t: Qaa) = (Hl t: Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>A (p.1,p.2))) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun a: ℝ=>iA m H A j a) :=by
  apply wU
  change Qab ℝ _ (fun p: ℝ × ℝ=>A (p.2,p.1)*Qal m (H p.2))
  simp_rw [hH]
  exact (hA.comp (contDiff_snd.prodMk QbE)).mul ((aL m).comp (hHl.comp QcB))
lemma xU {m j: ℤ} {H: Qaa→ Qaa}
    {Hl: ℝ→ ℝ} {A: Qaa × Qaa→ ℂ}
    {χ: ℝ × Qaa→ ℝ} {ψ: Qaa→ ℝ} (s: ℝ)
    (hHl: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Hl)
    (hH: ∀ t: ℝ,H (t: Qaa) = (Hl t: Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hχ: xA χ)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun a: ℝ=>ψ a)) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>
      (χ (s,p.1):ℂ)*(ψ p.1:ℂ)*iA m H A j p.1*Qal m (p.2:Qaa)) :=by
  have hc: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>χ (s,(p.1:Qaa))) :=
    hχ.comp (contDiff_const.prodMk QbE)
  exact (((Complex.ofRealCLM.contDiff.comp hc).mul (Complex.ofRealCLM.contDiff.comp (hψ.comp QbE))).mul
    ((yH hHl hH hA j).comp QbE)).mul
      ((aL m).comp QcB)
end PkT
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology ENNReal
namespace PkT
lemma oG
    {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {f: X→ Y} {q: X→ ℝ} {p: Y→ ℝ}
    (hf: Qai f) (hq: Integrable q μ) (hp: Integrable p ν)
    (hq0: ∀ x,0≤ q x) (hp0: ∀ y,0≤ p y)
    (he: (μ.withDensityᵥ q).map f= ν.withDensityᵥ p) :
    (μ.withDensity (fun x=>Qau (q x))).map f=
      ν.withDensity (fun y=>Qau (p y)) :=by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs]
  rw [← ofReal_integral_eq_lintegral_ofReal hq.integrableOn (Eventually.of_forall hq0),
    ← ofReal_integral_eq_lintegral_ofReal hp.integrableOn (Eventually.of_forall hp0)]
  congr 1
  have h:=congrArg (fun v: VectorMeasure Y ℝ=>v s) he
  simpa only [VectorMeasure.map_apply _ hf hs,withDensityᵥ_apply hq (hf hs),
    withDensityᵥ_apply hp hs] using h
lemma oH {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hq: ∀ t,0≤ q t) (y: ℝ) : 0≤ lA I J g D q y:=by
  classical
  simp only [lA,QeK]
  split_ifs
  · exact Qdn (hq _) (QaJ _)
  · rfl
lemma gH {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hq: ∀ t,0≤ q t) {n: ℝ} (hn: 0≤ n) (j t: ℝ) :
    0≤ nA I J g D q n j t:=by
  unfold nA rB
  exact Qbq (inv_nonneg.mpr (QaJ _))
    (oH (fun a=>Qbq hn (hq a)) _)
lemma mD {q: ℝ→ ℝ} (hq: ∀ t,0≤ q t) (z: Qaa) :
    0≤ eA q z:=by
  unfold eA vC
  exact tsum_nonneg (fun k=>hq _)
def tA (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ)
    (p: Qaa × Qaa) : ℂ:=
  (ψ p.1:ℂ)*(χ ((j:ℝ)/n) p.1:ℂ)*iA m (H n) A j p.1*Qal m p.2
lemma jQ (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ) (n: ℕ) (x: dA) :
    sB m (H n) A S (fun j=>χ ((j:ℝ)/n)) ψ x=
      ∑ j ∈ S,kA j (tA ψ χ m H A n j) x:=rfl
lemma yU (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ)
    (p: Qaa × Qaa) :
    ‖tA ψ χ m H A n j p‖^2=
      vA ψ χ (fun n j=>iA m (H n) A j) n j p.1:=by
  simp only [tA,QaC,show ‖Qal m p.2‖ = 1 from QbY _,
    QaN,QbH,QbQ,Qav,sq_abs,vA]
lemma nL (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) (a b: Qaa) :
    ‖tA ψ χ m H A n j (a,b)‖ =
      ‖tA ψ χ m H A n j (a,0)‖ :=by
  simp only [tA,QaC,show ‖Qal m b‖ = 1 from QbY _,
    show ‖Qal m (0:Qaa)‖ = 1 from QbY _]
lemma lZ {X Y: Type*} [Qas X] [Qas Y]
    (μ: Measure X) {ζ: X→ Y} {w: Y→ ℝ≥0∞}
    (hζ: Qai ζ) (hw: Qai w) :
    (μ.withDensity (w ∘ ζ)).map ζ= (μ.map ζ).withDensity w:=by
  ext s hs
  rw [Measure.map_apply hζ hs,withDensity_apply _ (hζ hs),withDensity_apply _ hs]
  rw [← lintegral_indicator (hζ hs), ← lintegral_indicator hs,
    lintegral_map (hw.indicator hs) hζ]
  apply lintegral_congr
  intro x
  rfl
lemma zH
    {φ: Qaa→ Qaa} (hφ: Qai φ) {j: ℤ}
    {B: Qaa × Qaa→ ℂ} {q: Qaa→ ℝ}
    (hq: Qai q) (hB: ∀ p, ‖B p‖^2= q p.1) :
    qA φ j B=
      (AddCircle.haarAddCircle.withDensity (fun a=>Qau (q a))).map
        (fun a=>j • φ a) :=by
  unfold qA
  have he: (fun p: Qaa × Qaa=>Qau (‖B p‖^2)) =
      (fun a=>Qau (q a)) ∘ Qby:=funext (fun p=>congrArg _ (hB p))
  rw [he]
  change Measure.map ((fun a=>j • φ a) ∘ Qby) _= _
  rw [← Measure.map_map (show Qai (fun a=>j • φ a) from hφ.const_smul j) QaV,
    lZ pA QaV hq.ennreal_ofReal]
  simp only [pA,Measure.map_fst_prod,measure_univ,one_smul]
lemma zG (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (c: ℕ→ ℤ→ Qaa→ ℂ) (n: ℕ) (j: ℤ) (a: Qaa) :
    0≤ vA ψ χ c n j a:=by unfold vA; positivity
lemma aI {q: Qaa→ ℝ} (hq: ∀ a,0≤ q a)
    (o x: ℝ) : 0≤ oA o q x:=by
  classical
  simp only [oA,QeK]
  split_ifs
  · exact hq _
  · rfl
lemma bL {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf) (hqm: Qai q₀)
    (hq0: ∀ a,0≤ q a) (hq00: ∀ x,0≤ q₀ x)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hIo: Qao I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n j: ℝ} (hn: 0 < n) (hjn: j ≠ 0) :
    (AddCircle.haarAddCircle.withDensity (fun a=>Qau (q a))).map
        (fun a=>(((j+(j/n)*J a)/n: ℝ) : Qaa)) =
      AddCircle.haarAddCircle.withDensity
        (fun z=>Qau
          (eA (nA I J₀ (invFunOn J₀ I) (Qad J₀) q₀ n j) z)) :=by
  have hqi: Integrable q₀:=by
    rw [← uC hq₀ hq₀s]
    exact tB hq o
  have hD: ∀ x ∈ I,QbC J₀ (Qad J₀ x) I x:=
    fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hmi:=vF hJ hIo hinj hd hqm n j
  have hii:=zD hIo.measurableSet
    (mB hJ hIo hd).measurableSet hD hinj
    (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hqi hn hjn
  exact oG
    (AddCircle.measurable_mk'.comp ((measurable_const.add (hj.const_mul _)).div_const n))
    hq (uA hmi hii) hq0
    (mD (gH hq00 hn.le j))
    (cR hq hqm hq₀ hq₀s hqs hj hJ hJe hIo hinj hd hn hjn)
lemma wa (J: Qaa→ ℝ) (n: ℝ) (j: ℤ) (a: Qaa) :
    j • (((1+J a/n)/n: ℝ) : Qaa) =
      ((((j:ℝ)+((j:ℝ)/n)*J a)/n: ℝ) : Qaa) :=by
  rw [← Qdj]
  congr 1
  simp only [QcR]
  ring
lemma lP {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    {B: Qaa × Qaa→ ℂ}
    (hq: Integrable q Qaf) (hqmeas: Qai q) (hqm: Qai q₀)
    (hB: ∀ p, ‖B p‖^2= q p.1) (hq00: ∀ x,0≤ q₀ x)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hIo: Qao I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n: ℝ} {j: ℤ} (hn: 0 < n) (hjn: j ≠ 0) :
    qA (fun a=>(((1+J a/n)/n:ℝ):Qaa)) j B=
      AddCircle.haarAddCircle.withDensity
        (fun z=>Qau
          (eA (nA I J₀ (invFunOn J₀ I) (Qad J₀) q₀ n j) z)) :=by
  have hσ: Qai (fun a=>(((1+J a/n)/n:ℝ):Qaa)) :=
    AddCircle.measurable_mk'.comp ((measurable_const.add (hj.div_const n)).div_const n)
  rw [zH hσ hqmeas hB]
  simp_rw [wa]
  exact bL hq hqm
    (fun a=>(hB (a,0)) ▸ Qaw _) hq00 hq₀ hq₀s hqs hj hJ hJe hIo hinj hd hn
    (by exact_mod_cast hjn)
lemma tH
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {A: Qaa × Qaa→ ℂ}
    {J: Qaa→ ℝ} {J₀: ℝ→ ℝ} {o: ℝ} {I: Set ℝ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A)
    (hψs: ∀ x ∈ Ioc o (o+1),ψ (x:Qaa) ≠ 0→ x ∈ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qao I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n: ℕ} {j: ℤ} (hn: 0 < n) (hjn: j ≠ 0) :
    qA (fun a=>(((1+J a/n)/n:ℝ):Qaa)) j
      (tA ψ χ m H A n j) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qau
        (eA (nA I J₀ (invFunOn J₀ I) (Qad J₀)
          (oA o (vA ψ χ
            (fun n j=>iA m (H n) A j) n j)) n j) z)) :=by
  let C n j:=iA m (H n) A j
  let q:=vA ψ χ C n j
  have hC n j: Qac (C n j) :=eB (hH n) hA j
  have hq: Qac q:=
    ((hψ.pow 2).mul ((hχ.comp (continuous_const.prodMk QaR)).pow 2)).mul
      ((hC n j).norm.pow 2)
  have hqs: support (oA o q) ⊆ Ioc o (o+1) ∩ I:=by
    intro x hx
    have hxI: x ∈ Ioc o (o+1) :=by
      by_contra hh
      exact hx (by simp [oA,hh])
    refine ⟨hxI,hψs x hxI ?_⟩
    intro hz
    exact hx (by simp [oA,hxI,q,vA,hz])
  exact lP
    (lF hψ hχ hC n j) hq.measurable
    (uJ hq.measurable o)
    (yU ψ χ m H A n j)
    (aI (zG ψ χ C n j) o)
    (fun _ hx=>by simp only [oA,indicator_of_mem hx]; rfl)
    (hqs.trans inter_subset_left) (hqs.trans inter_subset_right)
    hj hJ hJe hIo hinj hd (by exact_mod_cast hn) hjn
lemma wV {A B: Qaa × Qaa→ ℂ}
    (hA: Qac A) (hB: Qac B)
    {φ: Qaa→ Qaa} (hφ: Qac φ) {m k: ℤ}
    (hdisj: m= k→ Qar (support A) (support B)) (n: ℤ) :
    (∫ x: dA,Qay ℂ (kA m A x)*kA k B (jD φ n x)
      ∂fA) = 0:=by
  let B' : Qaa × Qaa→ ℂ:=fun p=>Qal n (k • φ p.1)*B p
  have hb' : Qac B' :=
    ((Qal n).continuous.comp ((hφ.comp QaA).const_smul k)).mul hB
  have he (x: dA) : kA k B (jD φ n x) = kA k B' x:=by
    rw [lV]
    dsimp [kA,B']
    ring
  simp_rw [he]
  rw [tP hA hb']
  split_ifs with hmk
  · apply integral_eq_zero_of_ae
    filter_upwards [] with p
    by_cases ha: A p= 0
    · simp [ha]
    · have hb: B p= 0:=by
        by_contra hh
        exact Set.disjoint_left.mp (hdisj hmk) ha hh
      simp [B',hb]
  · rfl
lemma rO {ι: Type*} [Qan ι]
    (m: ι→ ℤ) (A: ι→ Qaa × Qaa→ ℂ)
    (hA: ∀ i,Qac (A i)) {φ: Qaa→ Qaa} (hφ: Qac φ)
    (hd: ∀ i j,i ≠ j→ m i= m j→ Qar (support (A i)) (support (A j)))
    (n: ℤ) :
    (∫ x: dA,Qay ℂ (∑ i,kA (m i) (A i) x)*
        (∑ i,kA (m i) (A i) (jD φ n x)) ∂fA) =
      ∑ i, ∫ z,Qal n z ∂qA φ (m i) (A i) :=by
  classical
  have ht: Qac (jD φ n) :=
    (continuous_fst.add ((hφ.comp (continuous_fst.comp Qbi)).const_smul n)).prodMk
      Qbi
  have hc (i j: ι) : Qac (fun x: dA=>
      Qay ℂ (kA (m i) (A i) x)*kA (m j) (A j) (jD φ n x)) :=
    (Complex.continuous_conj.comp (eC (hA i))).mul
      ((eC (hA j)).comp ht)
  have hi (i j: ι) : Integrable (fun x: dA=>
      Qay ℂ (kA (m i) (A i) x)*kA (m j) (A j) (jD φ n x)) fA:=
    (hc i j).integrable_of_hasCompactSupport (Qap _)
  simp_rw [map_sum,Qcr,QcJ]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hi i j))]
  apply Qbg rfl
  intro i _
  rw [integral_finsetSum _ (fun j _=>hi i j),Qcc i]
  · exact (iX hφ (hA i) (m i) n).symm
  · intro j _ hji
    exact wV (hA i) (hA j) hφ (hd i j hji.symm) n
  · intro hi
    exact (hi (Qdd i)).elim
end PkT
end
end
end
end
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
lemma xV {q r: ℝ→ ℝ} (hq: Qai q) (hr: Qai r)
    (hqi: Integrable q) (hri: Integrable r) :
    eA (fun x=>q x+r x) =ᵐ[Qaf]
      fun z=>eA q z+eA r z:=by
  apply (uA (hq.add hr) (hqi.add hri)).ae_eq_of_withDensityᵥ_eq
    ((uA hq hqi).add (uA hr hri))
  rw [← bC (hq.add hr) (hqi.add hri),
    withDensityᵥ_add hqi hri,
    withDensityᵥ_add (uA hq hqi) (uA hr hri)]
  have he:=map_add (VectorMeasure.mapGm (fun x: ℝ=>(x:Qaa)))
    (volume.withDensityᵥ q) (volume.withDensityᵥ r)
  change (volume.withDensityᵥ q+volume.withDensityᵥ r).map _=
    (volume.withDensityᵥ q).map _+(volume.withDensityᵥ r).map _ at he
  rw [he,bC hq hqi,bC hr hri]
lemma xI {ι: Type*} (S: Finset ι) (q: ι→ ℝ→ ℝ)
    (hq: ∀ i ∈ S,Qai (q i)) (hqi: ∀ i ∈ S,Integrable (q i)) :
    eA (fun x=> ∑ i ∈ S,q i x) =ᵐ[Qaf]
      fun z=> ∑ i ∈ S,eA (q i) z:=by
  classical
  induction S using Finset.induction_on with
  | empty=>
    filter_upwards [] with z
    simp [eA,vC,AddCircle.liftIoc,Set.domRestrict]
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    have hh:=xV (hq i (Finset.mem_insert_self i S))
      (QcF S (fun j hj=>hq j (Qen hj)))
      (hqi i (Finset.mem_insert_self i S))
      (integrable_finsetSum S (fun j hj=>hqi j (Qen hj)))
    have ht:=ih (fun j hj=>hq j (Qen hj))
      (fun j hj=>hqi j (Qen hj))
    filter_upwards [hh,ht] with z hz ht
    rw [hz,ht]
lemma qW {p: Qaa→ ℝ} (hp: Qai p)
    (hp0: ∀ z,0≤ p z) (v: Qaa→ ℂ) :
    (∫ z,v z ∂AddCircle.haarAddCircle.withDensity (fun z=>Qau (p z))) =
      ∫ z, (p z:ℂ)*v z ∂Qaf:=by
  rw [QdW hp.ennreal_ofReal
    (by filter_upwards [] with z; finiteness)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [QbP (hp0 z),Complex.real_smul]
lemma vJ
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {A: Qaa × Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A) (n: ℕ) (j: ℤ) :
    Qac (tA ψ χ m H A n j) :=by
  unfold tA
  exact ((((Complex.continuous_ofReal.comp hψ).comp QaA).mul
    (Complex.continuous_ofReal.comp (hχ.comp (continuous_const.prodMk QaA)))).mul
    ((eB (hH n) hA j).comp QaA)).mul
      ((Qal m).continuous.comp Qbi)
theorem mP
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {A: Qaa × Qaa→ ℂ}
    {J: Qaa→ ℝ} {J₀: ℝ→ ℝ} {I: Set ℝ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A)
    (hψs: ∀ x ∈ Ioc (0:ℝ) 1,ψ (x:Qaa) ≠ 0→ x ∈ I)
    (hj: Qac J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qao I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n: ℕ} {S: Finset ℤ} (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) (k: ℤ) :
    let φ:=fun a=>(((1+J a/n)/n:ℝ):Qaa)
    let f:=sB m (H n) A S (fun j=>χ ((j:ℝ)/n)) ψ
    (∫ x: dA,Qay ℂ (f x)*f (jD φ k x) ∂fA) =
      ∫ z, (rA I J₀ ψ χ m H A S n z:ℂ)*Qal k z
        ∂Qaf:=by
  classical
  dsimp only
  let φ:=fun a=>(((1+J a/n)/n:ℝ):Qaa)
  let B:=tA ψ χ m H A n
  let q:=fun j: ℤ=>nA I J₀ (invFunOn J₀ I) (Qad J₀)
    (oA 0 (vA ψ χ
      (fun n j=>iA m (H n) A j) n j)) n j
  have hφ: Qac φ:=
    (Qev 1).comp ((continuous_const.add (hj.div_const n)).div_const n)
  have hB j: Qac (B j) :=vJ hψ hχ hH hA n j
  have hreg j (hjS: j ∈ S) :=gD hJ hIo hinj hd hψ hχ
    (fun n j=>eB (m:=m) (hH n) hA j) 0 hn (hS j hjS)
  have hqm j (hjS: j ∈ S) : Qai (q j) :=(hreg j hjS).1
  have hqi j (hjS: j ∈ S) : Integrable (q j) :=(hreg j hjS).2
  have hq0 j: ∀ t,0≤ q j t:=
    gH (aI
      (zG ψ χ _ n j) 0) (Qbb n) j
  have hds j (hjS: j ∈ S) : qA φ j (B j) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qau (eA (q j) z)) :=
    tH hψ hχ hH hA (by simpa using hψs) hj.measurable
      hJ hJe hIo hinj hd hn (hS j hjS)
  have hfold:=xI S q hqm hqi
  have hint j (hjS: j ∈ S) : Integrable
      (fun z=>(eA (q j) z:ℂ)*Qal k z) Qaf:=
    (uA (hqm j hjS) (hqi j hjS)).ofReal.mul_bdd
      (Qal k).continuous.aestronglyMeasurable
      (ae_of_all _ (fun z=>le_of_eq (QbY _)))
  have hc:=rO (fun j: S=>(j:ℤ))
    (fun j: S=>B j) (fun j=>hB j) hφ
    (fun i j hij he=>(hij (QbK he)).elim) k
  have hsum (x: dA) : (∑ j: S,kA (j:ℤ) (B j) x) =
      ∑ j ∈ S,kA j (B j) x:=Qeo S (fun j=>kA j (B j) x)
  simp_rw [hsum] at hc
  rw [Qeo S (fun j=> ∫ z,Qal k z ∂qA φ j (B j))] at hc
  simp only [jQ]
  change (∫ x: dA,Qay ℂ (∑ j ∈ S,kA j (B j) x)*
      (∑ j ∈ S,kA j (B j) (jD φ k x)) ∂fA) = _
  rw [hc]
  calc
    _= ∑ j ∈ S, ∫ z, (eA (q j) z:ℂ)*Qal k z
        ∂Qaf:=by
      apply Qbg rfl
      intro j hjS
      rw [hds j hjS]
      exact qW (lG (hqm j hjS))
        (mD (hq0 j)) (Qal k)
    _= ∫ z, (∑ j ∈ S, (eA (q j) z:ℂ))*Qal k z
        ∂Qaf:=by
      simp_rw [Qcr]
      exact (integral_finsetSum _ hint).symm
    _= _:=by
      apply integral_congr_ae
      filter_upwards [hfold] with z hz
      change (∑ j ∈ S, (eA (q j) z:ℂ))*Qal k z=
        (eA (fun t=> ∑ j ∈ S,q j t) z:ℂ)*Qal k z
      rw [hz,Complex.ofReal_sum]
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
lemma wJ {J q: ℝ→ ℝ} {I: Set ℝ} :
    support (lA I J (invFunOn J I) (Qad J) q) ⊆ J '' Qak q:=by
  intro y hy
  have hyI: y ∈ J '' I:=by
    by_contra hh
    exact hy (by simp [lA,hh])
  have hx:=invFunOn_pos hyI
  refine ⟨invFunOn J I y,Qaq q ?_,hx.2⟩
  intro hq
  exact hy (by simp [lA,hyI,hq])
lemma zO {J q: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qac J) (hq: Qaj q) :
    Qaj (lA I J (invFunOn J I) (Qad J) q) :=by
  apply QcD (hq.image hJ)
  intro y hy
  exact notMem_support.mp (fun hh=>hy (wJ hh))
lemma kQ {J q: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hq: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) q) (hc: Qaj q)
    (hs: Qak q ⊆ I) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (lA I J (invFunOn J I) (Qad J) q) :=by
  classical
  let g:=invFunOn J I
  have hM: Qaz (J '' Qak q) :=hc.image hJ.continuous
  have hD: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Qad J) :=hJ.deriv'
  rw [Qdl]
  intro y
  by_cases hy: y ∈ J '' Qak q
  · obtain ⟨x,hx,rfl⟩ :=hy
    have hxI:=hs hx
    have hyI: J x ∈ J '' I:=mem_image_of_mem J hxI
    have hg:=cD hJ hIo hinj hxI
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hxI)
    have hge: g (J x) = x:=hinj (invFunOn_pos hyI).1 hxI (invFunOn_pos hyI).2
    have hden: Qcn ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun y=> |Qad J (g y)|) (J x) :=
      (contDiffAt_abs (by simpa only [hge] using hd x hxI)).comp (J x)
        (hD.contDiffAt.comp (J x) hg)
    have hquot:=(hq.contDiffAt.comp (J x) hg).div hden
      (by simpa only [hge] using abs_ne_zero.mpr (hd x hxI))
    apply hquot.congr_of_eventuallyEq
    filter_upwards [(mB hJ hIo hd).mem_nhds hyI] with z hz
    simp only [lA,indicator_of_mem hz,g]
    rfl
  · apply (Qdt (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact notMem_support.mp (fun hh=>hz (wJ hh))
lemma qK {J q: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hq: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) q) (hc: Qaj q)
    (hs: Qak q ⊆ I) (n j: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (nA I J (invFunOn J I) (Qad J) q n j) :=by
  have hmul: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=>n*q x) :=contDiff_const.mul hq
  have hcs: Qaj (fun x=>n*q x) :=hc.mul_left
  have hs' : Qak (fun x=>n*q x) ⊆ I:=tsupport_mul_subset_right.trans hs
  have hh:=kQ hJ hIo hinj hd hmul hcs hs'
  unfold nA rB
  exact contDiff_const.mul (hh.comp ((contDiff_const.mul Qbm).sub QaY |>.div_const _))
lemma fK {J q: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qac J) (hc: Qaj q) {n j: ℝ} (hn: n ≠ 0) (hj: j ≠ 0) :
    Qaj (nA I J (invFunOn J I) (Qad J) q n j) :=by
  have hh:=zO (I:=I) hJ (hc.mul_left (f:=fun _=>n))
  let e: ℝ ≃ₜ ℝ:=(Homeomorph.mulLeft₀ n hn).trans (Homeomorph.addRight (-j))
  let e' : ℝ ≃ₜ ℝ:=e.trans (Homeomorph.mulRight₀ (n/j) (div_ne_zero hn hj))
  have he (t: ℝ) : e' t= (n*t-j)/(j/n) :=by
    dsimp [e',e]
    field_simp
    ring
  have hc' :=hh.comp_homeomorph e'
  have heq: nA I J (invFunOn J I) (Qad J) q n j=
      fun t=> |j/n|⁻¹ * lA I J (invFunOn J I) (Qad J) (fun x=>n*q x) (e' t) :=by
    funext t
    rw [he]
    rfl
  rw [heq]
  exact hc'.mul_left
lemma uS {q: ℝ→ ℝ} (hc: Qaj q) :
    vC q= aG q:=by
  funext x
  obtain ⟨R,hR⟩ :=hc.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ :=Qcy (R+|x|+1)
  have hs: support (fun k: ℤ=>q (x+k)) ⊆ (Qci (-(N:ℤ)) N: Set ℤ) :=by
    intro k hk
    have hr:=hR (x+k) (Qaq q hk)
    have hh: |(k:ℝ)| < N:=by
      have ha:=abs_sub_le (x+(k:ℝ)) 0 x
      simp only [QaQ,zero_sub,abs_neg,add_sub_cancel_left,Qav] at hr ha
      linarith
    have hab:=abs_lt.mp hh
    simp only [Finset.mem_coe,Qcz]
    constructor
    · exact_mod_cast (by linarith: -(N:ℝ) ≤ (k:ℝ))
    · exact_mod_cast (by linarith: (k:ℝ) ≤ (N:ℝ))
  exact tsum_eq_finsum ((Finset.finite_toSet _).subset hs)
lemma dE {q: ℝ→ ℝ}
    (hq: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) q) (hc: Qaj q) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>eA q (x:Qaa)) :=by
  have he: (fun x: ℝ=>eA q (x:Qaa)) = aG q:=by
    funext x
    rw [sU]
    exact Qcs (uS hc) x
  rw [he]
  exact wI hq hc
def iE (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) (x: ℝ) : ℝ:=
  ψ₀ x^2*χ ((j:ℝ)/n) x^2*‖iA m (H n) A j x‖^2
lemma aF (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) :
    Qak (iE ψ₀ χ m H A n j) ⊆ Qak ψ₀:=by
  apply closure_mono
  intro x hx hz
  exact hx (by simp [iE,hz])
lemma bF {ψ₀: ℝ→ ℝ} (hc: Qaj ψ₀)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) :
    Qaj (iE ψ₀ χ m H A n j) :=
  hc.of_isClosed_subset QcP (aF ψ₀ χ m H A n j)
lemma oL {ψ₀: ℝ→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ}
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀)
    (hχ: xA χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (n: ℕ) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (iE ψ₀ χ m H A n j) :=by
  have hχ' : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>χ ((j:ℝ)/n) x) :=hχ.comp (contDiff_const.prodMk Qbm)
  exact ((hψ.pow 2).mul (hχ'.pow 2)).mul
    ((yH (hHl n) (hH n) hA j).norm_sq (𝕜:= ℂ))
lemma dO {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qak ψ₀ ⊆ Ioc (0:ℝ) (0+1)) :
    oA 0 (vA ψ χ
      (fun n j=>iA m (H n) A j) n j) =
      iE ψ₀ χ m H A n j:=by
  apply uC
  · intro x hx
    simp only [vA,iE,he x hx]
  · exact (Qaq _).trans ((aF ψ₀ χ m H A n j).trans hs)
theorem gG
    {I: Set ℝ} {J: ℝ→ ℝ} {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ} {S: Finset ℤ} {n: ℕ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hc: Qaj ψ₀)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qak ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχ: xA χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>rA I J ψ χ m H A S n x) :=by
  unfold rA
  simp_rw [dO χ m H A n _ he (hs.trans inter_subset_left)]
  apply dE
  · apply QcA
    intro j hj
    exact qK hJ hIo hinj hd
      (oL hψ hχ hHl hH hA n j)
      (bF hc χ m H A n j)
      ((aF ψ₀ χ m H A n j).trans (hs.trans inter_subset_right)) n j
  · have hh (j: ℤ) (hj: j ∈ S) : Qaj
        (nA I J (invFunOn J I) (Qad J)
          (iE ψ₀ χ m H A n j) n j) :=
      fK hJ.continuous
        (bF hc χ m H A n j)
        (by exact_mod_cast hn.ne') (by exact_mod_cast hS j hj)
    convert HasCompactSupport.finset_sum hh using 1
    all_goals first | rfl | (funext t; exact (Finset.sum_apply _ _ _).symm) | infer_instance
lemma eE {Y: Type*} [Qcx Y]
    {f: Qaa→ Y} (hf: Qac (fun x: ℝ=>f (x:Qaa))) :
    Qac f:=
  isQuotientMap_quotient_mk'.continuous_iff.mpr hf
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
lemma gK
    {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf) (hqm: Qai q₀)
    (hq0: ∀ a,0≤ q a) (hq00: ∀ x,0≤ q₀ x)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x:Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qao I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0) :
    (AddCircle.haarAddCircle.withDensity (fun a=>Qau (q a))).map
        (fun a=>(J a:Qaa)) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qau
        (eA (lA I J₀ (invFunOn J₀ I) (Qad J₀) q₀) z)) :=by
  let w:=lA I J₀ (invFunOn J₀ I) (Qad J₀) q₀
  have hqi: Integrable q₀:=by
    rw [← uC hq₀ hq₀s]
    exact tB hq o
  have hD: ∀ x ∈ I,QbC J₀ (Qad J₀ x) I x:=
    fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hIm:=(mB hJ hIo hd).measurableSet
  have hwi: Integrable w:=gE hIo.measurableSet hIm hD hinj
    (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hqi.integrableOn
  have hwm: Qai w:=nF hJ hIo hinj hd hqm
  have hmap:=mH hq hq₀ hq₀s hqs hj hJ.continuous.measurable hJe
    hIo.measurableSet hIm hD hinj (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd
  apply oG (AddCircle.measurable_mk'.comp hj) hq
    (uA hwm hwi) hq0
    (mD (oH hq00))
  rw [← bC hwm hwi,← hmap]
  exact (aJ _ hj QbD).symm
lemma bE {A: ℝ→ ℂ} {J: ℝ→ ℝ} {C I: Set ℝ}
    (hIC: I ⊆ C) (hi: InjOn J C) (hs: support A ⊆ I) :
    bA C J A= bA I J A:=by
  have h:=yE (Ω:=Unit) hIC hi (fun _=>hs)
  funext s
  have hh:=Qcs h (s,())
  exact hh
theorem gM
    {A: Qaa × Qaa→ ℂ} {A₀: ℝ→ ℂ}
    {v: Qaa→ ℝ} {V: ℝ→ ℝ} {m c: ℤ} {o: ℝ} {C I: Set ℝ}
    (hA: Qac A) (hA₀: Qac A₀)
    (hmod: ∀ u a, ‖A (u,a)‖ = ‖A (u,0)‖)
    (hAe: ∀ x ∈ Ioc o (o+1),A ((x:Qaa),0) = A₀ x)
    (has: support A₀ ⊆ Ioc o (o+1)) (hAs: support A₀ ⊆ I)
    (hv: Qai v) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVe: ∀ x ∈ I,v (x:Qaa) = V x)
    (hIo: Qao I) (hIC: I ⊆ C) (hinj: InjOn (fun x=>(m:ℝ)*V x) C)
    (hd: ∀ x ∈ I,Qad (fun x=>(m:ℝ)*V x) x ≠ 0) :
    qA (fun a=>((v a-c:ℝ):Qaa)) m A=
      AddCircle.haarAddCircle.withDensity (fun z=>Qau
        (eA (bA C (fun x=>(m:ℝ)*V x) A₀) z)) :=by
  have hqc: Qac (fun u: Qaa=> ‖A (u,0)‖^2) :=
    ((hA.comp (continuous_id.prodMk Qbv)).norm.pow 2)
  have hps:=zH
    (φ:=fun a=>(((v a-(c:ℝ)) : ℝ):Qaa)) (j:=m) (B:=A)
    (q:=fun u=> ‖A (u,0)‖^2)
    (AddCircle.measurable_mk'.comp (hv.sub Qdy)) hqc.measurable
    (fun p=>by rw [hmod])
  rw [hps]
  have hmode (a: Qaa) : m • ((v a-c:ℝ):Qaa) = ((m:ℝ)*v a:Qaa) :=by
    rw [← Qdj]
    simp only [QcR]
    rw [QbG]
    have he: ((m:ℝ)*(c:ℝ):Qaa) = 0:=by
      rw [← Int.cast_mul]
      exact (QdU 1).mpr ⟨m*c,by simp⟩
    rw [Qce,he,QaQ]
  simp_rw [hmode]
  rw [bE hIC hinj hAs]
  apply gK (q₀:=fun x=> ‖A₀ x‖^2)
    (hqc.integrable_of_hasCompactSupport (Qap _))
    ((hA₀.norm.pow 2).measurable) (fun _=>Qaw _) (fun _=>Qaw _)
    (fun x hx=>by rw [hAe x hx])
    (by intro x hx; apply has; intro hz; apply hx; simp [hz])
    (by intro x hx; apply hAs; intro hz; apply hx; simp [hz])
    (hv.const_mul (m:ℝ)) (contDiff_const.mul hV) (fun x hx=>by rw [hVe x hx])
    hIo (hinj.mono hIC) hd
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ENNReal
namespace PkT
lemma gS
    {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} [SFinite μ] [SFinite ν]
    {q: X × Y→ ℝ≥0∞} (hq: Qai q) :
    ((μ.prod ν).withDensity q).map Qby=
      μ.withDensity (fun x=> ∫⁻ y,q (x,y) ∂ν) :=by
  ext s hs
  rw [Measure.map_apply QaV hs,withDensity_apply _ (QaV hs),
    withDensity_apply _ hs,← lintegral_indicator (QaV hs),
    ← lintegral_indicator hs,lintegral_prod _ (hq.indicator (QaV hs)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx: x ∈ s
  · simp only [Qep hx]
    apply lintegral_congr
    intro y
    exact Qep (show (x,y) ∈ Qby ⁻¹' s from hx) q
  · simp only [Qeq hx]
    have hz (y: Y) : ((Qby ⁻¹' s).indicator q) (x,y) = 0:=
      Qeq (show (x,y) ∉ Qby ⁻¹' s from hx) q
    simp only [hz,lintegral_zero]
lemma eG {A: Qaa × Qaa→ ℂ}
    (hA: Qac A) :
    Qac (fun u=> ∫ a, ‖A (u,a)‖^2 ∂Qaf) :=by
  have hc: Qac (uncurry (fun (u a: Qaa) => ‖A (u,a)‖^2)) :=hA.norm.pow 2
  simpa only [setIntegral_univ] using
    QcV (X:=Qaa) (Y:=Qaa)
      (μ:=Qaf) hc QbB
lemma lQ {φ: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} {m: ℤ}
    (hφ: Qai φ) (hA: Qac A) :
    qA φ m A=
      (AddCircle.haarAddCircle.withDensity (fun u=>Qau
        (∫ a, ‖A (u,a)‖^2 ∂Qaf))).map (fun u=>m • φ u) :=by
  unfold qA pA
  change Measure.map ((fun u=>m • φ u) ∘ Qby) _= _
  rw [← Measure.map_map (show Qai (fun u=>m • φ u) from hφ.const_smul m) QaV,
    gS (q:=fun p=>Qau (‖A p‖^2))
      (by simpa only [Pi.pow_apply] using (hA.norm.pow 2).measurable.ennreal_ofReal)]
  congr 2
  funext u
  exact (ofReal_integral_eq_lintegral_ofReal
    (((hA.comp (continuous_const.prodMk QaR)).norm.pow 2).integrable_of_hasCompactSupport
      (Qap _)) (ae_of_all _ (fun a=>Qaw _))).symm
lemma eO {Ω: Type*} [Qas Ω] {ν: Measure Ω}
    (I: Set ℝ) (J g D: ℝ→ ℝ) (q: ℝ × Ω→ ℝ) (s: ℝ) :
    lA I J g D (fun u=> ∫ a,q (u,a) ∂ν) s=
      ∫ a,lA I J g D (fun u=>q (u,a)) s ∂ν:=by
  classical
  unfold lA
  by_cases hs: s ∈ J '' I
  · simp only [Qep hs,integral_div]
  · simp only [Qeq hs,integral_zero]
theorem zU
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {v: Qaa→ ℝ} {V: ℝ→ ℝ} {m c: ℤ} {o: ℝ} {C I: Set ℝ}
    (hA: Qac A) (hA₀: Qac A₀.uncurry)
    (hAe: ∀ a x,x ∈ Ioc o (o+1) → A ((x:Qaa),a) = A₀ a x)
    (has: ∀ a,support (A₀ a) ⊆ Ioc o (o+1)) (hAs: ∀ a,support (A₀ a) ⊆ I)
    (hv: Qai v) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVe: ∀ x ∈ I,v (x:Qaa) = V x)
    (hIo: Qao I) (hIC: I ⊆ C) (hinj: InjOn (fun x=>(m:ℝ)*V x) C)
    (hd: ∀ x ∈ I,Qad (fun x=>(m:ℝ)*V x) x ≠ 0) :
    qA (fun a=>((v a-c:ℝ):Qaa)) m A=
      AddCircle.haarAddCircle.withDensity (fun z=>Qau
        (eA (fun s=> ∫ a,bA C (fun x=>(m:ℝ)*V x)
          (A₀ a) s ∂Qaf) z)) :=by
  let q: Qaa→ ℝ:=fun u=> ∫ a, ‖A (u,a)‖^2 ∂Qaf
  let q₀: ℝ→ ℝ:=fun x=> ∫ a, ‖A₀ a x‖^2 ∂Qaf
  have hqc: Qac q:=eG hA
  have hq₀c: Qac q₀:=by
    have hc: Qac (uncurry (fun (x: ℝ) (a: Qaa) => ‖A₀ a x‖^2)) :=
      (hA₀.comp QcW).norm.pow 2
    simpa only [q₀,setIntegral_univ] using
      QcV (X:= ℝ) (Y:=Qaa)
        (μ:=Qaf) hc QbB
  have hs (K: Set ℝ) (hK: ∀ a,support (A₀ a) ⊆ K) : support q₀ ⊆ K:=by
    intro x hx
    by_contra hnot
    apply hx
    have hz (a: Qaa) : A₀ a x= 0:=by
      by_contra hn
      exact hnot (hK a hn)
    simp only [q₀,hz,norm_zero,zero_pow (by decide: 2 ≠ 0),integral_zero]
  have hmap:=lQ (m:=m) (A:=A)
    (φ:=fun a=>(((v a-(c:ℝ)) : ℝ):Qaa))
    (AddCircle.measurable_mk'.comp (hv.sub Qdy)) hA
  rw [hmap]
  have hmode (a: Qaa) : m • ((v a-c:ℝ):Qaa) =
      (((m:ℝ)*v a:ℝ):Qaa) :=by
    rw [← Qdj]
    simp only [QcR]
    rw [QbG]
    have he: ((m:ℝ)*(c:ℝ):Qaa) = 0:=by
      rw [← Int.cast_mul]
      exact (QdU 1).mpr ⟨m*c,by simp⟩
    rw [Qce,he,QaQ]
  simp_rw [hmode]
  have hb: lA I (fun x=>(m:ℝ)*V x)
      (invFunOn (fun x=>(m:ℝ)*V x) I) (Qad (fun x=>(m:ℝ)*V x)) q₀=
      fun s=> ∫ a,bA C (fun x=>(m:ℝ)*V x) (A₀ a) s
        ∂Qaf:=by
    funext s
    rw [show q₀= fun x=> ∫ a, ‖A₀ a x‖^2 ∂Qaf from rfl,
      eO (q:=fun p: ℝ × Qaa=> ‖A₀ p.2 p.1‖^2)]
    apply integral_congr_ae
    filter_upwards [] with a
    exact Qcs (bE hIC hinj (hAs a)).symm s
  rw [← hb]
  exact gK
    (hqc.integrable_of_hasCompactSupport (Qap _))
    hq₀c.measurable (fun _=>integral_nonneg (fun _=>Qaw _))
    (fun _=>integral_nonneg (fun _=>Qaw _))
    (fun x hx=>integral_congr_ae (ae_of_all _ (fun a=>by dsimp only; rw [hAe a x hx])))
    (hs _ has) (hs _ hAs) (hv.const_mul (m:ℝ)) (contDiff_const.mul hV)
    (fun x hx=>by rw [hVe x hx]) hIo (hinj.mono hIC) hd
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ENNReal
namespace PkT
lemma aV
    {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf) (hqm: Qai q₀)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x:Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qao I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0) :
    Integrable (eA (lA I J₀ (invFunOn J₀ I) (Qad J₀) q₀))
      Qaf∧
    (AddCircle.haarAddCircle.withDensityᵥ q).map (fun a=>(J a:Qaa)) =
      AddCircle.haarAddCircle.withDensityᵥ
        (eA (lA I J₀ (invFunOn J₀ I) (Qad J₀) q₀)) :=by
  let w:=lA I J₀ (invFunOn J₀ I) (Qad J₀) q₀
  have hqi: Integrable q₀:=by
    rw [← uC hq₀ hq₀s]
    exact tB hq o
  have hD: ∀ x ∈ I,QbC J₀ (Qad J₀ x) I x:=
    fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hIm:=(mB hJ hIo hd).measurableSet
  have hwi: Integrable w:=gE hIo.measurableSet hIm hD hinj
    (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hqi.integrableOn
  have hwm: Qai w:=nF hJ hIo hinj hd hqm
  have hmap:=mH hq hq₀ hq₀s hqs hj hJ.continuous.measurable hJe
    hIo.measurableSet hIm hD hinj (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd
  refine ⟨uA hwm hwi,?_⟩
  rw [← bC hwm hwi,← hmap]
  exact (aJ _ hj QbD).symm
theorem pH
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {v: Qaa→ ℝ} {V: ℝ→ ℝ} {m: ℤ} {o: ℝ} {C I: Set ℝ}
    (hA: Qac A) (hA₀: Qac A₀.uncurry)
    (hAe: ∀ a x,x ∈ Ioc o (o+1) → A ((x:Qaa),a) = A₀ a x)
    (has: ∀ a,support (A₀ a) ⊆ Ioc o (o+1)) (hAs: ∀ a,support (A₀ a) ⊆ I)
    (hv: Qai v) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVe: ∀ x ∈ I,v (x:Qaa) = V x)
    (hIo: Qao I) (hIC: I ⊆ C) (hinj: InjOn (fun x=>(m:ℝ)*V x) C)
    (hd: ∀ x ∈ I,Qad (fun x=>(m:ℝ)*V x) x ≠ 0) :
    let p:=eA (fun s=> ∫ a,bA C (fun x=>(m:ℝ)*V x)
      (A₀ a) s ∂Qaf)
    Integrable p Qaf∧
      (AddCircle.haarAddCircle.withDensityᵥ (fun u=> ∫ a, ‖A (u,a)‖^2
        ∂Qaf)).map (fun u=>(((m:ℝ)*v u: ℝ):Qaa)) =
          AddCircle.haarAddCircle.withDensityᵥ p:=by
  dsimp only
  let q: Qaa→ ℝ:=fun u=> ∫ a, ‖A (u,a)‖^2 ∂Qaf
  let q₀: ℝ→ ℝ:=fun x=> ∫ a, ‖A₀ a x‖^2 ∂Qaf
  have hqc: Qac q:=eG hA
  have hq₀c: Qac q₀:=by
    have hc: Qac (uncurry (fun (x: ℝ) (a: Qaa) => ‖A₀ a x‖^2)) :=
      (hA₀.comp QcW).norm.pow 2
    simpa only [q₀,setIntegral_univ] using
      QcV (X:= ℝ) (Y:=Qaa)
        (μ:=Qaf) hc QbB
  have hs (K: Set ℝ) (hK: ∀ a,support (A₀ a) ⊆ K) : support q₀ ⊆ K:=by
    intro x hx
    by_contra hnot
    apply hx
    have hz (a: Qaa) : A₀ a x= 0:=by
      by_contra hn
      exact hnot (hK a hn)
    simp only [q₀,hz,norm_zero,zero_pow (by decide: 2 ≠ 0),integral_zero]
  have hb: lA I (fun x=>(m:ℝ)*V x)
      (invFunOn (fun x=>(m:ℝ)*V x) I) (Qad (fun x=>(m:ℝ)*V x)) q₀=
      fun s=> ∫ a,bA C (fun x=>(m:ℝ)*V x) (A₀ a) s
        ∂Qaf:=by
    funext s
    rw [show q₀= fun x=> ∫ a, ‖A₀ a x‖^2 ∂Qaf from rfl,
      eO (q:=fun p: ℝ × Qaa=> ‖A₀ p.2 p.1‖^2)]
    apply integral_congr_ae
    filter_upwards [] with a
    exact Qcs (bE hIC hinj (hAs a)).symm s
  rw [← hb]
  exact aV
    (hqc.integrable_of_hasCompactSupport (Qap _))
    hq₀c.measurable
    (fun x hx=>integral_congr_ae (ae_of_all _ (fun a=>by dsimp only; rw [hAe a x hx])))
    (hs _ has) (hs _ hAs) (hv.const_mul (m:ℝ)) (contDiff_const.mul hV)
    (fun x hx=>by rw [hVe x hx]) hIo (hinj.mono hIC) hd
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
lemma rX
    {A: Qaa × Qaa→ ℂ} {ψ: Qaa→ ℝ}
    (hA: Qac A) (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    {B: ℝ} (_hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B) :
    (∫ u, |(∫ a, ‖A (u,a)‖^2 ∂Qaf)-
      (∫ a, ‖(ψ a:ℂ)*A (u,a)‖^2 ∂Qaf)| ∂Qaf) ≤
      B*(∫ a, (1-ψ a^2) ∂Qaf) :=by
  let D:=B*(∫ a, (1-ψ a^2) ∂Qaf)
  have hd: ∀ u, |(∫ a, ‖A (u,a)‖^2 ∂Qaf)-
      (∫ a, ‖(ψ a:ℂ)*A (u,a)‖^2 ∂Qaf)| ≤ D:=by
    intro u
    have ha: Qac (fun a=> ‖A (u,a)‖^2) :=
      (hA.comp (continuous_const.prodMk QaR)).norm.pow 2
    have hap: Qac (fun a=> ‖(ψ a:ℂ)*A (u,a)‖^2) :=
      ((Complex.continuous_ofReal.comp hψc).mul
        (hA.comp (continuous_const.prodMk QaR))).norm.pow 2
    have hc: Qac (fun a=> ‖A (u,a)‖^2-‖(ψ a:ℂ)*A (u,a)‖^2) :=ha.sub hap
    have he (a: Qaa) : ‖A (u,a)‖^2-‖(ψ a:ℂ)*A (u,a)‖^2=
        (1-ψ a^2)*‖A (u,a)‖^2:=by
      simp only [QaC,QbH,QbQ,Qav,sq_abs]
      ring
    have hz (a: Qaa) : 0≤ ‖A (u,a)‖^2-‖(ψ a:ℂ)*A (u,a)‖^2:=by
      rw [he]
      exact Qbq (by nlinarith [(hψ a).1,(hψ a).2]) (Qaw _)
    rw [← integral_sub (ha.integrable_of_hasCompactSupport (Qap _))
      (hap.integrable_of_hasCompactSupport (Qap _)),
      QaB (integral_nonneg hz)]
    have hbound: Qac (fun a=>B*(1-ψ a^2)) :=
      continuous_const.mul (continuous_const.sub (hψc.pow 2))
    calc
      _≤ ∫ a,B*(1-ψ a^2) ∂Qaf:=by
        apply integral_mono (hc.integrable_of_hasCompactSupport (Qap _))
          (hbound.integrable_of_hasCompactSupport (Qap _))
        intro a
        dsimp only
        rw [he,QaT B]
        exact QaF (hAb _) (by nlinarith [(hψ a).1,(hψ a).2])
      _= D:=by rw [integral_const_mul]
  calc
    _≤ ∫ _: Qaa,D ∂Qaf:=by
      exact integral_mono_of_nonneg (ae_of_all _ (fun _=>QaJ _)) (integrable_const D)
        (ae_of_all _ hd)
    _= _:=by simp [D]
theorem nP
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {v: Qaa→ ℝ} {V: ℝ→ ℝ} {m: ℤ} {o: ℝ} {C I: Set ℝ}
    (hA: Qac A) (hA₀: Qac A₀.uncurry)
    (hAe: ∀ a x,x ∈ Ioc o (o+1) → A ((x:Qaa),a) = A₀ a x)
    (has: ∀ a,support (A₀ a) ⊆ Ioc o (o+1)) (hAs: ∀ a,support (A₀ a) ⊆ I)
    (hv: Qai v) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVe: ∀ x ∈ I,v (x:Qaa) = V x)
    (hIo: Qao I) (hIC: I ⊆ C) (hinj: InjOn (fun x=>(m:ℝ)*V x) C)
    (hd: ∀ x ∈ I,Qad (fun x=>(m:ℝ)*V x) x ≠ 0)
    {ψ: Qaa→ ℝ} (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    {B: ℝ} (hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B) :
    let p:=eA (fun s=> ∫ a,bA C (fun x=>(m:ℝ)*V x)
      (A₀ a) s ∂Qaf)
    let pψ:=eA (fun s=> ∫ a,bA C (fun x=>(m:ℝ)*V x)
      (fun x=>(ψ a:ℂ)*A₀ a x) s ∂Qaf)
    (∫ z, |pψ z-p z| ∂Qaf) ≤
      B*(∫ a, (1-ψ a^2) ∂Qaf) :=by
  dsimp only
  let Aψ: Qaa × Qaa→ ℂ:=fun p=>(ψ p.2:ℂ)*A p
  let A₀ψ: Qaa→ ℝ→ ℂ:=fun a x=>(ψ a:ℂ)*A₀ a x
  have hAψ: Qac Aψ:=((Complex.continuous_ofReal.comp hψc).comp Qbi).mul hA
  have hA₀ψ: Qac A₀ψ.uncurry:=
    ((Complex.continuous_ofReal.comp hψc).comp QaA).mul hA₀
  have hs (K: Set ℝ) (hK: ∀ a,support (A₀ a) ⊆ K) : ∀ a,support (A₀ψ a) ⊆ K:=by
    intro a x hx
    exact hK a (right_ne_zero_of_mul hx)
  have he: ∀ a x,x ∈ Ioc o (o+1) → Aψ ((x:Qaa),a) = A₀ψ a x:=by
    intro a x hx
    dsimp only [Aψ,A₀ψ]
    rw [hAe a x hx]
  obtain ⟨hpi,hmap⟩ :=pH hA hA₀ hAe has hAs hv hV hVe hIo hIC hinj hd
  obtain ⟨hψi,hψmap⟩ :=pH hAψ hA₀ψ he (hs _ has) (hs _ hAs)
    hv hV hVe hIo hIC hinj hd
  have hq:=eG hA
  have hqψ:=eG hAψ
  have hb:=kL
    (hqψ.integrable_of_hasCompactSupport (Qap _))
    (hq.integrable_of_hasCompactSupport (Qap _)) hψi hpi
    (AddCircle.measurable_mk'.comp (hv.const_mul (m:ℝ))) hψmap hmap
  refine hb.trans ?_
  simp only [Aψ,abs_sub_comm]
  exact rX hA hψc hψ hB hAb
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators FourierTransform
namespace PkT
lemma ya (x y z: ℂ) :
    ‖x-z‖^2≤ 2*‖x-y‖^2+2*‖y-z‖^2:=by
  have hh: ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ :=by
    convert Qdp (x-y) (y-z) using 1
    congr 1
    ring
  have h0:=QaL (x-z)
  have h1:=QaL (x-y)
  have h2:=QaL (y-z)
  nlinarith [Qaw (‖x-y‖-‖y-z‖)]
lemma bD {H: Qaa→ Qaa} (hH: Qac H) :
    Qac (aB H) :=by
  change Qac (fun x: dA=>(x.2.1,x.2.2,x.1+(-H x.2.1)))
  exact continuous_snd.fst.prodMk (continuous_snd.snd.prodMk
    (continuous_fst.add (hH.comp continuous_snd.fst).neg))
lemma dU {ψ: Qaa→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {A: Qaa × Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A) (n: ℕ) (S: Finset ℤ) :
    Qac (sB m (H n) A S (fun j=>χ ((j:ℝ)/n)) ψ) :=by
  change Qac (fun x=> ∑ j ∈ S,kA j (tA ψ χ m H A n j) x)
  exact QaE _ (fun j _=>eC
    (vJ hψ hχ hH hA n j))
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
lemma fR {A: Qaa→ ℝ→ ℂ}
    {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ} {o: ℝ}
    (heψ: ∀ x ∈ Ioc o (o+1),ψ₀ x= ψ (x:Qaa))
    (hsψ: support ψ₀ ⊆ Ioc o (o+1)) (C: Set ℝ) (J: ℝ→ ℝ) (s: ℝ) :
    (∫ a: ℝ,bB C J
      (fun p: ℝ × ℝ=>A (p.2:Qaa) p.1) ψ₀ (a,s)) =
      ∫ a,bA C J (fun x=>(ψ a:ℂ)*A a x) s ∂Qaf:=by
  let q: Qaa→ ℝ:=fun a=>ψ a^2*bA C J (A a) s
  have he: oA o q= fun a=>bB C J
      (fun p: ℝ × ℝ=>A (p.2:Qaa) p.1) ψ₀ (a,s) :=by
    apply uC
    · intro x hx
      simp only [q,bB,heψ x hx]
    · intro x hx
      apply hsψ
      intro hz
      exact hx (by simp [bB,hz])
  rw [← he,jK]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [eQ]
  simp [q,QbQ,Qav,sq_abs]
lemma vS {A: Qaa × Qaa→ ℂ}
    {ψ: Qaa→ ℝ} (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    {B: ℝ} (hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B) (m: ℤ) :
    (∫ x: dA, ‖kA m A x-(ψ x.2.2:ℂ)*kA m A x‖^2 ∂fA) ≤
      B*(∫ a, (1-ψ a^2) ∂Qaf) :=by
  have hc: Qac (fun x: dA=>B*(1-ψ x.2.2^2)) :=
    continuous_const.mul (continuous_const.sub ((hψc.comp continuous_snd.snd).pow 2))
  have hi:=hc.integrable_of_hasCompactSupport (μ:=fA)
    (Qap _)
  calc
    _≤ ∫ x: dA,B*(1-ψ x.2.2^2) ∂fA:=by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _=>Qaw _)) hi
      filter_upwards [] with x
      have he: ‖kA m A x-(ψ x.2.2:ℂ)*kA m A x‖^2=
          ‖A (x.2.1,x.2.2)‖^2*(1-ψ x.2.2)^2:=by
        rw [show kA m A x-(ψ x.2.2:ℂ)*kA m A x=
          (1-(ψ x.2.2:ℂ))*kA m A x by ring]
        simp only [kA,QaC,QdE,QbY,QaN]
        rw [← QcK,← Complex.ofReal_sub,QbQ,Qav,
          QbH,sq_abs]
        ring
      rw [he]
      have h:=hψ x.2.2
      calc
        _≤ B*(1-ψ x.2.2)^2:=QbV (hAb _) (Qaw _)
        _≤ _:=QaF (by nlinarith) hB
    _= _:=by
      change (∫ x: Qaa × (Qaa × Qaa),
        B*(1-ψ x.2.2^2) ∂AddCircle.haarAddCircle.prod pA) = _
      rw [integral_fun_snd (μ:=Qaf (T:=(1:ℝ))) (ν:=pA)
        (fun p: Qaa × Qaa=>B*(1-ψ p.2^2))]
      simp only [probReal_univ,one_smul]
      change (∫ x: Qaa × Qaa,B*(1-ψ x.2^2)
        ∂AddCircle.haarAddCircle.prod Qaf) = _
      rw [integral_fun_snd (μ:=Qaf (T:=(1:ℝ)))
        (ν:=Qaf) (fun a: Qaa=>B*(1-ψ a^2))]
      simp only [probReal_univ,one_smul,integral_const_mul]
lemma wS {A: Qaa × Qaa→ ℂ}
    {B: ℝ} (hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B) {δ: ℝ}
    (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) (m: ℤ) :
    (∫ x: dA, ‖kA m A x-(wA c x.2.2:ℂ)*kA m A x‖^2
      ∂fA) ≤ B*(4*δ) :=
  (vS (nC c)
    (zE c hδ) hB hAb m).trans
      (QaF (gL c hδ hδ') hB)
lemma xM
    {A: Qaa × Qaa→ ℂ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {χ: ℝ→ Qaa→ ℝ}
    (hA: Qac A) (hH: ∀ n,Qac (H n)) (hχ: Qac χ.uncurry)
    {B: ℝ} (hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B) {δ: ℝ}
    (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) (n: ℕ) (S: Finset ℤ) :
    (∫ x: dA,
      ‖kA m A x-sB m (H n) A S (fun j=>χ ((j:ℝ)/n))
        (wA c) (aB (H n) x)‖^2 ∂fA) ≤
      8*δ*B+2*(∫ x: dA,
      ‖(wA c x.2.2:ℂ)*kA m A x-
        sB m (H n) A S (fun j=>χ ((j:ℝ)/n))
          (wA c) (aB (H n) x)‖^2 ∂fA) :=by
  let f:=kA m A
  let g:=fun x: dA=>(wA c x.2.2:ℂ)*f x
  let h:=fun x: dA=>sB m (H n) A S (fun j=>χ ((j:ℝ)/n))
    (wA c) (aB (H n) x)
  have hf: Qac f:=eC hA
  have hg: Qac g:=(Complex.continuous_ofReal.comp
    ((nC c).comp continuous_snd.snd)).mul hf
  have hh: Qac h:=
    (dU (nC c) hχ hH hA n S).comp
      (bD (hH n))
  have hi (v w: dA→ ℂ) (hv: Qac v) (hw: Qac w) :
      Integrable (fun x=> ‖v x-w x‖^2) fA:=
    ((hv.sub hw).norm.pow 2).integrable_of_hasCompactSupport (Qap _)
  have hfg:=hi f g hf hg
  have hgh:=hi g h hg hh
  calc
    _≤ ∫ x, (2*‖f x-g x‖^2+2*‖g x-h x‖^2) ∂fA:=by
      apply integral_mono (hi f h hf hh) ((hfg.const_mul 2).add (hgh.const_mul 2))
      intro x
      exact ya (f x) (g x) (h x)
    _= 2*(∫ x, ‖f x-g x‖^2 ∂fA)+2*(∫ x, ‖g x-h x‖^2 ∂fA) :=by
      rw [integral_add (hfg.const_mul 2) (hgh.const_mul 2),integral_const_mul,integral_const_mul]
    _≤ _:=by
      have hh:=wS hB hAb c hδ hδ' m
      change (∫ x, ‖f x-g x‖^2 ∂fA) ≤ _ at hh
      dsimp only [g,h]
      nlinarith
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
theorem pY
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {Pr V: ℝ→ ℝ} {m: ℤ} {Δ: ℕ→ ℝ} {H: ℕ→ Qaa→ Qaa}
    {o l u R: ℝ}
    (hm: m ≠ 0)
    (hH: ∀ n (x: ℝ),H n (x: Qaa) = ((n:ℝ)*(Pr x+Δ n*x) : Qaa))
    (hA: ∀ a x,x ∈ Ioc o (o+1) → A ((x: Qaa),a) = A₀ a x)
    (hA₀: ∀ a,Qab ℝ 2 (A₀ a)) (hAc: Qac A₀.uncurry)
    (hAd: Qac (fun p: Qaa × ℝ=>Qad (A₀ p.1) p.2))
    (hAr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1))
    (hsupp: ∀ a,support (A₀ a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hPr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Pr)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (hPV: Qad Pr= V)
    (hdV: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (h0: 0 ∉ (fun x=>(m:ℝ)*V x) '' Icc l u)
    (hHc: ∀ n,Qac (H n)) (hAcont: Qac A) (hΔt: Tendsto Δ atTop (𝓝 0))
    (hAs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    {v: Qaa→ ℝ} (hv: Qai v) (hVe: ∀ x: ℝ,v (x:Qaa) = V x)
    {B: ℝ} (hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B)
    {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8)
    {χ: ℝ→ Qaa→ ℝ}
    (hχs: xA χ.uncurry)
    (hχc: Qac χ.uncurry) (hcχ: Qaj χ.uncurry) (hzχ: ∀ a,χ 0 a= 0)
    (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (hχW: ∀ s a,bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s ≠ 0→ χ s a= 1) :
    let pold:=eA (fun s=> ∫ a,bA (Icc (l-R) (u+R))
      (fun x=>(m:ℝ)*V x) (A₀ a) s ∂Qaf)
    ∃ C: ℝ,0≤ C∧ ∀ L: ℝ,0 < L→ ∀ β: ℝ,
      ∃ S: ℕ→ Finset ℤ,
        (∀ n,0 < n→ ∀ j ∈ S n,j ≠ 0) ∧
        (∀ n,0 < n→ ∀ j ∉ S n, ∀ a,χ ((j:ℝ)/n) a= 0) ∧
        ∀ η: ℝ,0 < η→ ∀ᶠ n: ℕ in atTop,
          let ψ:=wA c
          let J:=fH c L β
          let φ:=fun a=>(((1+J a/n)/n:ℝ):Qaa)
          let f:=sB m (H n) A (S n) (fun j=>χ ((j:ℝ)/n)) ψ
          let p:=rA (Ioo δ (1-δ)) (cB c L β)
            ψ χ m H A (S n) n
          (∫ x: dA, ‖kA m A x-f (aB (H n) x)‖^2 ∂fA) <
            8*δ*B+η∧
          (∫ z, |p z-pold z| ∂Qaf) < C/L+4*δ*B+η∧
          Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>p x) ∧
          (∀ k: ℤ, (∫ x: dA,Qay ℂ (f x)*f (jD φ k x) ∂fA) =
            ∫ z, (p z:ℂ)*Qal k z ∂Qaf) ∧
          (∀ j u a, ‖tA ψ χ m H A n j (u,a)‖ =
            ‖tA ψ χ m H A n j (u,0)‖) :=by
  dsimp only
  let ψ:=wA c
  let W:=fun s a=>bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s
  let pold:=eA (fun s=> ∫ a,W s a ∂Qaf)
  let pcut:=eA (fun s=> ∫ a,bA (Icc (l-R) (u+R))
    (fun x=>(m:ℝ)*V x) (fun x=>(ψ a:ℂ)*A₀ a x) s ∂Qaf)
  let F:=bB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
    (fun p: ℝ × ℝ=>A₀ (p.2:Qaa) p.1) c.ψ
  have hψc:=nC c
  have hψs: Qak c.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) :=by
    intro x hx
    have hh:=c.cK hx
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  have heψ: ∀ x ∈ Ioc (0:ℝ) (0+1),c.ψ x= ψ (x:Qaa) :=by
    intro x hx
    exact (uc c hδ ⟨hx.1.le,by simpa using hx.2⟩).symm
  have hψsupport: ∀ x ∈ Ioc (0:ℝ) 1,ψ (x:Qaa) ≠ 0→ x ∈ Ioo δ (1-δ) :=by
    intro x hx hn
    rw [← heψ x (by simpa using hx)] at hn
    exact (hψs (Qaq c.ψ hn)).2
  have hcut: (∫ z, |pcut z-pold z| ∂Qaf) ≤ B*(4*δ) :=by
    have hs₁: ∀ a,support (A₀ a) ⊆ Ioc o (o+1) :=by
      intro a x hx
      have hh:=hsupp a hx
      exact ⟨Qbd hlo hh.1,hh.2.trans huo⟩
    have hs₂: ∀ a,support (A₀ a) ⊆ Ioo (l-R) (u+R) :=by
      intro a x hx
      have hh:=hsupp a hx
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    have hb:=nP hAcont hAc hA hs₁ hs₂ hv hV
      (fun x _=>hVe x) Qbr Ioo_subset_Icc_self
      (xB hm hR hV hdV).1 (xB hm hR hV hdV).2
      hψc (zE c hδ) hB hAb
    exact hb.trans (QaF (gL c hδ hδ') hB)
  have hmarg: (fun s=> ∫ a,F (a,s)) = fun s=> ∫ a,
      bA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
        (fun x=>(ψ a:ℂ)*A₀ a x) s ∂Qaf:=by
    funext s
    exact fR heψ
      (fun x hx=>(hψs (Qaq c.ψ hx)).1) _ _ s
  obtain ⟨C,hC,hsp⟩ :=yK hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hΔt Qbr
    c.zI c.tG hψs heψ hψc hχc hcχ hzχ
    (zE c hδ) hχ hχW (Q:=1) (by decide) 0
  refine ⟨C,hC,?_⟩
  intro L hL β
  have hJs:=fE c L β
  have hJc:=wH c L β
  have heJ: ∀ a ∈ Ioo δ (1-δ),cB c L β a= L*a+β:=
    fun a ha=>tF c hδ L β ⟨ha.1.le,ha.2.le⟩
  have hJinj: InjOn (cB c L β) (Ioo δ (1-δ)) :=by
    intro a ha b hb hab
    rw [heJ a ha,heJ b hb] at hab
    nlinarith
  have hJd: ∀ a ∈ Ioo δ (1-δ),Qad (cB c L β) a ≠ 0:=by
    intro a ha
    rw [fN c hδ L β ha]
    exact hL.ne'
  obtain ⟨S,hSN,hST,ht⟩ :=hsp L hL β (cB c L β) (fH c L β)
    heJ hJs hJc.measurable (fun x _=>jU c L β x)
  simp only [Nat.cast_one,QaN,Qba,inv_one,QaZ] at hSN hST ht
  refine ⟨S,hSN,hST,?_⟩
  intro η hη
  have hph:=zK hm hH hA hA₀ hAc hAd hsupp
    hlo huo hlu hR hPr hV hPV hdV hHc hAcont hΔt hχc hχ
    ψ hψc (zE c hδ) hχW S hST
  have hpi (n: ℕ) (hn: 0 < n) :=uL (m:=m) hJs Qbr hJinj hJd
    hψc hχc hHc hAcont hn (hSN n hn)
  have hpcuti: Integrable pcut Qaf:=by
    have hreg:=xG hm hR hV hdV hAr
      (fun a=>(hsupp a).trans Ioc_subset_Icc_self) c.zI c.tG h0
    have hi:=wF
      ((hreg.1.comp (contDiff_snd.prodMk QbE)).continuous)
      (hreg.2.1.comp_homeomorph (Qel ℝ ℝ))
    dsimp only [pcut]
    rw [← hmarg]
    exact uA hi.1.measurable hi.2
  have hpoldi: Integrable pold Qaf:=by
    have hs₁: ∀ a,support (A₀ a) ⊆ Ioc o (o+1) :=fun a x hx=>
      ⟨Qbd hlo (hsupp a hx).1,(hsupp a hx).2.trans huo⟩
    have hs₂: ∀ a,support (A₀ a) ⊆ Ioo (l-R) (u+R) :=by
      intro a x hx
      have hh:=hsupp a hx
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    exact (pH hAcont hAc hA hs₁ hs₂ hv hV
      (fun x _=>hVe x) Qbr Ioo_subset_Icc_self
      (xB hm hR hV hdV).1 (xB hm hR hV hdV).2).1
  have hspec:=ht (η/2) (half_pos hη)
  change ∀ᶠ n: ℕ in atTop, (∫ z, |rA (Ioo δ (1-δ))
    (cB c L β) ψ χ m H A (S n) n z-eA (fun s=> ∫ a,F (a,s)) z|
      ∂Qaf) < C/L+η/2 at hspec
  rw [hmarg] at hspec
  have hHl: ∀ n: ℕ,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x=>(n:ℝ)*(Pr x+Δ n*x)) :=
    fun _=>contDiff_const.mul (hPr.add (contDiff_const.mul Qbm))
  filter_upwards [hspec,hph.eventually (eventually_lt_nhds (half_pos hη)),
    eventually_gt_atTop (0:ℕ)] with n hnsp hnph hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh:=xM (m:=m) hAcont hHc hχc hB hAb c hδ hδ' n (S n)
    exact hh.trans_lt (by linarith)
  · exact (nH (hpi n hn) hpcuti hpoldi).trans_lt (by linarith)
  · exact gG hJs Qbr hJinj hJd
      c.zI c.tG (fun x hx=>(heψ x hx).symm) hψs hχs hHl hH hAs hn (hSN n hn)
  · intro k
    exact mP hψc hχc hHc hAcont hψsupport hJc hJs
      (fun x _=>jU c L β x) Qbr hJinj hJd hn (hSN n hn) k
  · exact fun _ _ _=>nL _ _ _ _ _ _ _ _ _
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology
namespace PkT
lemma mZ {V: ℝ→ ℝ} (hV: Qac V) :
    Qad (fun x=> ∫ t in 0..x,V t) = V:=by
  funext x
  exact (QeS (hV.intervalIntegrable 0 x)
    hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).deriv
theorem oP {V: ℝ→ ℝ}
    (hp: Periodic V 1) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) :
    ∃ Δ: ℕ→ ℝ, ∃ H: ℕ→ Qaa→ Qaa,
      (∀ n,0 < n→ |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n,Qac (H n)) ∧
      (∀ n (x: ℝ),H n (x:Qaa) =
        ((n:ℝ)*((∫ t in 0..x,V t)+Δ n*x):Qaa)) ∧
      ∀ J: ℝ→ ℝ, ∀ hJp: Periodic J 1,
        Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J →
        let σ:=fun (n: ℕ) (a: Qaa) =>(((1+hJp.lift a/(n:ℝ))/(n:ℝ):ℝ):Qaa)
        (∀ n,Smooth (kB (H n) (σ n)) ∧
          Smooth (kB (H n) (σ n)).symm∧
          MeasurePreserving (kB (H n) (σ n)) μ μ) ∧
        (∀ n,0 < n→ ∀ x: Cover,
          kB (H n) (σ n) (project x) =
            project (oB V J 1 ((n:ℝ)⁻¹,Δ n) x) ∧
          (kB (H n) (σ n)).symm (project x) =
            project (oB V J (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
        ∀ r: ℝ, ∀ K: Set Cover,Qaz K→ ∀ d: ℕ,
          QcO
            (fun (n: ℕ) x=>QaG ℝ d (oB V J r ((n:ℝ)⁻¹,Δ n)) x)
            (fun x=>QaG ℝ d (fun y: Cover=> ![y 0+r*V (y 1),y 1,y 2]) x)
            atTop K:=by
  classical
  have hr: ∀ n: ℕ, ∃ d: ℝ, ∃ k: ℤ,
      (0 < n→ |d| ≤ (n:ℝ)⁻¹) ∧ (n:ℝ)*((∫ t in 0..1,V t)+d) = k:=by
    intro n
    by_cases hn: 0 < n
    · obtain ⟨d,k,hd,hk⟩ :=vb (∫ t in 0..1,V t) hn
      exact ⟨d,k,fun _=>hd,hk⟩
    · have he: n= 0:=Nat.eq_zero_of_not_pos hn
      subst n
      exact ⟨0,0,by simp⟩
  choose Δ k hΔ hk using hr
  have hsp (n: ℕ) : Periodic (fun x=>(n:ℝ)*(V x+Δ n)) 1:=
    (vO hp hV.continuous n (Δ n) (hk n)).1
  have hsi (n: ℕ) : (∫ t in 0..1, (n:ℝ)*(V t+Δ n)) = k n:=
    (vO hp hV.continuous n (Δ n) (hk n)).2
  have hsc (n: ℕ) : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x=>(n:ℝ)*(V x+Δ n)) :=
    contDiff_const.mul (hV.add QaY)
  let H n:=eL (hsp n) (hsc n).continuous (hsi n)
  have hHe (n: ℕ) (x: ℝ) : H n (x:Qaa) =
      ((n:ℝ)*((∫ t in 0..x,V t)+Δ n*x):Qaa) :=by
    rw [show H n (x:Qaa) = (((∫ t in 0..x, (n:ℝ)*(V t+Δ n)):ℝ):Qaa) from rfl]
    congr 1
    rw [Qcg,
      QdY (hV.continuous.intervalIntegrable 0 x) Qcv]
    simp only [QeB,QaQ,QaK]
    ring
  refine ⟨Δ,H,hΔ,(continuous_snd.tendsto (0,0)).comp (dH hΔ),
    fun n=>oK (hsp n) (hsc n).continuous (hsi n),hHe,?_⟩
  intro J hJp hJ
  let σ:=fun (n: ℕ) (a: Qaa) =>(((1+hJp.lift a/(n:ℝ))/(n:ℝ):ℝ):Qaa)
  have htsp (n: ℕ) : Periodic (fun a=>(n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a) 1:=by
    intro a
    dsimp only
    rw [hJp a]
  have hσ (n: ℕ) : σ n= tK (htsp n) :=by
    funext a
    induction a using QuotientAddGroup.induction_on with
    | H a=>
      change (((1+J a/(n:ℝ))/(n:ℝ):ℝ):Qaa) =
        ((((n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a):ℝ):Qaa)
      congr 1
      simp only [div_eq_mul_inv]
      ring
  refine ⟨?_,?_,?_⟩
  · intro n
    change Smooth (kB (H n) (σ n)) ∧
      Smooth (kB (H n) (σ n)).symm∧
      MeasurePreserving (kB (H n) (σ n)) μ μ
    rw [hσ]
    exact xR (hsp n) (htsp n) (hsc n) (eZ hJ n) (hsi n)
  · intro n hn x
    change kB (H n) (σ n) (project x) =
        project (oB V J 1 ((n:ℝ)⁻¹,Δ n) x) ∧
      (kB (H n) (σ n)).symm (project x) =
        project (oB V J (-1) ((n:ℝ)⁻¹,Δ n) x)
    rw [hσ]
    have Hlift (u: ℝ) : H n (u:Qaa) =
        (((∫ t in 0..u, (n:ℝ)*(V t+Δ n)):ℝ):Qaa) :=rfl
    have hgraphs: kB (H n) (tK (htsp n)) (project x) =
          project (qH (fun u=> ∫ t in 0..u, (n:ℝ)*(V t+Δ n))
            (fun a=>(n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a) x) ∧
        (kB (H n) (tK (htsp n))).symm (project x) =
          project (oD (fun u=> ∫ t in 0..u, (n:ℝ)*(V t+Δ n))
            (fun a=>(n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a) x) :=by
      constructor
      · rw [mS]
        ext i
        fin_cases i <;> simp only [project,qH,fL,
          ← QbS,Hlift,← Qce] <;> rfl
      · rw [eN]
        ext i
        fin_cases i <;> simp only [project,oD,fL,
          ← QbS,Hlift,← Qce] <;> rfl
    rw [(wO (J:=J) hV.continuous hn (Δ n)).1,
      (wO (J:=J) hV.continuous hn (Δ n)).2] at hgraphs
    exact hgraphs
  · intro r K hK d
    exact gZ hV hJ hΔ r hK d
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
lemma xS {α M: Type*} [DecidableEq α] [AddCommMonoid M]
    (f: α→ M) (S T: Finset α)
    (hS: ∀ j,j ∉ S→ f j= 0) (hT: ∀ j,j ∉ T→ f j= 0) :
    ∑ j ∈ S,f j= ∑ j ∈ T,f j:=by
  have eS: ∑ j ∈ S ∩ T,f j= ∑ j ∈ S,f j:=by
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hj hn
    exact hT j (fun ht=>hn (Finset.mem_inter.mpr ⟨hj,ht⟩))
  have eT: ∑ j ∈ S ∩ T,f j= ∑ j ∈ T,f j:=by
    apply Finset.sum_subset Finset.inter_subset_right
    intro j hj hn
    exact hS j (fun hs=>hn (Finset.mem_inter.mpr ⟨hs,hj⟩))
  exact eS.symm.trans eT
lemma yS (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S T: Finset ℤ)
    (χ: ℤ→ Qaa→ ℝ) (ψ: Qaa→ ℝ)
    (hS: ∀ j,j ∉ S→ ∀ a,χ j a= 0) (hT: ∀ j,j ∉ T→ ∀ a,χ j a= 0) :
    sB m H A S χ ψ= sB m H A T χ ψ:=by
  funext x
  apply xS
  · intro j hj
    simp [hS j hj]
  · intro j hj
    simp [hT j hj]
lemma cL
    (I: Set ℝ) (J₀: ℝ→ ℝ) (ψ: Qaa→ ℝ)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S T: Finset ℤ) (n: ℕ)
    (hS: ∀ j,j ∉ S→ ∀ a,χ ((j:ℝ)/n) a= 0)
    (hT: ∀ j,j ∉ T→ ∀ a,χ ((j:ℝ)/n) a= 0) :
    rA I J₀ ψ χ m H A S n=
      rA I J₀ ψ χ m H A T n:=by
  unfold rA
  congr 1
  funext t
  apply xS
  · intro j hj
    simp [nA,rB,lA,
      oA,vA,hS j hj]
  · intro j hj
    simp [nA,rB,lA,
      oA,vA,hT j hj]
theorem gR {ι: Type*}
    (χ: ι→ ℝ→ Qaa→ ℝ)
    (hc: ∀ i,Qaj (χ i).uncurry) (hz: ∀ i a,χ i 0 a= 0) :
    ∃ S: ℕ→ ι→ Finset ℤ,
      (∀ n i j,j ∈ S n i→ j ≠ 0) ∧
      ∀ n,0 < n→ ∀ i j,j ∈ S n i ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0:=by
  classical
  have hex (n: ℕ) (i: ι) : ∃ S: Finset ℤ,
      (∀ j ∈ S,j ≠ 0) ∧
      (0 < n→ ∀ j,j ∈ S ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0) :=by
    by_cases hn: 0 < n
    · obtain ⟨S,hS,hS'⟩ :=vI (hc i) (hz i) n hn
      refine ⟨S.filter (fun j=> ∃ a,χ i ((j:ℝ)/n) a ≠ 0),?_,?_⟩
      · intro j hj hz
        subst j
        exact hS (Finset.mem_filter.mp hj).1
      · intro _ j
        constructor
        · exact fun hj=>(Finset.mem_filter.mp hj).2
        · intro hj
          refine Finset.mem_filter.mpr ⟨?_,hj⟩
          by_contra hh
          obtain ⟨a,ha⟩ :=hj
          exact ha (hS' j hh a)
    · exact ⟨∅,by simp,fun hh=>(hn hh).elim⟩
  choose S hS hSe using hex
  exact ⟨S,hS,fun n hn i=>hSe n i hn⟩
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
theorem yM {ι: Type*} [Qan ι]
    {A: ι→ Qaa × Qaa→ ℂ} {A₀: ι→ Qaa→ ℝ→ ℂ}
    {V: ℝ→ ℝ} {m: ι→ ℤ} {o l u R: ℝ}
    (hm: ∀ i,m i ≠ 0)
    (hA: ∀ i a x,x ∈ Ioc o (o+1) → A i ((x: Qaa),a) = A₀ i a x)
    (hA₀: ∀ i a,Qab ℝ 2 (A₀ i a)) (hAc: ∀ i,Qac (A₀ i).uncurry)
    (hAd: ∀ i,Qac (fun p: Qaa × ℝ=>Qad (A₀ i p.1) p.2))
    (hAr: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>A₀ i (p.2: Qaa) p.1))
    (hsupp: ∀ i a,support (A₀ i a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hp: Periodic V 1) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hdV: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (h0: ∀ i,0 ∉ (fun x=>(m i:ℝ)*V x) '' Icc l u)
    (hAcont: ∀ i,Qac (A i))
    (hAs: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A i (p.1,p.2)))
    {B: ι→ ℝ} (hB: ∀ i,0≤ B i) (hAb: ∀ i p, ‖A i p‖^2≤ B i)
    {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8)
    {χ: ι→ ℝ→ Qaa→ ℝ}
    (hχs: ∀ i,xA (χ i).uncurry)
    (hχc: ∀ i,Qac (χ i).uncurry) (hcχ: ∀ i,Qaj (χ i).uncurry)
    (hzχ: ∀ i a,χ i 0 a= 0) (hχ: ∀ i s a,0≤ χ i s a∧ χ i s a≤ 1)
    (hχW: ∀ i s a,bA (Icc (l-R) (u+R)) (fun x=>(m i:ℝ)*V x)
      (A₀ i a) s ≠ 0→ χ i s a= 1) :
    ∃ Δ: ℕ→ ℝ, ∃ H: ℕ→ Qaa→ Qaa,
      (∀ n,0 < n→ |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n,Qac (H n)) ∧
      (∀ n (x: ℝ),H n (x:Qaa) =
        ((n:ℝ)*((∫ t in 0..x,V t)+Δ n*x):Qaa)) ∧
      ∃ C: ι→ ℝ, (∀ i,0≤ C i) ∧ ∀ L: ℝ,0 < L→ ∀ β: ℝ,
        let ψ:=wA c
        let J:=fH c L β
        let J₀:=cB c L β
        let σ:=fun (n: ℕ) a=>(((1+J a/n)/n:ℝ):Qaa)
        (∀ n,Smooth (kB (H n) (σ n)) ∧
          Smooth (kB (H n) (σ n)).symm∧
          MeasurePreserving (kB (H n) (σ n)) μ μ) ∧
        (∀ n,0 < n→ ∀ x: Cover,
          kB (H n) (σ n) (project x) =
            project (oB V J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
          (kB (H n) (σ n)).symm (project x) =
            project (oB V J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
        (∀ r: ℝ, ∀ K: Set Cover,Qaz K→ ∀ d: ℕ,
          QcO
            (fun (n: ℕ) x=>QaG ℝ d (oB V J₀ r ((n:ℝ)⁻¹,Δ n)) x)
            (fun x=>QaG ℝ d (fun y: Cover=> ![y 0+r*V (y 1),y 1,y 2]) x)
            atTop K) ∧
        ∃ S: ℕ→ ι→ Finset ℤ,
          (∀ n,0 < n→ ∀ i j,j ∈ S n i→ j ≠ 0) ∧
          (∀ n,0 < n→ ∀ i j,j ∉ S n i→ ∀ a,χ i ((j:ℝ)/n) a= 0) ∧
          (∀ n,0 < n→ ∀ i j,j ∈ S n i ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0) ∧
          ∀ η: ℝ,0 < η→ ∀ᶠ n: ℕ in atTop,
            0 < n∧ ∀ i,
            let f:=sB (m i) (H n) (A i) (S n i) (fun j=>χ i ((j:ℝ)/n)) ψ
            let p:=rA (Ioo δ (1-δ)) J₀ ψ (χ i) (m i) H (A i) (S n i) n
            let pold:=eA (fun s=> ∫ a,bA (Icc (l-R) (u+R))
              (fun x=>(m i:ℝ)*V x) (A₀ i a) s ∂Qaf)
            (∫ x: dA, ‖kA (m i) (A i) x-f (aB (H n) x)‖^2 ∂fA) <
              8*δ*B i+η∧
            (∫ z, |p z-pold z| ∂Qaf) < C i/L+4*δ*B i+η∧
            Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>p x) ∧
            (∀ k: ℤ, (∫ x: dA,Qay ℂ (f x)*f (jD (σ n) k x) ∂fA) =
              ∫ z, (p z:ℂ)*Qal k z ∂Qaf) ∧
            (∀ j u a, ‖tA ψ (χ i) (m i) H (A i) n j (u,a)‖ =
              ‖tA ψ (χ i) (m i) H (A i) n j (u,0)‖) :=by
  classical
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,hgeo⟩ :=oP hp hV
  have hPr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=> ∫ t in 0..x,V t) :=
    oE hV
  have hPV: Qad (fun x=> ∫ t in 0..x,V t) = V:=mZ hV.continuous
  have hv: Qac hp.lift:=by
    apply Qeb
    exact hV.continuous
  have heV (x: ℝ) : hp.lift (x:Qaa) = V x:=rfl
  have hneutral i:=pY (hm i) hHe (hA i) (hA₀ i) (hAc i) (hAd i)
    (hAr i) (hsupp i) hlo huo hlu hR hPr hV hPV hdV (h0 i) hHc (hAcont i) hΔt (hAs i)
    hv.measurable heV (hB i) (hAb i) c hδ hδ' (hχs i) (hχc i) (hcχ i) (hzχ i) (hχ i) (hχW i)
  choose C hC hrest using hneutral
  refine ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,hC,?_⟩
  intro L hL β
  dsimp only
  obtain ⟨hg,hgraph,hlimit⟩ :=hgeo (cB c L β)
    (eH c L β) (fE c L β)
  refine ⟨hg,hgraph,hlimit,?_⟩
  choose S hSN hST hgood using fun i=>hrest i L hL β
  obtain ⟨T,hTN,hTE⟩ :=gR χ hcχ hzχ
  have hTZ n (hn: 0 < n) i j (hj: j ∉ T n i) a: χ i ((j:ℝ)/n) a= 0:=by
    by_contra hh
    exact hj ((hTE n hn i j).mpr ⟨a,hh⟩)
  refine ⟨T,fun n _ i=>hTN n i,hTZ,hTE,?_⟩
  intro η hη
  have hgall:=(Filter.eventually_all).mpr (fun i=>hgood i η hη)
  filter_upwards [eventually_gt_atTop (0:ℕ),hgall] with n hn hall
  refine ⟨hn,fun i=> ?_⟩
  have ef:=yS (m i) (H n) (A i) (S i n) (T n i)
    (fun j=>χ i ((j:ℝ)/n)) (wA c) (hST i n hn) (hTZ n hn i)
  have ep:=cL (Ioo δ (1-δ))
    (cB c L β) (wA c) (χ i) (m i) H (A i)
    (S i n) (T n i) n (hST i n hn) (hTZ n hn i)
  simpa only [ef,ep] using hall i
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
def pC (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ) (u: ℝ) : ℂ:=
  (ψ₀ u:ℂ)*(χ s (u:Qaa):ℂ)*iA m H A j (u:Qaa)
def pB (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ)
    (b: Qaa) (u: ℝ) : ℂ:=
  pC ψ₀ χ m H A s j u*Qal m b
lemma rW {ψ₀: ℝ→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: Qaa→ Qaa} {Hl: ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ}
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hχ: xA χ.uncurry)
    (hHl: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Hl)
    (hH: ∀ t: ℝ,H (t:Qaa) = (Hl t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (s: ℝ) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (pC ψ₀ χ m H A s j) :=by
  have hχ' : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun u: ℝ=>χ s (u:Qaa)) :=
    hχ.comp (contDiff_const.prodMk Qbm)
  exact ((Complex.ofRealCLM.contDiff.comp hψ).mul
    (Complex.ofRealCLM.contDiff.comp hχ')).mul (yH hHl hH hA j)
lemma iR (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ) (b: Qaa) :
    support (pB ψ₀ χ m H A s j b) ⊆ support ψ₀:=by
  intro u hu hz
  exact hu (by simp [pB,pC,hz])
lemma jR {C: ℝ→ ℂ}
    (hC: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) C) (m: ℤ) :
    (∀ b: Qaa,Qab ℝ 2 (fun u: ℝ=>C u*Qal m b)) ∧
    Qac (fun p: Qaa × ℝ=>C p.2*Qal m p.1) ∧
    Qac (fun p: Qaa × ℝ=>Qad (fun u: ℝ=>C u*Qal m p.1) p.2) ∧
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>C p.1*Qal m (p.2:Qaa)) :=by
  refine ⟨fun _=>(hC.mul QaY).of_le (by exact WithTop.coe_le_coe.mpr (le_top: (2: ℕ∞) ≤ ⊤)),
    (hC.continuous.comp Qbi).mul ((Qal m).continuous.comp QaA),?_,
    (hC.comp QbE).mul ((aL m).comp QcB)⟩
  have hD: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Qad C) :=
    (contDiff_infty_iff_deriv.mp hC).2
  have he (p: Qaa × ℝ) : Qad (fun u: ℝ=>C u*Qal m p.1) p.2=
      Qad C p.2*Qal m p.1:=deriv_mul_const (hC.differentiable (by simp) p.2) _
  simp_rw [he]
  exact (hD.continuous.comp Qbi).mul ((Qal m).continuous.comp QaA)
lemma kR {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) {o: ℝ}
    (he: ∀ u ∈ Ioc o (o+1),ψ (u:Qaa) = ψ₀ u) :
    ∀ b u,u ∈ Ioc o (o+1) →
      tA ψ χ m H A n j ((u:Qaa),b) =
        pB ψ₀ χ m (H n) A ((j:ℝ)/n) j b u:=by
  intro b u hu
  simp only [tA,pB,pC,he u hu]
lemma lR
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ}
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun u: ℝ=>ψ u))
    (hχ: xA χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (n: ℕ) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>tA ψ χ m H A n j (p.1,p.2)) :=by
  have hs:=xU (m:=m) (j:=j) ((j:ℝ)/n) (hHl n) (hH n) hA hχ hψ
  convert hs using 1
  funext p
  dsimp [tA]
  ring
end PkT
namespace PkT
open Set
lemma bI (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ) :
    Qak (pC ψ₀ χ m H A s j) ⊆ Qak ψ₀:=by
  apply Qbn _ (Qbh _)
  intro u hu
  apply Qaq ψ₀
  intro hz
  exact hu (by simp [pC,hz])
lemma jH (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ) :
    Qak (pC ψ₀ χ m H A s j) ⊆
      (fun u: ℝ=>(s,(u:Qaa))) ⁻¹' Qak χ.uncurry:=by
  apply Qbn _
    ((Qbh _).preimage (continuous_const.prodMk continuous_quot_mk))
  intro u hu
  apply Qaq χ.uncurry
  intro hz
  exact hu (by simp [pC,show χ s (u:Qaa) = 0 from hz])
lemma bV {ψ₀: ℝ→ ℝ} {χ ξ: ℝ→ Qaa→ ℝ}
    {m q: ℤ} {H: Qaa→ Qaa}
    {A B: Qaa × Qaa→ ℂ} (s: ℝ) (j: ℤ)
    (hd: Qar (Qak χ.uncurry) (Qak ξ.uncurry)) :
    Qar (Qak (pC ψ₀ χ m H A s j))
      (Qak (pC ψ₀ ξ q H B s j)) :=by
  apply (hd.preimage (fun u: ℝ=>(s,(u:Qaa)))).mono
    (jH _ _ _ _ _ _ _)
    (jH _ _ _ _ _ _ _)
lemma sO {K: Set ℝ} {a b: ℝ}
    (hK: Qaz K) (hab: a < b) (hKI: K ⊆ Ioo a b) :
    ∃ l u R: ℝ,a < l∧ l < u∧ u < b∧ 0 < R∧
      K ⊆ Ioc l u∧ Icc (l-2*R) (u+2*R) ⊆ Ioo a b:=by
  let K' :=insert ((a+b)/2) K
  have hc: Qaz K' :=hK.insert _
  have hsub: K' ⊆ Ioo a b:=by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · constructor <;> linarith
    · exact hKI hx
  obtain ⟨x,hx,hmin⟩ :=hc.exists_isMinOn (insert_nonempty _ _) continuous_id.continuousOn
  obtain ⟨y,hy,hmax⟩ :=hc.exists_isMaxOn (insert_nonempty _ _) continuous_id.continuousOn
  have hx' :=hsub hx
  have hy' :=hsub hy
  have hxy: x≤ y:=hmin hy
  let l:=(a+x)/2
  let u:=(y+b)/2
  have hal: a < l:=by dsimp [l]; linarith [hx'.1]
  have hlu: l < u:=by dsimp [l,u]; linarith [hx'.1,hy'.2]
  have hub: u < b:=by dsimp [u]; linarith [hy'.2]
  let R:=min (l-a) (b-u)/4
  have hR: 0 < R:=QbJ (lt_min (sub_pos.mpr hal) (sub_pos.mpr hub)) (by norm_num)
  have hR₁: 4*R≤ l-a:=by dsimp [R]; linarith [QcG (l-a) (b-u)]
  have hR₂: 4*R≤ b-u:=by dsimp [R]; linarith [QcE (l-a) (b-u)]
  refine ⟨l,u,R,hal,hlu,hub,hR,?_,?_⟩
  · intro z hz
    have hz' : z ∈ K' :=mem_insert_of_mem _ hz
    have hminz:=hmin hz'
    have hmaxz:=hmax hz'
    constructor <;> dsimp [l,u] at * <;> linarith
  · intro z hz
    constructor <;> linarith [hz.1,hz.2]
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
abbrev gA {ι: Type*} (S: ι→ Finset ℤ) := Σ i, {j // j ∈ S i}
def pE {ι: Type*} (S: ι→ Finset ℤ) (ψ₀: ℝ→ ℝ)
    (χ: ι→ ℝ→ Qaa→ ℝ) (m: ι→ ℤ)
    (H: Qaa→ Qaa) (A: ι→ Qaa × Qaa→ ℂ)
    (n: ℕ) (i: gA S) : ℝ→ ℂ:=
  pC ψ₀ (χ i.1) (m i.1) H (A i.1) ((i.2.val:ℝ)/n) i.2.val
lemma eU {ι: Type*} {S: ι→ Finset ℤ} {ψ₀: ℝ→ ℝ}
    {χ: ι→ ℝ→ Qaa→ ℝ} {m: ι→ ℤ}
    {H: Qaa→ Qaa} {A: ι→ Qaa × Qaa→ ℂ}
    {n: ℕ} (hd: QaH (fun i j=>Qar (Qak (χ i).uncurry) (Qak (χ j).uncurry)))
    (i k: gA S) (hne: i ≠ k) (he: i.2.val= k.2.val) :
    Qar (Qak (pE S ψ₀ χ m H A n i))
      (Qak (pE S ψ₀ χ m H A n k)) :=by
  have hne' : i.1 ≠ k.1:=by
    intro h
    apply hne
    cases i with
    | mk r i=>
      cases k with
      | mk t k=>
        dsimp at h he
        cases h
        exact congrArg (Sigma.mk r) (QbK he)
  dsimp [pE]
  rw [he]
  exact bV _ _ (hd hne')
theorem oN {ι: Type*} [Qan ι]
    (S: ι→ Finset ℤ) (ψ₀: ℝ→ ℝ) (χ: ι→ ℝ→ Qaa→ ℝ)
    (m: ι→ ℤ) (H: Qaa→ Qaa)
    (A: ι→ Qaa × Qaa→ ℂ) (n: ℕ)
    (hS: ∀ i j,j ∈ S i→ j ≠ 0)
    (hψ: Qaj ψ₀) (I: Set ℝ) (hψI: Qak ψ₀ ⊆ I)
    (hχd: QaH (fun i j=>Qar (Qak (χ i).uncurry) (Qak (χ j).uncurry)))
    (φ: Qaa→ ℝ) (hφ: Qac φ)
    (hi: InjOn (fun u: ℝ=>φ (u:Qaa)) I) :
    ∃ c: ℕ,0 < c∧
      (∀ u: ℝ, (c:ℝ)+φ (u:Qaa) ≠ 0) ∧
      ∃ (ξ: gA S→ ℝ→ ℝ) (T: ℕ→ gA S→ Finset ℤ),
      (∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (ξ i) ∧ Qaj (ξ i) ∧
        ξ i 0= 0∧ (∀ s,0≤ ξ i s∧ ξ i s≤ 1) ∧
        ∀ s ∈ (fun u: ℝ=>(i.2.val:ℝ)*((c:ℝ)+φ (u:Qaa))) ''
          Qak (pE S ψ₀ χ m H A n i),ξ i=ᶠ[𝓝 s] 1) ∧
      QaH (fun i j=>Qar (Qak (ξ i)) (Qak (ξ j))) ∧
      (∀ N i, (0:ℤ) ∉ T N i) ∧
      (∀ N,QaH (fun i j=>Qar (T N i) (T N j))) ∧
      ∀ N,0 < N→ ∀ i j,j ∈ T N i ↔ ξ i ((j:ℝ)/N) ≠ 0:=by
  classical
  let q: gA S→ ℤ:=fun i=>i.2.val
  have hq (i: gA S) : q i ≠ 0:=hS i.1 i.2.val i.2.property
  let q' : Option (gA S) → ℤ:=fun i=>i.elim 1 q
  have hq' (i: Option (gA S)) : q' i ≠ 0:=by
    cases i with
    | none=>norm_num [q']
    | some i=>exact hq i
  obtain ⟨c,hc,hc0,hsep⟩ :=xH q' φ hq' hφ
  have h0 (u: ℝ) : (c:ℝ)+φ (u:Qaa) ≠ 0:=by
    simpa [q'] using hc0 none (u:Qaa)
  let V: ℝ→ ℝ:=fun u=>(c:ℝ)+φ (u:Qaa)
  let K (i: gA S) :=Qak (pE S ψ₀ χ m H A n i)
  have hK i: Qaz (K i) :=hψ.of_isClosed_subset (Qbh _)
    (bI _ _ _ _ _ _ _)
  have hKI i: K i ⊆ I:=(bI _ _ _ _ _ _ _).trans hψI
  have hVi: InjOn V I:=fun x hx y hy he=>hi hx hy (Qek he)
  have hV: Qac V:=continuous_const.add (hφ.comp continuous_quot_mk)
  have hd (i j: gA S) (hne: i ≠ j) (he: q i= q j) :
      Qar (K i) (K j) :=eU hχd i j hne he
  have hs i j x (_hx: x ∈ I) y (_hy: y ∈ I)
      (he: (q i:ℝ)*V x= (q j:ℝ)*V y) : q i= q j:=
    hsep (some i) (some j) (x:Qaa) (y:Qaa) he
  obtain ⟨ξ,T,hξ,hξd,hT0,hTd,hT⟩ :=vU q V I K
    (fun _=>univ) hq hV hVi hK hKI (fun x _=>h0 x) hs hd
    (fun _=>QdF) (fun _ _ _=>mem_univ _)
  refine ⟨c,hc,h0,ξ,T,?_,hξd,hT0,hTd,hT⟩
  intro i
  have hz: ξ i 0= 0:=by
    by_contra hh
    have hm:=(hT 1 (by norm_num) i 0).mpr (by simpa using hh)
    exact hT0 1 i hm
  exact ⟨(hξ i).1,(hξ i).2.1,hz,(hξ i).2.2.2⟩
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
structure aA (ι: Type*) where
  m: ι→ ℤ
  nonzero: ∀ i,m i ≠ 0
  A: ι→ Qaa × Qaa→ ℂ
  A₀: ι→ Qaa→ ℝ→ ℂ
  o: ℝ
  l: ℝ
  u: ℝ
  R: ℝ
  lo: o≤ l
  uo: u≤ o+1
  lu: l≤ u
  bJ: 0 < R
  tC: ∀ i a x,x ∈ Ioc o (o+1) → A i ((x:Qaa),a) = A₀ i a x
  two: ∀ i a,Qab ℝ 2 (A₀ i a)
  continuous_lift: ∀ i,Qac (A₀ i).uncurry
  continuous_deriv: ∀ i,Qac (fun p: Qaa × ℝ=>Qad (A₀ i p.1) p.2)
  vD: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
    (fun p: ℝ × ℝ=>A₀ i (p.2:Qaa) p.1)
  yB: ∀ i a,support (A₀ i a) ⊆ Ioc l u
  jA: ∀ i,Qac (A i)
  dC: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
    (fun p: ℝ × ℝ=>A i (p.1,p.2))
  V: ℝ→ ℝ
  periodic: Periodic V 1
  lB: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V
  fC: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x
def aA.rD {ι: Type*} (F: aA ι) : Prop:=
  (∀ i a x, ‖F.A₀ i a x‖ = ‖F.A₀ i 0 x‖) ∧
    ∀ i u a, ‖F.A i (u,a)‖ = ‖F.A i (u,0)‖
lemma xb {J: ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (n: ℕ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun u=>(1+J u/n)/n) :=
  (contDiff_const.add (hJ.div_const _)).div_const _
lemma iM {J: ℝ→ ℝ} {n: ℕ} {x: ℝ}
    (hn: 0 < n) (hd: 0 < Qad J x) :
    0 < Qad (fun u=>(1+J u/n)/n) x:=by
  simpa only [deriv_div_const,deriv_const_add] using
    QbJ (QbJ hd (show (0:ℝ)<n by exact_mod_cast hn)) (show (0:ℝ)<n by exact_mod_cast hn)
theorem sX {ι: Type*} [Qan ι]
    (m: ι→ ℤ) (A: ι→ Qaa × Qaa→ ℂ)
    (H: ℕ→ Qaa→ Qaa) (Hl: ℕ→ ℝ→ ℝ)
    (χ: ι→ ℝ→ Qaa→ ℝ) (S: ι→ Finset ℤ)
    (hS: ∀ i j,j ∈ S i→ j ≠ 0)
    (hAc: ∀ i,Qac (A i))
    (hAs: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A i (p.1,p.2)))
    (hχ: ∀ i,xA (χ i).uncurry) (hχc: ∀ i,Qac (χ i).uncurry)
    (hHc: ∀ n,Qac (H n))
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hHe: ∀ n (x: ℝ),H n (x:Qaa) = (Hl n x:Qaa))
    {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8)
    {J: ℝ→ ℝ} (hpJ: Periodic J 1) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hdJ: ∀ x ∈ Ioo δ (1-δ),0 < Qad J x) {n: ℕ} (hn: 0 < n) :
    ∃ F: aA (gA S),
      (∀ i,F.m i= i.2.val) ∧
      (∀ i,F.A i= tA (wA c) (χ i.1) (m i.1) H (A i.1) n i.2.val) ∧
      (∀ i,F.A₀ i= pB c.ψ (χ i.1) (m i.1) (H n) (A i.1)
        ((i.2.val:ℝ)/n) i.2.val) ∧
      F.V= (fun x=>(1+J x/n)/n) ∧ F.o= 0∧
      δ < F.l∧ F.u < 1-δ∧ F.rD:=by
  obtain ⟨l,u,R,hδl,hlu,huδ,hR,hKI,hbuffer⟩ :=sO
    c.tG (by linarith: δ < 1-δ) c.cK
  let ψ:=wA c
  have hψs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>ψ x) :=by
    simp only [ψ,oI]
    exact wI c.zI c.tG
  have hψe: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = c.ψ x:=by
    intro x hx
    rw [show ψ (x:Qaa) = wP c x from oI c x]
    exact sF ((Qaq c.ψ).trans
      (c.cK.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
  let A' (i: gA S) :=tA ψ (χ i.1) (m i.1) H (A i.1) n i.2.val
  let A₀' (i: gA S) :=pB c.ψ (χ i.1) (m i.1) (H n) (A i.1)
    ((i.2.val:ℝ)/n) i.2.val
  have hcore (i: gA S) :=rW (m:=m i.1) c.zI (hχ i.1)
    (hHl n) (hHe n) (hAs i.1) ((i.2.val:ℝ)/n) i.2.val
  have hreg (i: gA S) :=jR (hcore i) (m i.1)
  have hA' i: Qac (A' i) :=by
    dsimp [A',tA]
    exact (((Complex.continuous_ofReal.comp ((nC c).comp QaA)).mul
      (Complex.continuous_ofReal.comp ((hχc i.1).comp (continuous_const.prodMk QaA)))).mul
      ((eB (hHc n) (hAc i.1) _).comp QaA)).mul
      ((Qal (m i.1)).continuous.comp Qbi)
  let F: aA (gA S) := {
    m:=fun i=>i.2.val
    nonzero:=fun i=>hS i.1 i.2.val i.2.property
    A:=A'
    A₀:=A₀'
    o:=0
    l:=l
    u:=u
    R:=R
    lo:=hδ.le.trans hδl.le
    uo:=by linarith
    lu:=hlu.le
    bJ:=hR
    tC:=fun i=>kR (χ i.1) (m i.1) H (A i.1) n i.2.val hψe
    two:=fun i=>(hreg i).1
    continuous_lift:=fun i=>(hreg i).2.1
    continuous_deriv:=fun i=>(hreg i).2.2.1
    vD:=fun i=>(hreg i).2.2.2
    yB:=fun i a=>(iR _ _ _ _ _ _ _ a).trans
      ((Qaq c.ψ).trans hKI)
    jA:=hA'
    dC:=fun i=>lR hψs (hχ i.1) hHl hHe (hAs i.1) n i.2.val
    V:=fun x=>(1+J x/n)/n
    periodic:=fun x=>by dsimp; rw [hpJ x]
    lB:=xb hJ n
    fC:=fun x hx=>iM hn (hdJ x (hbuffer hx)) }
  refine ⟨F,fun _=>rfl,fun _=>rfl,fun _=>rfl,rfl,rfl,hδl,huδ,?_,?_⟩
  · intro i a x
    dsimp [F,A₀',pB]
    simp only [QaC,QbY]
  · intro i v a
    exact nL ψ (χ i.1) (m i.1) H (A i.1) n i.2.val v a
lemma tX {ι: Type*} {S: ι→ Finset ℤ}
    (hd: QaH (fun i j=>Qar (S i) (S j))) :
    Injective (fun i: gA S=>i.2.val) :=by
  intro i j he
  have hij: i.1= j.1:=by
    by_contra h
    exact Finset.disjoint_left.mp (hd h) i.2.property (by simpa only [he] using j.2.property)
  cases i with
  | mk i k=>
    cases j with
    | mk j l=>
      dsimp at hij he
      subst j
      exact congrArg (Sigma.mk i) (QbK he)
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators FourierTransform
namespace PkT
universe u
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators FourierTransform
namespace PkT
universe u
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
namespace aA
variable {ι: Type*} (F: aA ι)
def core (i: ι) : Set ℝ:=Qak (F.A₀ i 0)
lemma tb (i: ι) : F.core i ⊆ Icc F.l F.u:=
  Qbn ((F.yB i 0).trans Ioc_subset_Icc_self) isClosed_Icc
lemma dd (i: ι) : Qaz (F.core i) :=
  isCompact_Icc.of_isClosed_subset (Qbh _) (F.tb i)
lemma ga (hmod: F.rD) (i: ι) (a: Qaa) :
    support (F.A₀ i a) ⊆ F.core i:=by
  intro x hx
  apply Qaq _
  intro hz
  apply hx
  apply norm_eq_zero.mp
  rw [hmod.1 i a x,hz,norm_zero]
lemma ic [Finite ι] : ∃ B: ℝ,0≤ B∧ ∀ i p, ‖F.A i p‖^2≤ B:=by
  classical
  have hb i:=(isCompact_range ((F.jA i).norm.pow 2)).isBounded.exists_norm_le
  choose B hB using hb
  obtain ⟨C,hC⟩ :=(Set.finite_range B).isCompact.isBounded.exists_norm_le
  refine ⟨max C 0,Qbc _ _,fun i p=> ?_⟩
  have h₁:=hB i _ (mem_range_self p)
  have h₂:=hC _ (mem_range_self i)
  exact (Qbx _).trans (h₁.trans ((Qbx _).trans (h₂.trans (QaU _ _))))
def carrier (c: ℤ) : aA ι:= { F with
  V:=fun x=>(c:ℝ)+F.V x
  periodic:=fun x=>by dsimp; rw [F.periodic x]
  lB:=contDiff_const.add F.lB
  fC:=fun x hx=>by
    simpa only [deriv_const_add] using F.fC x hx }
lemma mc (c: ℤ) (x: ℝ) :
    ((F.carrier c).V x:Qaa) = (F.V x:Qaa) :=by
  change (((c:ℝ)+F.V x:ℝ):Qaa) = _
  rw [QbS]
  have hc: ((c:ℝ):Qaa) = 0:=
    (QdU 1).mpr ⟨c,by simp⟩
  rw [hc,Qba]
end aA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma cV {p q: Qaa→ ℝ}
    (hp: Qac p) (hq: Qac q) (hp0: ∀ z,0≤ p z) (hq0: ∀ z,0≤ q z)
    (he: AddCircle.haarAddCircle.withDensity (fun z=>Qau (p z)) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qau (q z))) : p= q:=by
  apply (Continuous.ae_eq_iff_eq Qaf hp hq).mp
  have hh:=(withDensity_eq_iff_of_sigmaFinite
    hp.measurable.ennreal_ofReal.aemeasurable hq.measurable.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [hh] with z hz
  have hh:=congrArg ENNReal.toReal hz
  simpa only [QbP (hp0 z),QbP (hq0 z)] using hh
lemma mQ {ι: Type*} (S: Finset ι) (q: ι→ ℝ→ ℝ)
    (hq: ∀ i ∈ S,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (q i))
    (hc: ∀ i ∈ S,Qaj (q i)) :
    eA (fun x=> ∑ i ∈ S,q i x) =
      fun z=> ∑ i ∈ S,eA (q i) z:=by
  have hqS: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=> ∑ i ∈ S,q i x) :=QcA hq
  have hcS: Qaj (fun x=> ∑ i ∈ S,q i x) :=by
    have h:=HasCompactSupport.finset_sum hc
    rwa [show (∑ i ∈ S,q i) = (fun x=> ∑ i ∈ S,q i x) from
      funext fun x=>Finset.sum_apply x S q] at h
  apply (Continuous.ae_eq_iff_eq Qaf
    (eE (dE hqS hcS).continuous)
    (QaE _ (fun i hi=>eE
      (dE (hq i hi) (hc i hi)).continuous))).mp
  exact xI S q
    (fun i hi=>(hq i hi).continuous.measurable)
    (fun i hi=>(hq i hi).continuous.integrable_of_hasCompactSupport (hc i hi))
namespace aA
variable {ι: Type*} (F: aA ι)
def weight (i: ι) : ℝ→ ℝ:=
  bA (Icc (F.l-F.R) (F.u+F.R)) (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i 0)
def density (i: ι) : Qaa→ ℝ:=eA (F.weight i)
lemma weight_nonneg (i: ι) (s: ℝ) : 0≤ F.weight i s:=
  oH (fun _=>Qaw _) s
lemma density_nonneg (i: ι) (z: Qaa) : 0≤ F.density i z:=
  mD (F.weight_nonneg i) z
lemma yV (i: ι) : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (F.A₀ i 0) :=by
  simpa only [Qbw,AddCircle.coe_zero] using
    (F.vD i).comp (show Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>(x,(0:ℝ))) from contDiff_id.prodMk QaY)
lemma qY (i: ι) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (F.weight i) ∧ Qaj (F.weight i) :=by
  let q:=fun x=> ‖F.A₀ i 0 x‖^2
  have hqs: Qak q ⊆ F.core i:=by
    apply closure_mono
    intro x hx hz
    exact hx (by simp [q,hz])
  have hqc: Qaj q:=(F.dd i).of_isClosed_subset QcP hqs
  have hs: Qak q ⊆ Ioo (F.l-F.R) (F.u+F.R) :=by
    intro x hx
    have hh:=F.tb i (hqs hx)
    constructor <;> linarith [F.bJ,hh.1,hh.2]
  have has: support (F.A₀ i 0) ⊆ Ioo (F.l-F.R) (F.u+F.R) :=by
    intro x hx
    have hh:=F.yB i 0 hx
    constructor <;> linarith [F.bJ,hh.1,hh.2]
  have hb:=xB (F.nonzero i) F.bJ F.lB F.fC
  have he:=bE Ioo_subset_Icc_self hb.1 has
  change Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
    (bA _ _ _) ∧ Qaj (bA _ _ _)
  rw [he]
  exact ⟨kQ (contDiff_const.mul F.lB) Qbr
    (hb.1.mono Ioo_subset_Icc_self) hb.2 ((F.yV i).norm_sq (𝕜:= ℂ)) hqc hs,
    zO (continuous_const.mul F.lB.continuous) hqc⟩
lemma nc (i: ι) : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
    (fun x: ℝ=>F.density i (x:Qaa)) :=
  dE (F.qY i).1 (F.qY i).2
lemma pD (i: ι) : Qac (F.density i) :=
  eE (F.nc i).continuous
lemma cI: Qac F.periodic.lift:=by
  apply Qeb
  exact F.lB.continuous
theorem zV (hmod: F.rD) (i: ι) :
    qA (fun u=>(F.periodic.lift u:Qaa)) (F.m i) (F.A i) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qau (F.density i z)) :=by
  have hb:=xB (F.nonzero i) F.bJ F.lB F.fC
  have hs: support (F.A₀ i 0) ⊆ Ioo (F.l-F.R) (F.u+F.R) :=by
    intro x hx
    have hh:=F.yB i 0 hx
    constructor <;> linarith [F.bJ,hh.1,hh.2]
  have he:=gM (m:=F.m i) (c:=0) (v:=F.periodic.lift)
    (F.jA i) (F.yV i).continuous (hmod.2 i)
    (F.tC i 0) ((F.yB i 0).trans (by
      intro x hx; exact ⟨Qbd F.lo hx.1,hx.2.trans F.uo⟩)) hs
    F.cI.measurable F.lB (fun _ _=>rfl)
    Qbr Ioo_subset_Icc_self hb.1 hb.2
  simpa only [Int.cast_zero,QaQ,density,weight] using he
lemma yb (hmod: F.rD) (i: ι) :
    eA (fun s=> ∫ a,bA (Icc (F.l-F.R) (F.u+F.R))
      (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i a) s ∂Qaf) = F.density i:=by
  congr 1
  funext s
  simp [fM (hmod.1 i),weight]
end aA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma fO (I: Set ℝ) (J: ℝ→ ℝ) (ψ: Qaa→ ℝ)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ) (n: ℕ) (z: Qaa) :
    0≤ rA I J ψ χ m H A S n z:=by
  apply mD
  intro t
  apply Qdz
  intro j _hj
  exact gH
    (aI (zG ψ χ _ n j) 0) (Qbb n) j t
lemma jM (I: Set ℝ) (J: ℝ→ ℝ) (ψ: Qaa→ ℝ)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (j: ℤ) (n: ℕ) :
    rA I J ψ χ m H A {j} n=
      eA (nA I J (invFunOn J I) (Qad J)
        (oA 0 (vA ψ χ
          (fun n j=>iA m (H n) A j) n j)) n j) :=by
  simp only [rA,Finset.sum_singleton]
lemma bK
    {I: Set ℝ} {J: ℝ→ ℝ} {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ} {S: Finset ℤ} {n: ℕ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hc: Qaj ψ₀)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qak ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχ: xA χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) :
    rA I J ψ χ m H A S n=
      fun z=> ∑ j ∈ S,rA I J ψ χ m H A {j} n z:=by
  unfold rA
  simp only [Finset.sum_singleton]
  simp_rw [dO χ m H A n _ he (hs.trans inter_subset_left)]
  apply mQ
  · intro j _hj
    exact qK hJ hIo hinj hd
      (oL hψ hχ hHl hH hA n j)
      (bF hc χ m H A n j)
      ((aF ψ₀ χ m H A n j).trans (hs.trans inter_subset_right)) n j
  · intro j hj
    exact fK hJ.continuous
      (bF hc χ m H A n j)
      (by exact_mod_cast hn.ne') (by exact_mod_cast hS j hj)
lemma qI
    {I: Set ℝ} {J: ℝ→ ℝ} {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ} {S: Finset ℤ} {n: ℕ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qao I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hc: Qaj ψ₀)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qak ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχ: xA χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) (E: ℤ→ Prop) [DecidablePred E] :
    rA I J ψ χ m H A (S.filter E) n=
      fun z=> ∑ j: ↥S,if E j.val then
        rA I J ψ χ m H A {j.val} n z else 0:=by
  rw [bK hJ hIo hinj hd hψ hc he hs hχ hHl hH hA hn
    (fun j hj=>hS j (Finset.mem_filter.mp hj).1)]
  funext z
  rw [Finset.sum_filter]
  exact (Qeo S (fun j=>if E j then
    rA I J ψ χ m H A {j} n z else 0)).symm
theorem tO {ι: Type*} (F: aA ι)
    (hmod: F.rD) (i: ι)
    {I: Set ℝ} {J: Qaa→ ℝ} {J₀: ℝ→ ℝ}
    {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m j: ℤ} {n: ℕ} {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ}
    (hm: F.m i= j) (hamp: F.A i= tA ψ χ m H A n j)
    (hspeed: ∀ a, (F.periodic.lift a:Qaa) = (((1+J a/n)/n:ℝ):Qaa))
    (hJc: Qac J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qao I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    (hψc: Qac ψ) (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀)
    (hc: Qaj ψ₀)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qak ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχc: Qac χ.uncurry) (hχ: xA χ.uncurry)
    (hHc: ∀ n,Qac (H n))
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hAc: Qac A)
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hn: 0 < n) :
    F.density i= rA I J₀ ψ χ m H A {j} n:=by
  have hj: j ≠ 0:=hm ▸ F.nonzero i
  have hps:=gG (m:=m) hJ hIo hinj hd hψ hc he hs hχ hHl hH hA hn
    (S:= {j}) (fun k hk=>by simpa only [Finset.mem_singleton.mp hk] using hj)
  apply cV (F.pD i)
    (eE hps.continuous) (F.density_nonneg i)
    (fO I J₀ ψ χ m H A {j} n)
  rw [← F.zV hmod i,hm,hamp,show
    (fun a=>(F.periodic.lift a:Qaa)) =
      (fun a=>(((1+J a/n)/n:ℝ):Qaa)) from funext hspeed,
    jM]
  exact tH hψc hχc hHc hAc
    (fun x hx hp=>(hs (Qaq ψ₀ (by rwa [he x hx] at hp))).2)
    hJc.measurable hJ hJe hIo hinj hd hn hj
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma dV (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) (p: Qaa × Qaa) :
    tA ψ (fun s a=>χ (-s) a) (-m) H (fun x=>conj (A x)) n j p=
      conj (tA ψ χ m H A n (-j) p) :=by
  simp only [tA,rJ,QbZ,neg_div,QbO,
    QdA,fourier_neg]
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
namespace aA
variable {ι: Type*} (F: aA ι)
def qD (δ: ℝ) : Prop:=
  F.o= 0∧ δ < F.l∧ F.u < 1-δ∧
    ∀ x ∈ Ioo δ (1-δ),0 < Qad F.V x
structure Reflection (τ: ι→ ι) : Prop where
  index: ∀ i,F.m (τ i) = -F.m i
  bG: ∀ i p,F.A (τ i) p= conj (F.A i p)
  lift: ∀ i a x,F.A₀ (τ i) a x= conj (F.A₀ i a x)
variable {F}
lemma Reflection.nZ {τ: ι→ ι} (h: F.Reflection τ) (hi: Injective F.m) :
    Involutive τ:=fun i=>hi (by rw [h.index,h.index,Qbz])
lemma Reflection.core {τ: ι→ ι} (h: F.Reflection τ) (i: ι) :
    F.core (τ i) = F.core i:=by
  unfold aA.core Qak
  congr 1
  ext x
  simp only [mem_support,h.lift,map_ne_zero]
end aA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
namespace aA
variable {ι κ: Type*} (F: aA ι)
def qB (i: ι) : Set (ℝ × Qaa) :=
  Qak (fun p: ℝ × Qaa=>F.A₀ i p.2 p.1)
lemma dL (i: ι) : F.qB i ⊆ Icc F.l F.u ×ˢ univ:=by
  apply Qbn
  · intro p hp
    exact ⟨⟨(F.yB i p.2 hp).1.le,(F.yB i p.2 hp).2⟩,mem_univ _⟩
  · exact isClosed_Icc.prod QdN
lemma oZ (i: ι) : Qaz (F.qB i) :=
  (isCompact_Icc.prod QbB).of_isClosed_subset (Qbh _) (F.dL i)
lemma aH (i: ι) (a: Qaa) {x: ℝ}
    (hx: x ∈ support (F.A₀ i a)) : (x,a) ∈ F.qB i:=Qaq _ hx
lemma sW {τ: ι→ ι} (hr: F.Reflection τ) (i: ι) :
    F.qB (τ i) = F.qB i:=by
  unfold qB Qak
  congr 1
  ext p
  simp only [mem_support,hr.lift,map_ne_zero]
def iF (q: κ→ ι) (χ: κ→ ℝ × Qaa→ ℝ)
    (hχ: ∀ k,xA (χ k)) (hc: ∀ k,Qaj (χ k))
    (hs: ∀ k,support (χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ) : aA κ where
  m:=fun k=>F.m (q k)
  nonzero:=fun k=>F.nonzero (q k)
  A:=fun k p=>(oC (χ k) p:ℂ)*F.A (q k) p
  A₀:=fun k a x=>(χ k (x,a):ℂ)*F.A₀ (q k) a x
  o:=F.o
  l:=F.l
  u:=F.u
  R:=F.R
  lo:=F.lo
  uo:=F.uo
  lu:=F.lu
  bJ:=F.bJ
  tC:=by
    intro k a x hx
    rw [tN (hs k) hx,F.tC (q k) a x hx]
  two:=by
    intro k a
    have hh:=(nI (hχ k)).1 a
    exact ((Complex.ofRealCLM.contDiff.comp hh).of_le
      (WithTop.coe_le_coe.mpr (le_top: (2:ℕ∞) ≤ ⊤))).mul (F.two (q k) a)
  continuous_lift:=by
    intro k
    exact (Complex.continuous_ofReal.comp ((hχ k).continuous.comp QcW)).mul
      (F.continuous_lift (q k))
  continuous_deriv:=by
    intro k
    have he (p: Qaa × ℝ) :
        Qad (fun x=>(χ k (x,p.1):ℂ)*F.A₀ (q k) p.1 x) p.2=
          Complex.ofReal (Qad (fun x=>χ k (x,p.1)) p.2)*F.A₀ (q k) p.1 p.2 +
          (χ k (p.2,p.1):ℂ)*Qad (F.A₀ (q k) p.1) p.2:=by
      have hχd:=((nI (hχ k)).1 p.1).differentiable (by simp) p.2
      have hFd:=(F.two (q k) p.1).differentiable (by norm_num) p.2
      have hx: Qbt (fun x=>(χ k (x,p.1):ℂ))
          (Complex.ofReal (Qad (fun x=>χ k (x,p.1)) p.2)) p.2:=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hχd.hasDerivAt
      exact (hx.mul hFd.hasDerivAt).deriv
    simp_rw [he]
    exact ((Complex.continuous_ofReal.comp ((nI (hχ k)).2.2.comp QcW)).mul
      (F.continuous_lift (q k))).add
      ((Complex.continuous_ofReal.comp ((hχ k).continuous.comp QcW)).mul (F.continuous_deriv (q k)))
  vD:=fun k=>(Complex.ofRealCLM.contDiff.comp (hχ k)).mul (F.vD (q k))
  yB:=by
    intro k a x hx
    apply F.yB (q k) a
    intro hz
    exact hx (by simp [hz])
  jA:=fun k=>(Complex.continuous_ofReal.comp
    (rF (hχ k) (hc k))).mul (F.jA (q k))
  dC:=fun k=>(Complex.ofRealCLM.contDiff.comp
    (lT (hχ k) (hc k))).mul (F.dC (q k))
  V:=F.V
  periodic:=F.periodic
  lB:=F.lB
  fC:=F.fC
lemma sR (q: κ→ ι) (χ: κ→ ℝ × Qaa→ ℝ)
    (hχ: ∀ k,xA (χ k)) (hc: ∀ k,Qaj (χ k))
    (hs: ∀ k,support (χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ) (k: κ) :
    (F.iF q χ hχ hc hs).qB k ⊆ Qak (χ k) :=by
  apply Qbn
  · intro p hp
    apply Qaq
    intro hz
    exact hp (by simp [iF,hz])
  · exact Qbh _
end aA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
theorem aW {ι: Type*} [Finite ι]
    (F: aA ι)
    (hd: ∀ i j,i ≠ j→ F.m i= F.m j→ Qar (F.qB i) (F.qB j))
    (τ: ι→ ι) (hτ: Involutive τ) (hr: F.Reflection τ) :
    ∃ c: ℕ,0 < c∧ (∀ x: ℝ, (c:ℝ)+F.V x ≠ 0) ∧
      ∃ χ: ι→ ℝ→ Qaa→ ℝ,
        (∀ i,xA (χ i).uncurry∧ Qaj (χ i).uncurry∧
          (∀ a,χ i 0 a= 0) ∧ (∀ s a,0≤ χ i s a∧ χ i s a≤ 1) ∧
          ∀ (C: Set ℝ) a s,bA C
            (fun x=>(F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0→ χ i s a= 1) ∧
        QaH (fun i j=>Qar (Qak (χ i).uncurry) (Qak (χ j).uncurry)) ∧
        (∀ i s a,χ (τ i) s a= χ i (-s) a) :=by
  classical
  let m: Option ι→ ℤ:=fun i=>i.elim 1 F.m
  have hm (i: Option ι) : m i ≠ 0:=by
    cases i with
    | none=>norm_num [m]
    | some i=>exact F.nonzero i
  obtain ⟨c,hc,hc0,hsep⟩ :=xH m F.periodic.lift hm F.cI
  let V: ℝ→ ℝ:=fun x=>(c:ℝ)+F.V x
  have h0 (x: ℝ) : V x ≠ 0:=by simpa [m,V] using hc0 none (x:Qaa)
  have hV: Qac V:=continuous_const.add F.lB.continuous
  have hi: InjOn V (Icc F.l F.u) :=by
    apply StrictMonoOn.injOn
    apply QcY (QbW _ _) hV.continuousOn
    intro x hx
    have hx' :=Qbo hx
    dsimp [V]
    rw [deriv_const_add]
    exact F.fC x ⟨by linarith [hx'.1,F.bJ],by linarith [hx'.2,F.bJ]⟩
  let E (i: ι) :=tE (F.m i) V (F.qB i)
  have hEc i: Qaz (E i) :=pW hV (F.oZ i)
  have hEd: QaH (Qar on E) :=by
    intro i j hij
    by_cases he: F.m i= F.m j
    · change Qar (tE (F.m i) V (F.qB i))
        (tE (F.m j) V (F.qB j))
      rw [← he]
      exact eR (F.nonzero i) hi
        (F.dL i) (F.dL j) (hd i j hij he)
    · apply zN
      intro p hp q hq h
      exact he (hsep (some i) (some j) (p.1:Qaa) (q.1:Qaa) h)
  let U: Set (ℝ × Qaa) := {p | p.1 ≠ 0}
  have hU: Qao U:=isOpen_ne_fun QaA Qbv
  have hEU i: E i ⊆ U:=by
    rintro _ ⟨p,hp,rfl⟩
    exact Qcj (by exact_mod_cast F.nonzero i) (h0 p.1)
  obtain ⟨ξ,hξ,hξd⟩ :=vH E (fun _=>U) hEc (fun _=>hU) hEU hEd
  let χ: ι→ ℝ→ Qaa→ ℝ:=fun i s a=>ξ i (s,a)*ξ (τ i) (-s,a)
  have hsub i: Qak (χ i).uncurry ⊆ Qak (ξ i) :=tsupport_mul_subset_left
  have hre i {s: ℝ} {a: Qaa} (hs: (s,a) ∈ E i) : (-s,a) ∈ E (τ i) :=by
    obtain ⟨p,hp,he⟩ :=hs
    have he1:=congrArg Qby he
    have he2:=congrArg Prod.snd he
    dsimp only at he1 he2
    refine ⟨p,(F.sW hr i).symm ▸ hp,?_⟩
    apply Prod.ext
    · change (F.m (τ i):ℝ)*V p.1= -s
      rw [hr.index,QbZ,neg_mul,he1]
    · exact he2
  have hsE (i: ι) (C: Set ℝ) (a: Qaa) (s: ℝ)
      (hs: bA C (fun x=>(F.m i:ℝ)*V x) (F.A₀ i a) s ≠ 0) :
      (s,a) ∈ E i:=by
    obtain ⟨x,hx,hxs⟩ :=mF
      (show support (F.A₀ i a) ⊆ {x | (x,a) ∈ F.qB i} from
        fun x hx=>F.aH i a hx) hs
    exact ⟨(x,a),hx,Prod.ext hxs rfl⟩
  refine ⟨c,hc,h0,χ,fun i=> ⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (hξ i).1.mul ((hξ (τ i)).1.comp (contDiff_fst.neg.prodMk QcB))
  · exact (hξ i).2.1.mul_right
  · intro a
    have hz: ξ i (0,a) = 0:=by
      by_contra hh
      exact (hξ i).2.2.1 (Qaq _ hh) rfl
    simp [χ,hz]
  · intro s a
    exact ⟨Qbq ((hξ i).2.2.2.1 (s,a)).1 ((hξ (τ i)).2.2.2.1 (-s,a)).1,
      (Qdq ((hξ i).2.2.2.1 (s,a)).2 ((hξ (τ i)).2.2.2.1 (-s,a)).2
        ((hξ (τ i)).2.2.2.1 (-s,a)).1 zero_le_one).trans (by norm_num)⟩
  · intro C a s hs
    have hs' :=hsE i C a s hs
    have h1:=((hξ i).2.2.2.2 (s,a) hs').self_of_nhds
    have h2:=((hξ (τ i)).2.2.2.2 (-s,a) (hre i hs')).self_of_nhds
    change ξ i (s,a) = 1 at h1
    change ξ (τ i) (-s,a) = 1 at h2
    simp only [χ,h1,h2,QaZ]
  · intro i j hij
    exact (hξd hij).mono (hsub i) (hsub j)
  · intro i s a
    simp only [χ,hτ i,Qbz,QaT]
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
namespace aA
variable {ι: Type*} (F: aA ι)
def xJ (i: ι) (s: ℝ) : ℝ:=
  ∫ a,bA (Icc (F.l-F.R) (F.u+F.R))
    (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i a) s ∂Qaf
def jB (i: ι) : Qaa→ ℝ:=eA (F.xJ i)
lemma qG (i: ι) : Qac (F.xJ i) ∧
    Qaj (F.xJ i) :=by
  let w: ℝ × Qaa→ ℝ:=fun p=>bA (Icc (F.l-F.R) (F.u+F.R))
    (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i p.2) p.1
  have hb:=xB (F.nonzero i) F.bJ F.lB F.fC
  have hw:=lD (contDiff_const.mul F.lB)
    (F.continuous_lift i) (fun a=>(F.yB i a).trans Ioc_subset_Icc_self) F.bJ hb.1 hb.2
  have hc: Qac (F.xJ i) :=by
    have hh: Qac (uncurry (fun (s: ℝ) (a: Qaa) =>w (s,a))) :=hw.1
    change Qac (fun s=> ∫ a,w (s,a) ∂Qaf)
    simpa only [setIntegral_univ] using
      QcV (X:= ℝ) (Y:=Qaa)
        (μ:=Qaf) hh QbB
  refine ⟨hc, (hw.2.image QaA).of_isClosed_subset (Qbh _) ?_⟩
  apply Qbn ?_ (hw.2.image QaA).isClosed
  intro s hs
  by_contra hn
  have hz (a: Qaa) : w (s,a) = 0:=by
    by_contra hh
    exact hn ⟨(s,a),Qaq w hh,rfl⟩
  apply hs
  simp only [xJ,show ∀ a,bA (Icc (F.l-F.R) (F.u+F.R))
    (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i a) s= 0 from hz,integral_zero]
lemma wD (i: ι) (z: Qaa) : 0≤ F.jB i z:=
  mD (fun s=>integral_nonneg (fun _a=>oH
    (fun _=>Qaw _) s)) z
lemma sD (i: ι) : Qai (F.jB i) :=
  lG (F.qG i).1.measurable
lemma tD (i: ι) : Integrable (F.jB i) Qaf:=
  uA (F.qG i).1.measurable
    ((F.qG i).1.integrable_of_hasCompactSupport (F.qG i).2)
theorem dI (i: ι) :
    qA (fun u=>(F.periodic.lift u:Qaa)) (F.m i) (F.A i) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qau (F.jB i z)) :=by
  have hb:=xB (F.nonzero i) F.bJ F.lB F.fC
  have hs a: support (F.A₀ i a) ⊆ Ioo (F.l-F.R) (F.u+F.R) :=by
    intro x hx
    have hh:=F.yB i a hx
    constructor <;> linarith [F.bJ,hh.1,hh.2]
  have he:=zU (m:=F.m i) (c:=0) (v:=F.periodic.lift)
    (F.jA i) (F.continuous_lift i) (F.tC i)
    (fun a=>(F.yB i a).trans (by
      intro x hx; exact ⟨Qbd F.lo hx.1,hx.2.trans F.uo⟩)) hs
    F.cI.measurable F.lB (fun _ _=>rfl) Qbr Ioo_subset_Icc_self hb.1 hb.2
  change _= AddCircle.haarAddCircle.withDensity (fun z=>Qau
    (eA (fun s=> ∫ a,bA (Icc (F.l-F.R) (F.u+F.R))
      (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i a) s ∂Qaf) z))
  simpa only [Int.cast_zero,QaQ] using he
lemma tW (c: ℤ) (i: ι) :
    (F.carrier c).jB i=ᵐ[Qaf] F.jB i:=by
  have he: AddCircle.haarAddCircle.withDensity (fun z=>Qau ((F.carrier c).jB i z)) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qau (F.jB i z)) :=by
    rw [← (F.carrier c).dI i,← F.dI i]
    congr 1
    funext z
    obtain ⟨x,rfl⟩ :=QeL z
    exact F.mc c x
  have h:=(withDensity_eq_iff_of_sigmaFinite
    ((F.carrier c).sD i).ennreal_ofReal.aemeasurable
    (F.sD i).ennreal_ofReal.aemeasurable).mp he
  filter_upwards [h] with z hz
  have hh:=congrArg ENNReal.toReal hz
  simpa only [QbP ((F.carrier c).wD i z),
    QbP (F.wD i z)] using hh
lemma za (hmod: F.rD) (i: ι) :
    F.jB i= F.density i:=F.yb hmod i
end aA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
universe u
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
structure wB (V: ℝ→ ℝ) where
  c: ℕ
  ie: 0 < c
  Δ: ℕ→ ℝ
  H: ℕ→ Qaa→ Qaa
  J: Qaa→ ℝ
  J₀: ℝ→ ℝ
  de: ∀ x: ℝ,J (x:Qaa) = J₀ x
  kd: Qac J
  ub: ∀ n,0 < n→ |Δ n| ≤ (n:ℝ)⁻¹
  yc: Tendsto Δ atTop (𝓝 0)
  pF: ∀ n,Qac (H n)
  ed: ∀ n (x: ℝ),H n (x:Qaa) =
    ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+V t)+Δ n*x):Qaa)
  fD: ∀ n: ℕ,let σ:=fun a=>(((1+J a/n)/n:ℝ):Qaa)
    Smooth (kB (H n) σ) ∧ Smooth (kB (H n) σ).symm∧
      MeasurePreserving (kB (H n) σ) μ μ
  graph: ∀ n,0 < n→ ∀ x: Cover,
    kB (H n) (fun a=>(((1+J a/n)/n:ℝ):Qaa)) (project x) =
      project (oB (fun t=>(c:ℝ)+V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
    (kB (H n) (fun a=>(((1+J a/n)/n:ℝ):Qaa))).symm (project x) =
      project (oB (fun t=>(c:ℝ)+V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)
  ld: ∀ r: ℝ, ∀ K: Set Cover,Qaz K→ ∀ d: ℕ,
    QcO
      (fun (n: ℕ) x=>QaG ℝ d
        (oB (fun t=>(c:ℝ)+V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
      (fun x=>QaG ℝ d (fun y: Cover=> ![y 0+r*((c:ℝ)+V (y 1)),y 1,y 2]) x)
      atTop K
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
namespace wB
variable {V: ℝ→ ℝ} (g: wB V)
def nD (r: ℝ) (p: ℝ × ℝ) (x: Cover) : Cover:=
  oB (fun t=>(g.c:ℝ)+V t) g.J₀ r p x - ![r*(g.c:ℝ),0,0]
lemma pZ (r: ℝ) : g.nD r (0,0) =
    fun x: Cover=> ![x 0+r*V (x 1),x 1,x 2] :=by
  funext x
  rw [nD,oS]
  ext i
  fin_cases i <;> simp
  ring
lemma uX (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) g.J₀) (r: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: (ℝ × ℝ) × Cover=>g.nD r p.1 p.2) :=
  (vP (contDiff_const.add hV) hJ r).sub QaY
lemma rY (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) g.J₀)
    {A B: Cover→ Cover} (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) A)
    (hB: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) B)
    (r: ℝ) {K: Set Cover} (hK: Qaz K) (d: ℕ) :
    QcO
      (fun (n: ℕ) x=>QaG ℝ d
        (fun y=>B (g.nD r ((n:ℝ)⁻¹,g.Δ n) (A y))) x)
      (fun x=>QaG ℝ d
        (fun y=>B ![A y 0+r*V (A y 1),A y 1,A y 2]) x) atTop K:=by
  have hs:=hB.comp ((g.uX hV hJ r).comp
    (contDiff_fst.prodMk (hA.comp QcB)))
  have ht:=eJ hs (0,0) hK d
  have he (x: Cover) : g.nD r (0,0) (A x) =
      ![A x 0+r*V (A x 1),A x 1,A x 2] :=Qcs (g.pZ r) (A x)
  change QcO
    (fun a x=>QaG ℝ d (fun y=>B (g.nD r a (A y))) x)
    (fun x=>QaG ℝ d (fun y=>B (g.nD r (0,0) (A y))) x)
    (𝓝 (0,0)) K at ht
  simp only [he] at ht
  exact fun U hU=>(dH g.ub).eventually (ht U hU)
end wB
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
def qC (x: Cover) : dA:=oF (project x)
def zM (V: ℝ→ ℝ) (r: ℝ) (x: Cover) : Cover:=
  ![x 0+r*V (x 1),x 1,x 2]
def yI (h: ℝ→ ℝ) (x: Cover) : Cover:= ![x 1,x 2,x 0-h (x 1)]
def cG (h: ℝ→ ℝ) (x: Cover) : Cover:= ![x 2+h (x 0),x 0,x 1]
def aP (k: ℤ) (x: Cover) : Cover:= ![x 0+(k:ℝ),x 1,x 2]
lemma kb {h: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) h) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (yI h) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [yI] <;> fun_prop
lemma qZ {h: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) h) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (cG h) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [cG] <;> fun_prop
lemma zb (k: ℤ) : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (aP k) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [aP] <;> fun_prop
lemma uW (k: ℤ) (x: Cover) : qC (aP k x) = qC x:=by
  change (((x 0+(k:ℝ):ℝ):Qaa),(x 1:Qaa),(x 2:Qaa)) = _
  rw [QbS]
  have hz: ((k:ℝ):Qaa) = 0:=by
    rw [← QaN (k:ℝ),← QcR,Qdj,AddCircle.coe_period,smul_zero]
  rw [hz,Qcf]
  rfl
lemma bc {h: ℝ→ ℝ} {H: Qaa→ Qaa}
    (hH: ∀ x: ℝ,H (x:Qaa) = (h x:Qaa)) (x: Cover) :
    qC (yI h x) = aB H (qC x) :=by
  change ((x 1:Qaa),(x 2:Qaa),((x 0-h (x 1):ℝ):Qaa)) =
    ((x 1:Qaa),(x 2:Qaa),(x 0:Qaa)+(-H (x 1:Qaa)))
  rw [Qce,hH,Qcd]
lemma ia {h: ℝ→ ℝ} {H: Qaa→ Qaa}
    (hH: ∀ x: ℝ,H (x:Qaa) = (h x:Qaa)) (x: Cover) :
    qC (cG h x) = (aB H).symm (qC x) :=by
  change (((x 2+h (x 0):ℝ):Qaa),(x 0:Qaa),(x 1:Qaa)) =
    ((x 2:Qaa)-(-H (x 0:Qaa)),(x 0:Qaa),(x 1:Qaa))
  rw [QbS,hH,sub_neg_eq_add]
structure fB where
  kD: Equiv.Perm dA
  forward: Cover→ Cover
  backward: ℤ→ Cover→ Cover
  aN: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) forward
  pL: ∀ k,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (backward k)
  jO: ∀ x,qC (forward x) = kD (qC x)
  cN: ∀ k x,qC (backward k x) = kD.symm (qC x)
namespace fB
def ident: fB where
  kD:=Equiv.refl _
  forward:=id
  backward:=fun _=>id
  aN:=Qbm
  pL:=fun _=>Qbm
  jO:=fun _=>rfl
  cN:=fun _ _=>rfl
def mapLift (F: fB) (V: ℝ→ ℝ) (k: ℤ) : Cover→ Cover:=
  F.backward k ∘ zM V (k:ℝ) ∘ F.forward
end fB
namespace wB
variable {V: ℝ→ ℝ} (g: wB V)
def uH (n: ℕ) (x: ℝ) : ℝ:= ∫ t in 0..x, (n:ℝ)*((g.c:ℝ)+V t+g.Δ n)
lemma bW (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (n: ℕ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (g.uH n) :=
  oE (contDiff_const.mul ((contDiff_const.add hV).add QaY))
lemma mU (hV: Qac V) (n: ℕ) (x: ℝ) :
    g.H n (x:Qaa) = (g.uH n x:Qaa) :=by
  rw [g.ed,uH,Qcg,
    QdY (f:=fun t=>(g.c:ℝ)+V t) (g:=fun _=>g.Δ n) ((continuous_const.add hV: Qac (fun t=>(g.c:ℝ)+V t)).intervalIntegrable 0 x)
      (continuous_const.intervalIntegrable 0 x)]
  simp only [QeB,QaQ,QaK,QaT (g.Δ n) x]
lemma rZ (hV: Qac V) {n: ℕ} (hn: 0 < n) (r: ℝ) (x: Cover) :
    cG (g.uH n) (zM (fun a=>(1+g.J₀ a/n)/n) r
      (yI (g.uH n) x)) =
      oB (fun t=>(g.c:ℝ)+V t) g.J₀ r ((n:ℝ)⁻¹,g.Δ n) x:=by
  have hi:=mI (v:=fun t=>(g.c:ℝ)+V t) (J:=g.J₀) (continuous_const.add hV) hn (g.Δ n) r (x 1) (x 2)
  have he (a: ℝ) : (1+g.J₀ a/n)/n= (n:ℝ)⁻¹+(n:ℝ)⁻¹^2*g.J₀ a:=by
    simp only [div_eq_mul_inv]
    ring
  have hs: r*((n:ℝ)⁻¹+(n:ℝ)⁻¹^2*g.J₀ (x 2)) =
      r*(n:ℝ)⁻¹*(1+(n:ℝ)⁻¹*g.J₀ (x 2)) :=by ring
  ext i
  fin_cases i
  · dsimp [cG,yI,zM,oB,uH]
    rw [he]
    linarith [hi]
  · dsimp [cG,yI,zM,oB]
    rw [he,hs]
  · rfl
end wB
namespace fB
def next (F: fB) {V: ℝ→ ℝ} (g: wB V)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (n: ℕ) : fB where
  kD:=F.kD.trans (aB (g.H n))
  forward:=yI (g.uH n) ∘ F.forward
  backward:=fun k=>F.backward k ∘ aP (-k*(g.c:ℤ)) ∘ cG (g.uH n)
  aN:=(kb (g.bW hV n)).comp F.aN
  pL:=fun k=>(F.pL k).comp ((zb _).comp
    (qZ (g.bW hV n)))
  jO:=by
    intro x
    dsimp only [Qbs,QdX]
    rw [bc (g.mU hV.continuous n),F.jO]
  cN:=by
    intro k x
    dsimp only [Qbs,Equiv.symm_trans_apply]
    rw [F.cN,uW,ia (g.mU hV.continuous n)]
lemma gd (F: fB) {V: ℝ→ ℝ} (g: wB V)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) {n: ℕ} (hn: 0 < n) (k: ℤ) :
    (F.next g hV n).mapLift (fun a=>(1+g.J₀ a/n)/n) k=
      fun x=>F.backward k (g.nD (k:ℝ) ((n:ℝ)⁻¹,g.Δ n) (F.forward x)) :=by
  funext x
  change F.backward k (aP (-k*(g.c:ℤ))
    (cG (g.uH n) (zM _ (k:ℝ) (yI (g.uH n) (F.forward x))))) = _
  rw [g.rZ hV.continuous hn]
  congr 1
  ext i
  fin_cases i <;> simp [aP,wB.nD,Qcd]
end fB
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
def dB (f g: dA→ ℂ) : ℝ:=
  ∫ x, ‖f x-g x‖^2 ∂fA
lemma lC {f g: dA→ ℂ} (hf: Qac f) (hg: Qac g) :
    Integrable (fun x=> ‖f x-g x‖^2) fA:=
  ((hf.sub hg).norm.pow 2).integrable_of_hasCompactSupport (Qap _)
lemma ka {H: Qaa→ Qaa} (hH: Qai H)
    (f g: dA→ ℂ) :
    dB (f ∘ aB H) (g ∘ aB H) = dB f g:=
  yO hH (fun x=> ‖f x-g x‖^2)
lemma vX {f g h: dA→ ℂ}
    (hf: Qac f) (hg: Qac g) (hh: Qac h) :
    dB f h≤ 2*dB f g+2*dB g h:=by
  have hp x: ‖f x-h x‖^2≤ 2*‖f x-g x‖^2+2*‖g x-h x‖^2:=by
    have hn: ‖f x-h x‖^2≤ (‖f x-g x‖+‖g x-h x‖)^2:=by
      gcongr
      simpa only [Qcl] using dist_triangle (f x) (g x) (h x)
    nlinarith [Qaw (‖f x-g x‖-‖g x-h x‖)]
  unfold dB
  calc
    _≤ ∫ x,2*‖f x-g x‖^2+2*‖g x-h x‖^2 ∂fA:=
      integral_mono (lC hf hh)
        (((lC hf hg).const_mul 2).add ((lC hg hh).const_mul 2)) hp
    _= _:=by
      rw [integral_add ((lC hf hg).const_mul 2)
        ((lC hg hh).const_mul 2),integral_const_mul,integral_const_mul]
lemma lb {ι: Type*} [Qan ι] {f g: ι→ dA→ ℂ}
    (hf: ∀ i,Qac (f i)) (hg: ∀ i,Qac (g i)) :
    dB (fun x=> ∑ i,f i x) (fun x=> ∑ i,g i x) ≤
      (QaI ι:ℝ)*(∑ i,dB (f i) (g i)) :=by
  have he x: (∑ i,f i x)-(∑ i,g i x) = ∑ i, (f i x-g i x) :=
    (Qdb _ _).symm
  have hp x: ‖(∑ i,f i x)-(∑ i,g i x)‖^2≤
      (QaI ι:ℝ)*(∑ i, ‖f i x-g i x‖^2) :=by
    rw [he]
    calc
      _≤ (∑ i, ‖f i x-g i x‖)^2:=by
        gcongr
        exact norm_sum_le _ _
      _≤ _:=by simpa only [QdB] using
        (sq_sum_le_card_mul_sum_sq (s:=QbF) (f:=fun i=> ‖f i x-g i x‖))
  unfold dB
  calc
    _≤ ∫ x, (QaI ι:ℝ)*(∑ i, ‖f i x-g i x‖^2) ∂fA:=
      integral_mono
        (lC (QaE _ (fun i _=>hf i))
          (QaE _ (fun i _=>hg i)))
        ((integrable_finsetSum _ (fun i _=>lC (hf i) (hg i))).const_mul _) hp
    _= _:=by
      rw [integral_const_mul,integral_finsetSum _ (fun i _=>lC (hf i) (hg i))]
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open scoped BigOperators
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ComplexConjugate
namespace PkT
abbrev zA: Measure Qaa:=Qaf
end PkT
end
end
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace PkT
def dN {m: ℕ} (p: Fin m→ Qaa→ ℝ) (z: Qaa) : ℝ:=
  ∑ r,p r z
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma nE {f: Qaa→ ℝ} (hf: Qac f) :
    Integrable f zA:=
  hf.integrable_of_hasCompactSupport (Qap _)
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
 def mC {ι: Type*} {S: ι→ Finset ℤ}
    (G: aA (gA S)) (i: ι) (x: dA) : ℂ:=
  ∑ j: ↥(S i),kA (G.m ⟨i,j⟩) (G.A ⟨i,j⟩) x
 def wC {ι: Type*} {S: ι→ Finset ℤ}
    (G: aA (gA S)) (i: ι) (z: Qaa) : ℝ:=
  ∑ j: ↥(S i),G.density ⟨i,j⟩ z
lemma eI {ι: Type*} {S: ι→ Finset ℤ}
    (G: aA (gA S)) (i: ι) : Qac (wC G i) :=
  QaE _ (fun _ _=>G.pD _)
lemma rI {ι: Type*} {S: ι→ Finset ℤ}
    (G: aA (gA S)) (i: ι) : Qac (mC G i) :=by
  apply QaE
  intro j _
  exact eC (G.jA ⟨i,j⟩)
lemma cW {ι: Type*} {S: ι→ Finset ℤ}
    (F: aA ι) (G: aA (gA S))
    (ψ: Qaa→ ℝ) (χ: ι→ ℝ→ Qaa→ ℝ)
    (H: ℕ→ Qaa→ Qaa) (n: ℕ)
    (hm: ∀ i,G.m i= i.2.val)
    (hA: ∀ i,G.A i= tA ψ (χ i.1) (F.m i.1) H (F.A i.1) n i.2.val)
    (i: ι) :
    mC G i= sB (F.m i) (H n) (F.A i) (S i)
      (fun j=>χ i ((j:ℝ)/n)) ψ:=by
  funext x
  unfold mC
  simp_rw [hm,hA]
  exact Qeo (S i) (fun j=>
    kA j (tA ψ (χ i) (F.m i) H (F.A i) n j) x)
lemma vW {ι: Type*} [Qan ι]
    {p q: ι→ Qaa→ ℝ} (hp: ∀ i,Qac (p i)) (hq: ∀ i,Qac (q i)) :
    (∫ z, |(∑ i,p i z)-(∑ i,q i z)| ∂zA) ≤
      ∑ i, ∫ z, |p i z-q i z| ∂zA:=by
  have he z: (∑ i,p i z)-(∑ i,q i z) = ∑ i, (p i z-q i z) :=
    (Qdb (s:=QbF) (fun i=>p i z) (fun i=>q i z)).symm
  simp_rw [he]
  have hint (i: ι) : Integrable (fun z=> |p i z-q i z|) zA:=
    nE ((hp i).sub (hq i)).abs
  calc
    _≤ ∫ z, ∑ i, |p i z-q i z| ∂zA:=integral_mono
      (nE (QaE _ (fun i _=>(hp i).sub (hq i))).abs)
      (integrable_finsetSum _ (fun i _=>hint i))
      (fun z=>Qei _ _)
    _= _:=integral_finsetSum _ (fun i _=>hint i)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
universe u
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
universe u
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
 def rC {ι: Type*} {S: ι→ Finset ℤ}
    {T: gA S→ Finset ℤ}
    (K: aA (gA T)) (i: ι) (x: dA) : ℂ:=
  ∑ j: ↥(S i),mC K ⟨i,j⟩ x
 def qE {ι: Type*} {S: ι→ Finset ℤ}
    {T: gA S→ Finset ℤ}
    (K: aA (gA T)) (i: ι) (z: Qaa) : ℝ:=
  ∑ j: ↥(S i),wC K ⟨i,j⟩ z
lemma zS {ι: Type*} {S: ι→ Finset ℤ}
    {T: gA S→ Finset ℤ}
    (K: aA (gA T)) (i: ι) : Qac (rC K i) :=
  QaE _ (fun _ _=>rI K _)
lemma iS {ι: Type*} {S: ι→ Finset ℤ}
    {T: gA S→ Finset ℤ}
    (K: aA (gA T)) (i: ι) : Qac (qE K i) :=
  QaE _ (fun _ _=>eI K _)
lemma wW {ι: Type*} [Qan ι] (S: ι→ Finset ℤ)
    {τ: ℝ} (hτ: 0 < τ) :
    ∃ e: ℝ,0 < e∧ ∀ i: ι,
      (QaI ↥(S i):ℝ)*e < τ∧ (QaI ↥(S i):ℝ)^2*e < τ:=by
  classical
  let J: ℝ:=QaI (gA S)
  have hJ: 0≤ J:=Qbb _
  obtain ⟨e,he,heb⟩ :=exists_pos_mul_lt hτ (J^2+J+1)
  refine ⟨e,he,fun i=> ?_⟩
  have hcard: (QaI ↥(S i):ℝ) ≤ J:=by
    dsimp [J]
    exact_mod_cast (Fintype.card_le_of_injective (f:=fun j: ↥(S i) =>(⟨i,j⟩ : gA S))
      (fun _ _ h=>by simpa using h))
  have hcard0: (0:ℝ) ≤ QaI ↥(S i) :=Qbb _
  have hs: (QaI ↥(S i):ℝ)^2≤ J^2:=by gcongr
  constructor <;> nlinarith
lemma fU {ι: Type*} {S: ι→ Finset ℤ}
    {T: gA S→ Finset ℤ}
    (G: aA (gA S))
    (K: aA (gA T))
    {H: Qaa→ Qaa} (hH: Qac H)
    {e τ: ℝ} (i: ι)
    (he: ∀ j,dB (kA (G.m j) (G.A j)) (mC K j ∘ aB H) < e)
    (hτ: (QaI ↥(S i):ℝ)^2*e < τ) :
    dB (mC G i) (rC K i ∘ aB H) < τ:=by
  have hsum:=lb
    (fun j: ↥(S i) =>eC (m:=G.m ⟨i,j⟩) (G.jA ⟨i,j⟩))
    (fun j=>(rI K ⟨i,j⟩).comp (bD hH))
  change dB (mC G i) (rC K i ∘ aB H) ≤ _ at hsum
  have hb: (∑ j: ↥(S i),dB (kA (G.m ⟨i,j⟩) (G.A ⟨i,j⟩))
      (mC K ⟨i,j⟩ ∘ aB H)) ≤ (QaI ↥(S i):ℝ)*e:=by
    simpa only [Qdv,QdB,Qdw] using
      (Qcb (s:=QbF) (fun j _=>(he ⟨i,j⟩).le))
  apply hsum.trans_lt
  apply Qbd (QaF hb (Qbb _))
  simpa only [sq,QbU] using hτ
lemma eV {ι: Type*} {S: ι→ Finset ℤ}
    {T: gA S→ Finset ℤ}
    (K: aA (gA T))
    (q: gA S→ Qaa→ ℝ) (hq: ∀ j,Qac (q j))
    {e τ: ℝ} (i: ι)
    (he: ∀ j, (∫ z, |wC K j z-q j z| ∂zA) < e)
    (hτ: (QaI ↥(S i):ℝ)*e < τ) :
    (∫ z, |qE K i z-(∑ j: ↥(S i),q ⟨i,j⟩ z)| ∂zA) < τ:=by
  apply (vW (fun j: ↥(S i) =>eI K ⟨i,j⟩)
    (fun j=>hq ⟨i,j⟩)).trans_lt
  apply Qbd _ hτ
  simpa only [Qdv,QdB,Qdw] using
    (Qcb (s:=QbF) (fun j _=>(he ⟨i,j⟩).le))
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
universe u
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
variable {ι R: Type*} [Qan ι] [DecidableEq R]
def cJ (F: aA ι) (c: ι→ R) (r: R) (x: dA) : ℂ:=
  ∑ i,if c i= r then kA (F.m i) (F.A i) x else 0
def yJ (F: aA ι) (c: ι→ R) (r: R) (z: Qaa) : ℝ:=
  ∑ i,if c i= r then F.density i z else 0
lemma wX (F: aA ι) (c: ι→ R) (r: R) :
    Qac (cJ F c r) :=by
  apply QaE
  intro i _
  split_ifs <;> first | exact eC (F.jA i) | exact Qbv
lemma xW (F: aA ι) (c: ι→ R) (r: R) :
    Qac (yJ F c r) :=by
  apply QaE
  intro i _
  split_ifs <;> first | exact F.pD i | exact Qbv
lemma dc {S: ι→ Finset ℤ} {T: gA S→ Finset ℤ}
    (K: aA (gA T)) (c: ι→ R) (r: R) (x: dA) :
    cJ K (c ∘ QcH ∘ QcH) r x=
      ∑ i,if c i= r then rC K i x else 0:=by
  unfold cJ rC mC
  rw [QdV]
  rw [QdV]
  apply Qbg rfl
  intro i _
  by_cases h: c i= r
  · simp only [Qbs,h,QcI]
  · simp only [Qbs,h,Qde,Finset.sum_const_zero]
lemma ob {S: ι→ Finset ℤ} {T: gA S→ Finset ℤ}
    (K: aA (gA T)) (c: ι→ R) (r: R) (z: Qaa) :
    yJ K (c ∘ QcH ∘ QcH) r z=
      ∑ i,if c i= r then qE K i z else 0:=by
  unfold yJ qE wC
  rw [QdV]
  rw [QdV]
  apply Qbg rfl
  intro i _
  by_cases h: c i= r
  · simp only [Qbs,h,QcI]
  · simp only [Qbs,h,Qde,Finset.sum_const_zero]
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
structure xC (R: Type) where
  Index: Type
  finite: Qan Index
  vE: aA Index
  injective: Injective vE.m
  gX: vE.rD
  color: Index→ R
  scale: ℝ
  td: 0 < scale
instance {R: Type} (x: xC R) : Qan x.Index:=x.finite
namespace xC
variable {R: Type} [DecidableEq R] (C: xC R)
def density (r: R) : Qaa→ ℝ:=yJ C.vE C.color r
def vector (r: R) : dA→ ℂ:=cJ C.vE C.color r
lemma pD (r: R) : Qac (C.density r) :=
  xW C.vE C.color r
lemma mJ (r: R) : Qac (C.vector r) :=
  wX C.vE C.color r
end xC
end PkT
end
end
end OAI
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
namespace aA
variable {ι κ: Type*}
def reindex (F: aA ι) (r: κ→ ι) : aA κ where
  m:=F.m ∘ r
  nonzero:=fun i=>F.nonzero (r i)
  A:=F.A ∘ r
  A₀:=F.A₀ ∘ r
  o:=F.o
  l:=F.l
  u:=F.u
  R:=F.R
  lo:=F.lo
  uo:=F.uo
  lu:=F.lu
  bJ:=F.bJ
  tC:=fun i=>F.tC (r i)
  two:=fun i=>F.two (r i)
  continuous_lift:=fun i=>F.continuous_lift (r i)
  continuous_deriv:=fun i=>F.continuous_deriv (r i)
  vD:=fun i=>F.vD (r i)
  yB:=fun i=>F.yB (r i)
  jA:=fun i=>F.jA (r i)
  dC:=fun i=>F.dC (r i)
  V:=F.V
  periodic:=F.periodic
  lB:=F.lB
  fC:=F.fC
lemma ab (F: aA ι) {r: κ→ ι}
    {τ: ι→ ι} {σ: κ→ κ} (h: F.Reflection τ) (he: ∀ i,r (σ i)=τ (r i)) :
    (F.reindex r).Reflection σ:=by
  constructor
  · intro i; change F.m (r (σ i)) = -F.m (r i); rw [he,h.index]
  · intro i p; change F.A (r (σ i)) p= conj (F.A (r i) p); rw [he,h.bG]
  · intro i a x; change F.A₀ (r (σ i)) a x= conj (F.A₀ (r i) a x); rw [he,h.lift]
def append (F: aA ι) (G: aA κ) {δ: ℝ}
    (hδ: 0≤ δ) (hF: F.qD δ) (hG: G.qD δ) (_hV: G.V=F.V) :
    aA (ι ⊕ κ) :=by
  let l:=min F.l G.l
  let u:=max F.u G.u
  let R:=min (l-δ) (1-δ-u)/4
  have hl: δ < l:=lt_min hF.2.1 hG.2.1
  have hu: u < 1-δ:=max_lt hF.2.2.1 hG.2.2.1
  have hR: 0 < R:=by dsimp only [R]; positivity
  have hRl: 2*R < l-δ:=by
    have ha: min (l-δ) (1-δ-u) ≤ l-δ:=QcG _ _
    dsimp only [R]; linarith
  have hRu: 2*R < 1-δ-u:=by
    have ha: min (l-δ) (1-δ-u) ≤ 1-δ-u:=QcE _ _
    dsimp only [R]; linarith
  refine {
    m:=QbL F.m G.m
    nonzero:= ?_
    A:=QbL F.A G.A
    A₀:=QbL F.A₀ G.A₀
    o:=0
    l:=l
    u:=u
    R:=R
    lo:=hδ.trans hl.le
    uo:=by linarith
    lu:=(QcG _ _).trans (F.lu.trans (QaU _ _))
    bJ:=hR
    tC:= ?_
    two:= ?_
    continuous_lift:= ?_
    continuous_deriv:= ?_
    vD:= ?_
    yB:= ?_
    jA:= ?_
    dC:= ?_
    V:=F.V
    periodic:=F.periodic
    lB:=F.lB
    fC:= ?_ }
  · intro i; cases i with
    | inl i=>exact F.nonzero i
    | inr i=>exact G.nonzero i
  · intro i a x hx; cases i with
    | inl i=>exact F.tC i a x (by rwa [hF.1])
    | inr i=>exact G.tC i a x (by rwa [hG.1])
  · intro i; cases i with
    | inl i=>exact F.two i
    | inr i=>exact G.two i
  · intro i; cases i with
    | inl i=>exact F.continuous_lift i
    | inr i=>exact G.continuous_lift i
  · intro i; cases i with
    | inl i=>exact F.continuous_deriv i
    | inr i=>exact G.continuous_deriv i
  · intro i; cases i with
    | inl i=>exact F.vD i
    | inr i=>exact G.vD i
  · intro i a x hx; cases i with
    | inl i=>exact ⟨(QcG _ _).trans_lt (F.yB i a hx).1,
        (F.yB i a hx).2.trans (QaU _ _)⟩
    | inr i=>exact ⟨(QcE _ _).trans_lt (G.yB i a hx).1,
        (G.yB i a hx).2.trans (Qbc _ _)⟩
  · intro i; cases i with
    | inl i=>exact F.jA i
    | inr i=>exact G.jA i
  · intro i; cases i with
    | inl i=>exact F.dC i
    | inr i=>exact G.dC i
  · intro x hx
    exact hF.2.2.2 x ⟨by linarith [hx.1],by linarith [hx.2]⟩
lemma md (F: aA ι) (G: aA κ) {δ: ℝ}
    (hδ: 0≤ δ) (hF: F.qD δ) (hG: G.qD δ) (hV: G.V=F.V) :
    (F.append G hδ hF hG hV).qD δ:=
  ⟨rfl,lt_min hF.2.1 hG.2.1,max_lt hF.2.2.1 hG.2.2.1,hF.2.2.2⟩
lemma pb (F: aA ι) (G: aA κ) {δ: ℝ}
    (hδ: 0≤ δ) (hF: F.qD δ) (hG: G.qD δ) (hV: G.V=F.V)
    {τ: ι→ ι} {σ: κ→ κ} (hrF: F.Reflection τ) (hrG: G.Reflection σ) :
    (F.append G hδ hF hG hV).Reflection (Sum.map τ σ) :=by
  constructor
  · intro i; cases i with
    | inl i=>exact hrF.index i
    | inr i=>exact hrG.index i
  · intro i p; cases i with
    | inl i=>exact hrF.bG i p
    | inr i=>exact hrG.bG i p
  · intro i a x; cases i with
    | inl i=>exact hrF.lift i a x
    | inr i=>exact hrG.lift i a x
def yd [Qan ι] (F: aA ι) (s: κ→ Finset ι)
    (m: κ→ ℤ) (hm: ∀ i,m i ≠ 0) (c: κ→ ι→ ℂ) : aA κ where
  m:=m
  nonzero:=hm
  A:=fun i p=> ∑ j ∈ s i,c i j * F.A j p
  A₀:=fun i a x=> ∑ j ∈ s i,c i j * F.A₀ j a x
  o:=F.o
  l:=F.l
  u:=F.u
  R:=F.R
  lo:=F.lo
  uo:=F.uo
  lu:=F.lu
  bJ:=F.bJ
  tC:=fun i a x hx=>Qbg rfl (fun j _=>by rw [F.tC j a x hx])
  two:=fun i a=>QcA (fun j _=>contDiff_const.mul (F.two j a))
  continuous_lift:=fun i=>QaE _ (fun j _=>continuous_const.mul (F.continuous_lift j))
  continuous_deriv:=by
    intro i
    have hd (a: Qaa) (j: ι) : QcC ℝ (F.A₀ j a) :=
      (F.two j a).differentiable (by norm_num)
    have he: (fun p: Qaa × ℝ=>Qad (fun x=> ∑ j ∈ s i,c i j * F.A₀ j p.1 x) p.2) =
        fun p=> ∑ j ∈ s i,c i j * Qad (F.A₀ j p.1) p.2:=by
      funext p
      rw [deriv_fun_sum (fun j _=>(hd p.1 j).differentiableAt.const_mul _)]
      exact Qbg rfl (fun j _=>QcZ _ (hd p.1 j).differentiableAt)
    rw [he]
    exact QaE _ (fun j _=>continuous_const.mul (F.continuous_deriv j))
  vD:=fun i=>QcA (fun j _=>contDiff_const.mul (F.vD j))
  yB:=by
    intro i a x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    have hz: F.A₀ j a x= 0:=by by_contra hz; exact hn (F.yB j a hz)
    rw [hz,mul_zero]
  jA:=fun i=>QaE _ (fun j _=>continuous_const.mul (F.jA j))
  dC:=fun i=>QcA (fun j _=>contDiff_const.mul (F.dC j))
  V:=F.V
  periodic:=F.periodic
  lB:=F.lB
  fC:=F.fC
end aA
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators
namespace PkT
def mA (f g: dA→ ℂ) : ℝ:=Qat (dB f g)
lemma tR (f g: dA→ ℂ) : 0≤ mA f g:=QdK _
lemma la (f g: dA→ ℂ) {ε: ℝ} (hε: 0 < ε) :
    mA f g < ε ↔ dB f g < ε^2:=Real.sqrt_lt' hε
lemma qb (f g: dA→ ℂ) : mA f g=mA g f:=by
  simp only [mA,dB,norm_sub_rev]
lemma dW {α: Type*} [Qas α] {ν: Measure α} {f: α→ ℂ}
    (hf: MemLp f 2 ν) : ‖hf.toLp f‖^2=∫ x, ‖f x‖^2 ∂ν:=by
  calc
    _= inner ℝ (hf.toLp f) (hf.toLp f) :=(real_inner_self_eq_norm_sq _).symm
    _= ∫ x,inner ℝ (hf.toLp f x) (hf.toLp f x) ∂ν:=L2.inner_def _ _
    _= _:=by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx,real_inner_self_eq_norm_sq]
lemma sY {f g: dA→ ℂ}
    (hf: MemLp f 2 fA) (hg: MemLp g 2 fA) :
    dB f g=‖hf.toLp f-hg.toLp g‖^2:=by
  rw [← hf.toLp_sub hg,dW]
  rfl
lemma cC {f g: dA→ ℂ}
    (hf: MemLp f 2 fA) (hg: MemLp g 2 fA) :
    mA f g=‖hf.toLp f-hg.toLp g‖ :=by
  rw [mA,sY hf hg,QdJ (QaL _)]
lemma cH {f g h: dA→ ℂ}
    (hf: MemLp f 2 fA) (hg: MemLp g 2 fA) (hh: MemLp h 2 fA) :
    mA f h≤ mA f g+mA g h:=by
  rw [cC hf hh,cC hf hg,cC hg hh]
  simpa only [Qcl] using dist_triangle (hf.toLp f) (hg.toLp g) (hh.toLp h)
lemma uR {ι: Type*} [Qan ι] {f g: ι→ dA→ ℂ}
    (hf: ∀ i,MemLp (f i) 2 fA) (hg: ∀ i,MemLp (g i) 2 fA) :
    mA (fun x=> ∑ i,f i x) (fun x=> ∑ i,g i x) ≤ ∑ i,mA (f i) (g i) :=by
  classical
  have hsum (a: ι→ dA→ ℂ) (ha: ∀ i,MemLp (a i) 2 fA) :
      (memLp_finsetSum QbF (fun i _=>ha i)).toLp (fun x=> ∑ i,a i x) =
        ∑ i, (ha i).toLp (a i) :=by
    apply Lp.ext
    filter_upwards [(memLp_finsetSum QbF (fun i _=>ha i)).coeFn_toLp,
      Lp.coeFn_fun_finsetSum QbF (fun i=>(ha i).toLp (a i)),
      ae_all_iff.mpr (fun i=>(ha i).coeFn_toLp)] with x hx hy hz
    rw [hx,hy]
    exact Qbg rfl (fun i _=>(hz i).symm)
  rw [cC (memLp_finsetSum QbF (fun i _=>hf i))
    (memLp_finsetSum QbF (fun i _=>hg i)),hsum f hf,hsum g hg,← Qdb]
  simp_rw [cC (hf _) (hg _)]
  exact norm_sum_le QbF (fun i=>(hf i).toLp (f i)-(hg i).toLp (g i))
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma mR (ψ: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ) (a: Qaa) (x: ℝ) :
    pB ψ (fun s a=>χ (-s) a) (-m) H (fun p=>conj (A p)) s j a x=
      conj (pB ψ χ m H A (-s) (-j) a x) :=by
  simp only [pB,pC,rJ,
    QbO,QdA,fourier_neg]
def nQ {ι: Type*} (τ: ι→ ι) (S: ι→ Finset ℤ)
    (hs: ∀ i j,j ∈ S (τ i) ↔ -j ∈ S i) : gA S→ gA S:=
  fun i=> ⟨τ i.1,⟨-i.2.val,(hs i.1 (-i.2.val)).mpr (by simpa only [Qbz] using i.2.property)⟩⟩
lemma gV {ι: Type*} (F: aA ι)
    {τ: ι→ ι} (hr: F.Reflection τ)
    (ψ: Qaa→ ℝ) (ψ₀: ℝ→ ℝ) (χ: ι→ ℝ→ Qaa→ ℝ)
    (H: ℕ→ Qaa→ Qaa) (n: ℕ) (S: ι→ Finset ℤ)
    (hs: ∀ i j,j ∈ S (τ i) ↔ -j ∈ S i)
    (hχ: ∀ i s a,χ (τ i) s a= χ i (-s) a)
    (G: aA (gA S))
    (hGm: ∀ i,G.m i= i.2.val)
    (hGA: ∀ i,G.A i= tA ψ (χ i.1) (F.m i.1) H (F.A i.1) n i.2.val)
    (hGA₀: ∀ i,G.A₀ i= pB ψ₀ (χ i.1) (F.m i.1) (H n) (F.A i.1)
      ((i.2.val:ℝ)/n) i.2.val) :
    ∃ τG: gA S→ gA S,
      (∀ i, (τG i).1= τ i.1) ∧ G.Reflection τG:=by
  let τG:=nQ τ S hs
  have hχ' i: χ (τ i) = fun s a=>χ i (-s) a:=funext (fun s=>funext (hχ i s))
  have hA i: F.A (τ i) = fun p=>conj (F.A i p) :=funext (hr.bG i)
  refine ⟨τG,fun _=>rfl,⟨?_,?_,?_⟩⟩
  · intro i
    simp only [hGm,τG,nQ]
  · intro i p
    rw [hGA,hGA]
    change tA ψ (χ (τ i.1)) (F.m (τ i.1)) H (F.A (τ i.1)) n (-i.2.val) p= _
    rw [hχ',hr.index,hA,dV,Qbz]
  · intro i a x
    rw [hGA₀,hGA₀]
    change pB ψ₀ (χ (τ i.1)) (F.m (τ i.1)) (H n) (F.A (τ i.1))
      (((-i.2.val:ℤ):ℝ)/n) (-i.2.val) a x= _
    rw [hχ',hr.index,hA,mR]
    simp only [QbZ,neg_div,Qbz]
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
universe u
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
universe u
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
universe u
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
universe u
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
namespace xC
variable {R: Type} [DecidableEq R] (C: xC R)
def Reflection (τR: R→ R) : Prop:=
  ∃ τ: C.Index→ C.Index,C.vE.Reflection τ∧
    ∀ i,C.color (τ i) = τR (C.color i)
end xC
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
structure dD where
  size: ℕ
  sign: Fin size→ ℤ
  domain: Fin size→ Set Cover
  od: ∀ i,Qaz (domain i)
  order: Fin size→ ℕ
namespace dD
def kK (Q: dD) (ε: ℝ) (F: fB) (V: ℝ→ ℝ)
    (G: fB) (W: ℝ→ ℝ) : Prop:=
  ∀ i x,x ∈ Q.domain i→ dist
    (QaG ℝ (Q.order i) (G.mapLift W (Q.sign i)) x)
    (QaG ℝ (Q.order i) (F.mapLift V (Q.sign i)) x) ≤ ε
lemma kK.mono {Q: dD} {ε η: ℝ} {F G: fB} {V W: ℝ→ ℝ}
    (h: Q.kK ε F V G W) (he: ε≤ η) : Q.kK η F V G W:=
  fun i x hx=>(h i x hx).trans he
lemma kK.trans {Q: dD} {ε η: ℝ} {F G H: fB}
    {V W U: ℝ→ ℝ} (h: Q.kK ε F V G W) (h' : Q.kK η G W H U) :
    Q.kK (ε+η) F V H U:=by
  intro i x hx
  exact (dist_triangle _ _ _).trans (by linarith [h i x hx,h' i x hx])
lemma jc (Q: dD) (F: fB) {V: ℝ→ ℝ}
    (g: wB V) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) g.J₀) {ε: ℝ} (hε: 0 < ε) :
    ∀ᶠ n: ℕ in atTop,Q.kK ε F V (F.next g hV n) (fun a=>(1+g.J₀ a/n)/n) :=by
  have hj: ∀ᶠ n: ℕ in atTop, ∀ i: Fin Q.size, ∀ x ∈ Q.domain i,
      dist (QaG ℝ (Q.order i)
        (fun y=>F.backward (Q.sign i) (g.nD (Q.sign i:ℝ)
          ((n:ℝ)⁻¹,g.Δ n) (F.forward y))) x)
        (QaG ℝ (Q.order i) (F.mapLift V (Q.sign i)) x) < ε:=by
    apply eventually_all.2
    intro i
    simpa only [fB.mapLift,zM,Qbw,dist_comm] using
      (Metric.tendstoUniformlyOn_iff.1 (g.rY hV hJ F.aN
        (F.pL (Q.sign i)) (Q.sign i:ℝ) (Q.od i) (Q.order i))) ε hε
  filter_upwards [hj,eventually_gt_atTop 0] with n hn hnp
  intro i x hx
  rw [F.gd g hV hnp]
  exact (hn i x hx).le
end dD
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
theorem xX {ι: Type*} [Qan ι]
    (F: aA ι) {c: ℕ} (hc: 0 < c)
    (h0: ∀ x: ℝ, (c:ℝ)+F.V x ≠ 0)
    (χ: ι→ ℝ→ Qaa→ ℝ)
    (hχs: ∀ i,xA (χ i).uncurry)
    (hχc: ∀ i,Qaj (χ i).uncurry)
    (hχ0: ∀ i a,χ i 0 a= 0)
    (hχb: ∀ i s a,0≤ χ i s a∧ χ i s a≤ 1)
    (hχW: ∀ i (C: Set ℝ) a s,bA C
      (fun x=>(F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0→ χ i s a= 1)
    {ε κ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) :
    ∃ δ: ℝ, ∃ cE: zB δ, ∃ L: ℝ, ∃ g: wB F.V,
      0 < δ∧ δ < 1/8∧ δ < κ∧ 0 < L∧ g.c= c∧
      g.J= fH cE L 0∧ g.J₀= cB cE L 0∧
      ∃ S: ℕ→ ι→ Finset ℤ,
        (∀ n,0 < n→ ∀ i j,j ∈ S n i ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0) ∧
        ∀ᶠ n: ℕ in atTop,0 < n∧
          ∃ G: aA (gA (S n)),
            G.rD∧ G.V= (fun x=>(1+g.J₀ x/n)/n) ∧
            (∀ i,G.m i= i.2.val) ∧
            (∀ i,G.A i= tA (wA cE) (χ i.1)
              (F.m i.1) g.H (F.A i.1) n i.2.val) ∧
            (∀ i,G.A₀ i= pB cE.ψ (χ i.1) (F.m i.1) (g.H n)
              (F.A i.1) ((i.2.val:ℝ)/n) i.2.val) ∧
            G.qD δ∧
            ∀ i, (∫ x: dA, ‖kA (F.m i) (F.A i) x-
              mC G i (aB (g.H n) x)‖^2 ∂fA) < ε∧
              (∫ z, |wC G i z-F.jB i z| ∂zA) < ε:=by
  classical
  obtain ⟨B,hB,hAB⟩ :=F.ic
  have hden: 0 < 32*(B+1) :=by positivity
  obtain ⟨δ,hδ,hδall⟩ :=exists_between (lt_min
    (lt_min (by norm_num: (0:ℝ)<1/8) (QbJ hε hden)) hκ)
  have hδhi:=hδall.trans_le (QcG _ _)
  have hδκ:=hδall.trans_le (QcE _ _)
  have hδ' : δ < 1/8:=hδhi.trans_le (QcG _ _)
  have hδB: 8*δ*B < ε/4:=by
    have hh:=(lt_div_iff₀ hden).mp (hδhi.trans_le (QcE _ _))
    nlinarith
  let cE:=pd δ hδ hδ'
  let Fc:=F.carrier (c:ℤ)
  have hXc i: Qac (χ i).uncurry:=(hχs i).continuous
  have hXW i s a: bA (Icc (Fc.l-Fc.R) (Fc.u+Fc.R))
      (fun x=>(Fc.m i:ℝ)*Fc.V x) (Fc.A₀ i a) s ≠ 0→ χ i s a= 1:=by
    simpa only [Fc,aA.carrier,Qdc] using
      hχW i (Icc (F.l-F.R) (F.u+F.R)) a s
  have hzero i: 0 ∉ (fun x=>(Fc.m i:ℝ)*Fc.V x) '' Icc Fc.l Fc.u:=by
    rintro ⟨x,_hx,he⟩
    have hh: (F.m i:ℝ)*((c:ℝ)+F.V x) ≠ 0:=
      Qcj (by exact_mod_cast F.nonzero i) (h0 x)
    exact hh (by simpa only [Fc,aA.carrier,Qdc] using he)
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,_hC,hrest⟩ :=
    yM Fc.nonzero Fc.tC Fc.two Fc.continuous_lift
      Fc.continuous_deriv Fc.vD Fc.yB Fc.lo Fc.uo Fc.lu Fc.bJ
      Fc.periodic Fc.lB Fc.fC hzero Fc.jA Fc.dC
      (B:=fun _=>B) (fun _=>hB) hAB cE hδ hδ' hχs hXc hχc hχ0 hχb hXW
  have hsmall: 0 < ε/4:=by positivity
  have hCT i: ∀ᶠ L: ℝ in atTop,C i/L < ε/4:=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (Qdr hsmall)
  obtain ⟨L,hL,hCL⟩ :=((eventually_gt_atTop (0:ℝ)).and ((Filter.eventually_all).mpr hCT)).exists
  obtain ⟨hgeo,hgraph,hlimit,S,hSN,_hST,hTE,hgood⟩ :=hrest L hL 0
  let g: wB F.V:= {
    c:=c,ie:=hc, Δ:= Δ,H:=H,
    J:=fH cE L 0,J₀:=cB cE L 0,
    de:=fun _=>rfl,kd:=wH cE L 0,
    ub:=hΔ,yc:=hΔt,pF:=hHc,
    ed:=by simpa only [Fc,aA.carrier,Qdc] using hHe,
    fD:=hgeo,
    graph:=by simpa only [Fc,aA.carrier,Qdc] using hgraph,
    ld:=by simpa only [Fc,aA.carrier,Qdc] using hlimit }
  refine ⟨δ,cE,L,g,hδ,hδ',hδκ,hL,rfl,rfl,rfl,S,hTE,?_⟩
  filter_upwards [hgood (ε/4) hsmall] with n hn
  have hn0:=hn.1
  let Hl (n: ℕ) (x: ℝ) :=(n:ℝ)*((∫ t in 0..x,Fc.V t)+Δ n*x)
  have hHl n: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n) :=
    contDiff_const.mul ((oE Fc.lB).add (contDiff_const.mul Qbm))
  have hJs:=fE cE L 0
  have hJd x (hx: x ∈ Ioo δ (1-δ)) : 0 < Qad (cB cE L 0) x:=by
    rw [fN cE hδ L 0 hx]
    exact hL
  obtain ⟨G,hGm,hGA,hGA₀,hGV,hGo,hGl,hGu,hGmod⟩ :=sX
    F.m F.A H Hl χ (S n) (hSN n hn0) F.jA F.dC
    hχs hXc hHc hHl hHe cE hδ hδ' (eH cE L 0) hJs hJd hn0
  have heψ: ∀ x ∈ Ioc (0:ℝ) (0+1),wA cE (x:Qaa) = cE.ψ x:=by
    intro x hx
    rw [oI]
    exact sF ((Qaq cE.ψ).trans
      (cE.cK.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
  have hsψ: Qak cE.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) :=by
    intro x hx
    have hh:=cE.cK hx
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  have hJinj: InjOn (cB cE L 0) (Ioo δ (1-δ)) :=by
    intro x hx y hy he
    rw [tF cE hδ L 0 ⟨hx.1.le,hx.2.le⟩,
      tF cE hδ L 0 ⟨hy.1.le,hy.2.le⟩] at he
    nlinarith
  have hGden (i: gA (S n)) : G.density i=
      rA (Ioo δ (1-δ)) (cB cE L 0) (wA cE)
        (χ i.1) (F.m i.1) H (F.A i.1) {i.2.val} n:=by
    apply tO G hGmod i (hGm i) (hGA i) ?_
      (wH cE L 0) hJs (fun _ _=>rfl) Qbr hJinj
      (fun x hx=>(hJd x hx).ne') (nC cE) cE.zI cE.tG
      heψ hsψ (hXc i.1) (hχs i.1) hHc hHl hHe (F.jA i.1)
      (F.dC i.1) hn0
    intro a
    obtain ⟨x,rfl⟩ :=QeL a
    change (G.V x:Qaa) = _
    rw [hGV]
    rfl
  have hgroup i: rA (Ioo δ (1-δ)) (cB cE L 0)
      (wA cE) (χ i) (F.m i) H (F.A i) (S n i) n= wC G i:=by
    have hh:=qI (m:=F.m i) hJs Qbr hJinj
      (fun x hx=>(hJd x hx).ne') cE.zI cE.tG heψ hsψ (hχs i)
      hHl hHe (F.dC i) hn0 (hSN n hn0 i) (fun _=>True)
    simp only [Finset.filter_true,QcI] at hh
    rw [hh]
    unfold wC
    simp_rw [hGden]
  refine ⟨hn0,G,hGmod,hGV,hGm,hGA,hGA₀,⟨hGo,hGl,hGu,?_⟩,?_⟩
  · intro x hx
    rw [hGV]
    exact iM hn0 (hJd x hx)
  · intro i
    have hh:=hn.2 i
    dsimp only at hh
    rw [show Fc.m= F.m from rfl,show Fc.A= F.A from rfl] at hh
    have hv:=cW F G (wA cE) χ H n hGm hGA i
    have hde: (∫ z, |wC G i z-Fc.jB i z| ∂zA) =
        ∫ z, |wC G i z-F.jB i z| ∂zA:=by
      apply integral_congr_ae
      filter_upwards [F.tW (c:ℤ) i] with z hz
      rw [hz]
    change _∧ (∫ z, |wC G i z-F.jB i z| ∂zA) < ε
    rw [← hv] at hh
    refine ⟨hh.1.trans (by linarith),?_⟩
    have hds: (∫ z, |wC G i z-Fc.jB i z| ∂zA) < C i/L+4*δ*B+ε/4:=by
      change (∫ z, |wC G i z-eA (fun s=> ∫ a,
        bA (Icc (Fc.l-Fc.R) (Fc.u+Fc.R)) (fun x=>(Fc.m i:ℝ)*Fc.V x)
          (Fc.A₀ i a) s ∂Qaf) z| ∂zA) < _
      rw [← hgroup]
      exact hh.2.1
    rw [hde] at hds
    exact hds.trans (by linarith [hCL i])
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
structure qF {ι: Type*} (F: aA ι) where
  δ: ℝ
  cE: zB δ
  L: ℝ
  je: 0 < δ
  ee: δ < 1/8
  oe: 0 < L
  fD: wB F.V
  ke: fD.J₀= cB cE L 0
  n: ℕ
  positive: 0 < n
  χ: ι→ ℝ→ Qaa→ ℝ
  S: ι→ Finset ℤ
  indices: ∀ i j,j ∈ S i ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0
  final: aA (gA S)
  gX: final.rD
  speed: final.V= (fun x=>(1+fD.J₀ x/n)/n)
  mode: ∀ i,final.m i= i.2.val
  bG: ∀ i,final.A i= tA (wA cE) (χ i.1)
    (F.m i.1) fD.H (F.A i.1) n i.2.val
  lift: ∀ i,final.A₀ i= pB cE.ψ (χ i.1) (F.m i.1) (fD.H n)
    (F.A i.1) ((i.2.val:ℝ)/n) i.2.val
  good: final.qD δ
namespace qF
variable {ι: Type*} {F: aA ι} (s: qF F)
def kD: Equiv.Perm dA:=aB (s.fD.H s.n)
def bP (frame: fB) : fB:=
  frame.next s.fD F.lB s.n
lemma nonzero (i: ι) (j: ℤ) (hj: j ∈ s.S i) : j ≠ 0:=by
  simpa only [s.mode] using s.final.nonzero ⟨i,⟨j,hj⟩⟩
lemma reflection {τ: ι→ ι} (hr: F.Reflection τ) (hτ: Involutive τ)
    (hχ: ∀ i x a,s.χ (τ i) x a= s.χ i (-x) a) :
    ∃ τG: gA s.S→ gA s.S,
      (∀ i, (τG i).1= τ i.1) ∧ Involutive τG∧ s.final.Reflection τG:=by
  have hs (i: ι) (j: ℤ) : j ∈ s.S (τ i) ↔ -j ∈ s.S i:=by
    rw [s.indices,s.indices]
    simp only [hχ,QbZ,neg_div]
  obtain ⟨τG,hparent,hrG⟩ :=gV F hr (wA s.cE)
    s.cE.ψ s.χ s.fD.H s.n s.S hs hχ s.final s.mode s.bG s.lift
  refine ⟨τG,hparent,?_,hrG⟩
  intro i
  have h₁: (τG (τG i)).1= i.1:=by rw [hparent,hparent,hτ]
  have h₂: (τG (τG i)).2.val= i.2.val:=by
    rw [← s.mode,hrG.index,hrG.index,Qbz,s.mode]
  have hext (a b: gA s.S) (hp: a.1= b.1) (hm: a.2.val= b.2.val) : a= b:=by
    rcases a with ⟨a,ja⟩
    rcases b with ⟨b,jb⟩
    dsimp only at hp hm
    subst b
    exact congrArg (Sigma.mk a) (QbK hm)
  exact hext _ _ h₁ h₂
end qF
theorem qL {ι: Type*} [Qan ι]
    (F: aA ι) {c: ℕ} (hc: 0 < c)
    (h0: ∀ x: ℝ, (c:ℝ)+F.V x ≠ 0)
    (χ: ι→ ℝ→ Qaa→ ℝ)
    (hχs: ∀ i,xA (χ i).uncurry)
    (hχc: ∀ i,Qaj (χ i).uncurry)
    (hχ0: ∀ i a,χ i 0 a= 0)
    (hχb: ∀ i x a,0≤ χ i x a∧ χ i x a≤ 1)
    (hχW: ∀ i (C: Set ℝ) a x,bA C
      (fun t=>(F.m i:ℝ)*((c:ℝ)+F.V t)) (F.A₀ i a) x ≠ 0→ χ i x a= 1)
    (Q: dD) (frame: fB)
    {ε κ ζ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) (hζ: 0 < ζ) :
    ∃ s: qF F,s.χ= χ∧ s.fD.c= c∧ s.δ < κ∧
      Q.kK ζ frame F.V (s.bP frame) s.final.V∧
      ∀ i, (∫ x: dA, ‖kA (F.m i) (F.A i) x-
        mC s.final i (s.kD x)‖^2 ∂fA) < ε∧
        (∫ z, |wC s.final i z-F.jB i z| ∂zA) < ε:=by
  classical
  obtain ⟨δ,cE,L,g,hδ,hδ',hδκ,hL,hgc,_hgJ,hgJ₀,S,hS,hgood⟩ :=
    xX F hc h0 χ hχs hχc hχ0 hχb hχW hε hκ
  have hJs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) g.J₀:=by
    rw [hgJ₀]
    exact fE cE L 0
  obtain ⟨n,hn,hjet⟩ :=(hgood.and (Q.jc frame g F.lB hJs hζ)).exists
  obtain ⟨hnp,G,hGmod,hGV,hGm,hGA,hGA₀,hGgood,herr⟩ :=hn
  let s: qF F:= ⟨δ,cE,L,hδ,hδ',hL,g,hgJ₀,n,hnp,χ,S n,hS n hnp,
    G,hGmod,hGV,hGm,hGA,hGA₀,hGgood⟩
  refine ⟨s,rfl,hgc,hδκ,?_,herr⟩
  change Q.kK ζ frame F.V (frame.next g F.lB n) G.V
  rw [hGV]
  exact hjet
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
namespace PkT
def jE {X: Type*} (F: X→ ℂ) (x: X) : ℝ≥0∞ :=
  Qau (‖F x‖ ^ 2)
lemma sI {X: Type*} [Qas X] {F: X→ ℂ}
    (hF: Qai F) : Qai (jE F) :=
  (hF.norm.pow_const 2).ennreal_ofReal
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal
namespace PkT
lemma xF {A: Qaa × Qaa→ ℂ}
    (hA: MemLp A 2 pA) (m: ℤ) : MemLp (kA m A) 2 fA:=by
  have hbase: MemLp (fun x: dA=>A x.2) 2 fA:=
    hA.comp_measurePreserving measurePreserving_snd
  apply hbase.congr_norm
  · exact hbase.aestronglyMeasurable.mul
      (((Qal m).continuous.comp QaA).aestronglyMeasurable)
  · filter_upwards [] with x
    simp only [kA,QaC,QdE,QbY,QaN]
lemma yW {A B: Qaa × Qaa→ ℂ}
    (hA: MemLp A 2 pA) (hB: MemLp B 2 pA) (m k: ℤ) :
    (∫ x: dA,Qay ℂ (kA m A x)*kA k B x ∂fA) =
      if m= k then ∫ ua,Qay ℂ (A ua)*B ua ∂pA else 0:=by
  have hi: Integrable (fun x: dA=>
      Qay ℂ (kA m A x)*kA k B x) fA:=
    (xF hA m).star.integrable_mul (xF hB k)
  rw [MeasureTheory.integral_prod_symm _ hi]
  have he (ua: Qaa × Qaa) :
      (∫ θ: Qaa,Qay ℂ (kA m A (θ,ua))*kA k B (θ,ua)
        ∂Qaf) =
      (Qay ℂ (A ua)*B ua)*(if m= k then 1 else 0) :=by
    simp only [kA,QbO]
    have hr (θ: Qaa) :
        Qay ℂ (A ua)*Qay ℂ (Qal m θ)*(B ua*Qal k θ) =
        (Qay ℂ (A ua)*B ua)*(Qay ℂ (Qal m θ)*Qal k θ) :=by ring
    simp_rw [hr]
    rw [integral_const_mul,nJ]
  simp_rw [he]
  split_ifs <;> simp
def kE (o: ℝ) (z: Qaa) : ℝ:=
  ((QdT 1 o) z).1
lemma sZ (o: ℝ) : Qai (kE o) :=
  measurable_subtype_coe.comp (QdT 1 o).measurable
lemma zc {o x: ℝ} (hx: x ∈ Ioc o (o+1)) :
    kE o (x: Qaa) = x:=by
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hx)
lemma gU (o: ℝ) (z: Qaa) :
    (kE o z: Qaa) = z:=by
  exact AddCircle.coe_equivIoc (p:=1) (a:=o) (y:=z)
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace PkT
section FinitePacket
variable {ι: Type*} [Qan ι] [Qas ι] [QeM ι]
abbrev rE: Measure (ι × (Qaa × Qaa)) :=
  Measure.count.prod pA
def cA (m: ι→ ℤ) (A: ι→ Qaa × Qaa→ ℂ)
    (x: dA) : ℂ:= ∑ i,kA (m i) (A i) x
def lK (φ: Qaa→ Qaa) (m: ι→ ℤ)
    (x: ι × (Qaa × Qaa)) : Qaa:=m x.1 • φ x.2.1
lemma kI {φ: Qaa→ Qaa} (hφ: Qai φ)
    (m: ι→ ℤ) : Qai (lK φ m) :=
  QdC (fun i=>(hφ.comp QaV).const_smul (m i))
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma yA {m: ι→ ℤ} {A: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,MemLp (A i) 2 pA) : MemLp (cA m A) 2 fA:=by
  exact memLp_finsetSum _ (fun i _=>xF (hA i) (m i))
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma yX (m: ι→ ℤ) (A B: ι→ Qaa × Qaa→ ℂ) :
    cA m (fun i x=>A i x-B i x) =
      fun x=>cA m A x-cA m B x:=by
  funext x
  simp only [cA,kA,sub_mul,Qdb]
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma bb {m: ι→ ℤ} (hm: Injective m)
    {A B: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,MemLp (A i) 2 pA) (hB: ∀ i,MemLp (B i) 2 pA) :
    (∫ x,conj (cA m A x)*cA m B x ∂fA) =
      ∑ i, ∫ x,conj (A i x)*B i x ∂pA:=by
  classical
  have hi i j: Integrable (fun x=>conj (kA (m i) (A i) x)*kA (m j) (B j) x) fA:=
    (xF (hA i) (m i)).star.integrable_mul (xF (hB j) (m j))
  simp only [cA,map_sum,Qcr,QcJ]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hi j i))]
  simp_rw [integral_finsetSum _ (fun j _=>hi j _),yW (hA _) (hB _)]
  simp only [hm.eq_iff]
  simp
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma ma {m: ι→ ℤ} (hm: Injective m)
    {A: ι→ Qaa × Qaa→ ℂ} (hA: ∀ i,MemLp (A i) 2 pA) :
    (∫ x, ‖cA m A x‖^2 ∂fA) =
      ∑ i, ∫ x, ‖A i x‖^2 ∂pA:=by
  have hh:=bb hm hA hA
  simp only [eY,integral_complex_ofReal,← Complex.ofReal_sum] at hh
  exact Complex.ofReal_injective hh
lemma kJ {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 pA) :
    Integrable (fun x: ι × (Qaa × Qaa) => ‖A x.1 x.2‖^2) rE:=by
  refine (integrable_prod_iff ?_).2 ⟨?_,?_⟩
  · exact ((QdC hAm).norm.pow_const 2).aestronglyMeasurable
  · exact Eventually.of_forall (fun i=>(hA i).integrable_norm_pow (by norm_num))
  · exact Integrable.of_finite
lemma aT {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 pA) :
    (∫ x: ι × (Qaa × Qaa), ‖A x.1 x.2‖^2 ∂rE) =
      ∑ i, ∫ x, ‖A i x‖^2 ∂pA:=by
  rw [integral_prod _ (kJ hAm hA),integral_count]
lemma sE {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 pA) :
    MemLp (fun x: ι × (Qaa × Qaa) =>A x.1 x.2) 2 rE:=by
  exact (memLp_two_iff_integrable_sq_norm
    (QdC hAm).aestronglyMeasurable).2
      (kJ hAm hA)
end FinitePacket
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace PkT
lemma oQ {f g: dA→ ℂ}
    (hf: MemLp f 2 fA) (hg: MemLp g 2 fA) :
    mA f g= (eLpNorm (fun x=>f x-g x) 2 fA).toReal:=by
  rw [cC hf hg,← hf.toLp_sub hg,Lp.norm_toLp]
  rfl
lemma oc (m: ℤ) {A: Qaa × Qaa→ ℂ}
    (hA: AEStronglyMeasurable A pA) :
    eLpNorm (kA m A) 2 fA= eLpNorm A 2 pA:=by
  have hn (x: dA) : ‖kA m A x‖ = ‖A x.2‖ :=by
    simp only [kA,QaC,QdE,QbY,QaN]
  have hbase: AEStronglyMeasurable (fun point: dA=>A point.2) fA:=
    hA.comp_measurePreserving measurePreserving_snd
  have hpacket: AEStronglyMeasurable (kA m A) fA:=
    hbase.mul (((Qal m).continuous.comp QaA).aestronglyMeasurable)
  refine (eLpNorm_congr_norm_ae (Qbe hn)).trans ?_
  exact eLpNorm_comp_measurePreserving hA measurePreserving_snd
lemma na {A B: Qaa × Qaa→ ℂ}
    (hA: MemLp A 2 pA) (hB: MemLp B 2 pA) (m: ℤ) :
    mA (kA m A) (kA m B) = (eLpNorm (fun x=>A x-B x) 2 pA).toReal:=by
  rw [oQ (xF hA m) (xF hB m)]
  have he: (fun x=>kA m A x-kA m B x) = kA m (fun x=>A x-B x) :=by
    funext x; simp only [kA,sub_mul]
  rw [he]
  exact congrArg ENNReal.toReal
    (oc m (hA.aestronglyMeasurable.sub hB.aestronglyMeasurable))
lemma zX {A B: Qaa × Qaa→ ℂ}
    (hA: MemLp A 2 pA) (hB: MemLp B 2 pA) (m: ℤ) {ε: ℝ}
    (hε: 0 < ε) (hAB: eLpNorm (fun x=>A x-B x) 2 pA < Qau ε) :
    mA (kA m A) (kA m B) < ε:=by
  rw [na hA hB]
  exact (ENNReal.toReal_lt_toReal (hA.sub hB).eLpNorm_ne_top ENNReal.ofReal_ne_top).2 hAB |>.trans_eq
    (QbP hε.le)
lemma oa {f g h j: dA→ ℂ}
    (hf: MemLp f 2 fA) (hg: MemLp g 2 fA)
    (hh: MemLp h 2 fA) (hj: MemLp j 2 fA) :
    mA (fun x=>f x+h x) (fun x=>g x+j x) ≤ mA f g+mA h j:=by
  change mA (f+h) (g+j) ≤ _
  rw [cC (hf.add hh) (hg.add hj),hf.toLp_add hh,hg.toLp_add hj]
  rw [show hf.toLp f+hh.toLp h-(hg.toLp g+hj.toLp j) =
    (hf.toLp f-hg.toLp g)+(hh.toLp h-hj.toLp j) by abel]
  simpa only [cC hf hg,cC hh hj] using
    Qdp (hf.toLp f-hg.toLp g) (hh.toLp h-hj.toLp j)
lemma gO {ι: Type*} [Qan ι]
    {m: ι→ ℤ} {A B: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,MemLp (A i) 2 pA) (hB: ∀ i,MemLp (B i) 2 pA)
    {ε: ℝ} (hε: 0 < ε)
    (hAB: ∀ i,eLpNorm (fun x=>A i x-B i x) 2 pA <
      Qau (ε/(QaI ι+1))) :
    mA (cA m A) (cA m B) < ε:=by
  have hc: (0:ℝ) < QaI ι+1:=by positivity
  have he: 0 < ε/(QaI ι+1) :=QbJ hε hc
  calc
    _≤ ∑ i,mA (kA (m i) (A i)) (kA (m i) (B i)) :=
      uR (fun i=>xF (hA i) _) (fun i=>xF (hB i) _)
    _≤ ∑ _i: ι,ε/(QaI ι+1) :=Qcb
      (fun i _=>(zX (hA i) (hB i) (m i) he (hAB i)).le)
    _ < ε:=by
      simp only [Qdv,QdB,Qdw]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hc).2
      nlinarith
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma vL {ι: Type*} [Qan ι]
    {p q: ι→ Qaa→ ℝ} (hp: ∀ i,Integrable (p i) zA)
    (hq: ∀ i,Integrable (q i) zA) :
    (∫ z, |(∑ i,p i z)-(∑ i,q i z)| ∂zA) ≤
      ∑ i, ∫ z, |p i z-q i z| ∂zA:=by
  simp_rw [← Qdb]
  calc
    _≤ ∫ z, ∑ i, |p i z-q i z| ∂zA:=integral_mono
      ((integrable_finsetSum _ (fun i _=>(hp i).sub (hq i))).abs)
      (integrable_finsetSum _ (fun i _=>((hp i).sub (hq i)).abs))
      (fun z=>Qei _ _)
    _= _:=integral_finsetSum _ (fun i _=>((hp i).sub (hq i)).abs)
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate
namespace PkT
namespace aA
variable {ι: Type*} [Qan ι] (F: aA ι)
abbrev kM:= ↥(Finset.univ.image F.m)
def pc {τ: ι→ ι} (hr: F.Reflection τ) : F.kM→ F.kM:=
  fun k=> ⟨-k.val,by
    obtain ⟨i,_,hi⟩ :=Finset.mem_image.mp k.property
    exact Finset.mem_image.mpr ⟨τ i,Qdd _,by rw [hr.index,hi]⟩⟩
def zJ (b: ι→ ℂ) : aA F.kM:=
  F.yd (fun _=>QbF) Subtype.val
    (fun k=>by obtain ⟨i,_,hi⟩ :=Finset.mem_image.mp k.property; rw [← hi]; exact F.nonzero i)
    (fun k i=>if F.m i=k.val then b i else 0)
lemma jd (b: ι→ ℂ) {δ: ℝ} (hg: F.qD δ) :
    (F.zJ b).qD δ:=hg
lemma rb (b: ι→ ℂ) : Injective (F.zJ b).m:=Subtype.val_injective
lemma tY (b: ι→ ℂ) :
    cA (F.zJ b).m (F.zJ b).A=
      fun x=> ∑ i,b i*kA (F.m i) (F.A i) x:=by
  classical
  funext x
  change (∑ k: F.kM, (∑ i, (if F.m i=k.val then b i else 0)*F.A i x.2)*Qal k.val x.1) = _
  simp_rw [Qcr]
  rw [QdD]
  apply Qbg rfl
  intro i _
  let k: F.kM:= ⟨F.m i,Finset.mem_image.mpr ⟨i,Qdd _,rfl⟩⟩
  rw [Qcc k]
  · simp only [k,QcI,kA,QbU]
  · intro l _ hli
    have hn: F.m i ≠ l.val:=by intro h; exact hli (QbK h.symm)
    simp only [hn,Qde,zero_mul]
  · exact fun h=>(h (Qdd _)).elim
lemma bT {τ: ι→ ι} (hτ: Involutive τ) (hr: F.Reflection τ)
    {b: ι→ ℂ} (hb: ∀ i,b (τ i)=conj (b i)) :
    (F.zJ b).Reflection (F.pc hr) :=by
  classical
  have hs (C: ι→ ℂ) (hC: ∀ i,C (τ i)=conj (C i)) (k: F.kM) :
      (∑ i, (if F.m i= -k.val then b i else 0)*C i) =
        conj (∑ i, (if F.m i=k.val then b i else 0)*C i) :=by
    rw [← Equiv.sum_comp (hτ.toPerm τ) (fun i=>(if F.m i= -k.val then b i else 0)*C i)]
    simp only [Function.Involutive.coe_toPerm,hr.index,neg_inj,hb,hC,map_sum,QbO,apply_ite,map_zero]
  constructor
  · intro k; rfl
  · intro k p
    exact hs (fun i=>F.A i p) (fun i=>hr.bG i p) k
  · intro k a x
    exact hs (fun i=>F.A₀ i a x) (fun i=>hr.lift i a x) k
end aA
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace PkT
section FinitePacket
variable {ι: Type*} [Qan ι] [Qas ι] [QeM ι]
def zC (φ: Qaa→ Qaa) (m: ι→ ℤ)
    (A: ι→ Qaa × Qaa→ ℂ) : Measure Qaa:=
  (rE.withDensity (jE (fun x=>A x.1 x.2))).map
    (lK φ m)
lemma kH {φ: Qaa→ Qaa}
    (hφ: Qai φ) (m: ι→ ℤ) {A: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,Qai (A i)) :
    zC φ m A= ∑ i,qA φ (m i) (A i) :=by
  classical
  ext s hs
  have hz:=kI hφ m
  have hAm: Qai (fun x: ι × (Qaa × Qaa) =>A x.1 x.2) :=
    QdC hA
  have he:=sI hAm
  rw [zC,Measure.map_apply hz hs,withDensity_apply _ (hz hs),
    ← lintegral_indicator (hz hs)]
  rw [lintegral_prod _ (he.indicator (hz hs)).aemeasurable,lintegral_count,tsum_fintype,
    Measure.finsetSum_apply]
  apply Qbg rfl
  intro i _
  have hzi: Qai (fun ua: Qaa × Qaa=>m i • φ ua.1) :=
    (hφ.comp QaV).const_smul (m i)
  rw [qA,Measure.map_apply hzi hs,withDensity_apply _ (hzi hs),
    ← lintegral_indicator (hzi hs)]
  apply lintegral_congr
  intro ua
  simp only [indicator_apply,mem_preimage,lK,jE]
lemma pQ {m: ι→ ℤ} (hm: Injective m)
    {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 pA) :
    (∫ x: ι × (Qaa × Qaa), ‖A x.1 x.2‖^2 ∂rE) =
      ∫ x, ‖cA m A x‖^2 ∂fA:=by
  rw [aT hAm hA,ma hm hA]
end FinitePacket
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal
namespace PkT
lemma zW {ι: Type*} [Qan ι] (a: ι→ ℂ)
    (hd: ∀ i j,i ≠ j→ a i=0∨ a j=0) :
    ‖∑ i,a i‖^2= ∑ i, ‖a i‖^2:=by
  classical
  by_cases h: ∃ i,a i ≠ 0
  · obtain ⟨i,hi⟩ :=h
    have hz (j: ι) (hj: j ≠ i) : a j=0:=(hd i j hj.symm).resolve_left hi
    rw [Qcc i,Qcc i]
    · intro j _ hj; simp [hz j hj]
    · simp
    · intro j _ hj; exact hz j hj
    · simp
  · have hz: ∀ i,a i=0:=by simpa using h
    simp [hz]
lemma iU (φ: Qaa→ Qaa) (m: ℤ) :
    qA φ m (fun _=>0) = 0:=by
  simp [qA]
lemma pN {ι: Type*} [Qan ι]
    {φ: Qaa→ Qaa} (hφ: Qai φ) (m: ℤ)
    {A: ι→ Qaa × Qaa→ ℂ} (hA: ∀ i,Qai (A i))
    (hd: ∀ x i j,i ≠ j→ A i x=0∨ A j x=0) :
    qA φ m (fun x=> ∑ i,A i x) = ∑ i,qA φ m (A i) :=by
  classical
  ext s hs
  have hz: Qai (fun ua: Qaa × Qaa=>m • φ ua.1) :=
    (hφ.comp QaV).const_smul m
  rw [qA,Measure.map_apply hz hs,withDensity_apply _ (hz hs),Measure.finsetSum_apply]
  simp_rw [qA,Measure.map_apply hz hs,withDensity_apply _ (hz hs)]
  have he: jE (fun x=> ∑ i,A i x) = fun x=> ∑ i,jE (A i) x:=by
    funext x
    simp only [jE,zW _ (hd x)]
    exact ENNReal.ofReal_sum_of_nonneg (fun i _=>Qaw ‖A i x‖)
  change (∫⁻ x in (fun ua: Qaa × Qaa=>m • φ ua.1) ⁻¹' s,
    jE (fun x=> ∑ i,A i x) x ∂pA) = _
  rw [he,lintegral_finsetSum]
  · rfl
  · intro i _
    exact sI (hA i)
theorem hX {ι: Type*} [Qan ι]
    (m: ι→ ℤ) {A: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,Qai (A i)) (J: Finset ℤ) (hJ: ∀ i,m i ∈ J)
    {φ: Qaa→ Qaa} (hφ: Qai φ)
    (hd: ∀ x i j,i ≠ j→ m i=m j→ A i x=0∨ A j x=0) :
    (∑ k: ↥J,qA φ k.val
      (fun x=> ∑ i,if m i=k.val then A i x else 0)) =
      ∑ i,qA φ (m i) (A i) :=by
  classical
  have he (k: ↥J) : qA φ k.val
      (fun x=> ∑ i,if m i=k.val then A i x else 0) =
      ∑ i,if m i=k.val then qA φ (m i) (A i) else 0:=by
    rw [pN hφ k.val]
    · apply Qbg rfl
      intro i _
      by_cases hi: m i=k.val
      · simp [hi]
      · simp [hi,iU]
    · intro i
      by_cases hi: m i=k.val <;> simp only [hi,QcI,Qde]
      · exact hA i
      · exact Qdy
    · intro x i j hij
      by_cases hi: m i=k.val <;> by_cases hj: m j=k.val <;> simp only [hi,hj,QcI,Qde,eq_self,or_true,true_or]
      exact hd x i j hij (hi.trans hj.symm)
  simp_rw [he]
  rw [QdD]
  apply Qbg rfl
  intro i _
  let k: ↥J:= ⟨m i,hJ i⟩
  rw [Qcc k]
  · simp [k]
  · intro l _ hli
    have hn: m i ≠ l.val:=fun h=>hli (QbK h.symm)
    simp [hn]
  · simp
namespace aA
variable {ι: Type*} [Qan ι] (F: aA ι)
lemma qN
    (hd: ∀ i j,i ≠ j→ F.m i=F.m j→ Qar (F.qB i) (F.qB j)) :
    ∀ p i j,i ≠ j→ F.m i=F.m j→ F.A i p=0∨ F.A j p=0:=by
  have _:=(inferInstance: Qan ι)
  intro p i j hij hm
  let x: ℝ:=(Qcq 1 F.o p.1).1
  have hx: x ∈ Ioc F.o (F.o+1) :=(Qcq 1 F.o p.1).2
  have hpx: (x:Qaa)=p.1:=(Qcq 1 F.o).symm_apply_apply p.1
  by_cases hi: F.A i p=0
  · exact Or.inl hi
  · right
    by_contra hj
    have hix: F.A₀ i p.2 x ≠ 0:=by
      rw [← F.tC i p.2 x hx,hpx]
      exact hi
    have hjx: F.A₀ j p.2 x ≠ 0:=by
      rw [← F.tC j p.2 x hx,hpx]
      exact hj
    exact Set.disjoint_left.mp (hd i j hij hm)
      (F.aH i p.2 hix) (F.aH j p.2 hjx)
end aA
end PkT
end
end
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace PkT
variable {Ω: Type*} [Qas Ω] {μ: Measure Ω}
lemma pa (f: Lp ℂ 2 μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2:=by
  have h:=congrArg (RCLike.re (K:= ℂ)) (L2.inner_def (𝕜:= ℂ) f f)
  rw [← integral_re (L2.integrable_inner (𝕜:= ℂ) f f)] at h
  simpa only [inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] using h.symm
lemma lM (f g: Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ :=by
  have h:=integral_mul_norm_le_Lp_mul_Lq (μ:=μ) (show (2: ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num))
    (f:=(f: Ω→ ℂ)) (g:=(g: Ω→ ℂ)) (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  simp_rw [← Real.sqrt_eq_rpow,Real.rpow_two] at h
  simpa only [pa,QdJ (QaL _)] using h
lemma uY (f g: Lp ℂ 2 μ) :
    (∫ x, |‖f x‖^2 - ‖g x‖^2| ∂μ) ≤ (‖f‖+‖g‖)*‖f-g‖ :=by
  have hiF: Integrable (fun x=> ‖f x‖^2) μ:=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hiG: Integrable (fun x=> ‖g x‖^2) μ:=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hid (v: Lp ℂ 2 μ) : Integrable (fun x=> ‖v x‖ * ‖(f-g) x‖) μ:=by
    exact memLp_one_iff_integrable.mp ((Lp.memLp (f-g)).norm.mul (Lp.memLp v).norm)
  have he: ∀ᵐ x ∂μ, |‖f x‖^2 - ‖g x‖^2| ≤
      ‖f x‖ * ‖(f-g) x‖ + ‖g x‖ * ‖(f-g) x‖ :=by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx,Pi.sub_apply]
    calc
      |‖f x‖^2 - ‖g x‖^2| = |‖f x‖ - ‖g x‖| * (‖f x‖ + ‖g x‖) :=by
        rw [sq_sub_sq,QaW,QaB (by positivity: 0≤ ‖f x‖ + ‖g x‖)]
        ring
      _≤ ‖f x-g x‖ * (‖f x‖ + ‖g x‖) :=QbV (abs_norm_sub_norm_le _ _) (by positivity)
      _= _:=by ring
  calc
    _≤ ∫ x, ‖f x‖ * ‖(f-g) x‖ + ‖g x‖ * ‖(f-g) x‖ ∂μ:=
      integral_mono_ae ((hiF.sub hiG).abs) ((hid f).add (hid g)) he
    _= (∫ x, ‖f x‖ * ‖(f-g) x‖ ∂μ) + (∫ x, ‖g x‖ * ‖(f-g) x‖ ∂μ) :=integral_add (hid f) (hid g)
    _≤ ‖f‖ * ‖f-g‖ + ‖g‖ * ‖f-g‖ :=Qbu (lM f (f-g)) (lM g (f-g))
    _= _:=by ring
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal Topology BigOperators
namespace PkT
lemma qQ {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {ζ: X→ Y} {F: X→ ℂ} {p r: Y→ ℝ}
    (hζ: Qai ζ) (hF: Qai F) (hp: Qai p) (hpn: ∀ y,0≤ p y)
    (hpush: (μ.withDensity (jE F)).map ζ=
      ν.withDensity (fun y=>Qau (p y))) (hr: Qai r) :
    (∫ y,p y*r y ∂ν) = ∫ x, ‖F x‖^2*r (ζ x) ∂μ:=by
  have hleft: (∫ y,r y ∂ν.withDensity (fun y=>Qau (p y))) =
      ∫ y,p y*r y ∂ν:=by
    rw [QdW hp.ennreal_ofReal
      (ae_of_all _ (fun _=>Qet))]
    simp only [QbP (hpn _),QaK]
  rw [← hleft,← hpush,integral_map hζ.aemeasurable hr.aestronglyMeasurable,
    QdW (sI hF)
      (ae_of_all _ (fun _=>Qet))]
  simp only [jE,QbP (Qaw _),QaK]
lemma uE {X: Type*} [Qas X] {μ: Measure X}
    {f g: X→ ℝ} (hf: Integrable f μ) (hg: Qai g) (hb: ∀ x, |g x| ≤ 1) :
    Integrable (fun x=>f x*g x) μ:=by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact .of_forall fun x=>by
    change ‖f x*g x‖ ≤ ‖f x‖
    rw [QaC,Qav (g x)]
    exact QeN (QaL _) (hb x)
lemma jS {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {ζ: X→ Y} {F G: X→ ℂ} {p q: Y→ ℝ}
    (hζ: Qai ζ) (hF: Qai F) (hG: Qai G)
    (hFl: MemLp F 2 μ) (hGl: MemLp G 2 μ)
    (hp: Qai p) (hq: Qai q) (hpi: Integrable p ν) (hqi: Integrable q ν)
    (hpn: ∀ y,0≤ p y) (hqn: ∀ y,0≤ q y)
    (hFp: (μ.withDensity (jE F)).map ζ=
      ν.withDensity (fun y=>Qau (p y)))
    (hGq: (μ.withDensity (jE G)).map ζ=
      ν.withDensity (fun y=>Qau (q y))) :
    (∫ y, |p y-q y| ∂ν) ≤ ∫ x, |‖F x‖^2-‖G x‖^2| ∂μ:=by
  let r: Y→ ℝ:=fun y=>if p y < q y then -1 else 1
  have hr: Qai r:=measurable_const.ite (measurableSet_lt hp hq) Qdy
  have hb (y) : |r y| ≤ 1:=by dsimp only [r]; split_ifs <;> norm_num
  have he (y) : |p y-q y| = p y*r y-q y*r y:=by
    dsimp only [r]
    split_ifs with h
    · rw [abs_of_neg (sub_neg.mpr h)]; ring
    · rw [QaB (sub_nonneg.mpr (Qdu h))]; ring
  have hFi: Integrable (fun x=> ‖F x‖^2) μ:=hFl.integrable_norm_pow (by norm_num)
  have hGi: Integrable (fun x=> ‖G x‖^2) μ:=hGl.integrable_norm_pow (by norm_num)
  have hfr:=uE hFi (hr.comp hζ) (fun x=>hb (ζ x))
  have hgr:=uE hGi (hr.comp hζ) (fun x=>hb (ζ x))
  calc
    _= (∫ y,p y*r y ∂ν)-(∫ y,q y*r y ∂ν) :=by
      simp_rw [he]
      exact integral_sub (uE hpi hr hb)
        (uE hqi hr hb)
    _= ∫ x, ‖F x‖^2*r (ζ x)-‖G x‖^2*r (ζ x) ∂μ:=by
      rw [qQ hζ hF hp hpn hFp hr,
        qQ hζ hG hq hqn hGq hr]
      exact (integral_sub hfr hgr).symm
    _≤ _:=by
      apply integral_mono (hfr.sub hgr) (hFi.sub hGi).abs
      intro x
      change ‖F x‖^2*r (ζ x)-‖G x‖^2*r (ζ x) ≤ |‖F x‖^2-‖G x‖^2|
      calc
        _= (‖F x‖^2-‖G x‖^2)*r (ζ x) :=by ring
        _≤ |(‖F x‖^2-‖G x‖^2)*r (ζ x)| :=Qbx _
        _≤ _:=by rw [QaW]; exact QeN (QaJ _) (hb _)
lemma eW {X: Type*} [Qas X] {μ: Measure X}
    {F G: X→ ℂ} (hf: MemLp F 2 μ) (hg: MemLp G 2 μ) :
    (∫ x, |‖F x‖^2-‖G x‖^2| ∂μ) ≤
      (‖hf.toLp F‖+‖hg.toLp G‖)*‖hf.toLp F-hg.toLp G‖ :=by
  have he: (∫ x, |‖F x‖^2-‖G x‖^2| ∂μ) =
      ∫ x, |‖hf.toLp F x‖^2-‖hg.toLp G x‖^2| ∂μ:=by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
  rw [he]
  exact uY _ _
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal
namespace PkT
section
variable {ι: Type*} [Qan ι] [Qas ι] [QeM ι]
lemma mG {m: ι→ ℤ} (hm: Injective m)
    {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 pA) :
    ‖(sE hAm hA).toLp (fun p: ι × (Qaa × Qaa) =>A p.1 p.2)‖ =
      ‖(yA hA).toLp (cA m A)‖ :=by
  have hh:=pQ hm hAm hA
  rw [← dW (sE hAm hA),← dW (yA hA)] at hh
  nlinarith [QaL ((sE hAm hA).toLp (fun p: ι × (Qaa × Qaa) =>A p.1 p.2)),
    QaL ((yA hA).toLp (cA m A))]
lemma cT {m: ι→ ℤ} (hm: Injective m)
    {A B: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hBm: ∀ i,Qai (B i))
    (hAl: ∀ i,MemLp (A i) 2 pA) (hBl: ∀ i,MemLp (B i) 2 pA) :
    ‖(sE hAm hAl).toLp (fun p: ι × (Qaa × Qaa) =>A p.1 p.2)-
      (sE hBm hBl).toLp (fun p: ι × (Qaa × Qaa) =>B p.1 p.2)‖ =
      mA (cA m A) (cA m B) :=by
  have hh:=mG hm (fun i=>(hAm i).sub (hBm i))
    (fun i=>(hAl i).sub (hBl i))
  rw [Lp.norm_toLp,Lp.norm_toLp] at hh
  change (eLpNorm (fun p: ι × (Qaa × Qaa) =>A p.1 p.2-B p.1 p.2) 2 rE).toReal=
    (eLpNorm (cA m (fun i p=>A i p-B i p)) 2 fA).toReal at hh
  rw [yX] at hh
  rw [← MemLp.toLp_sub,Lp.norm_toLp,
    oQ (yA hAl) (yA hBl)]
  exact hh
theorem nR {φ: Qaa→ Qaa}
    (hφ: Qai φ) {m: ι→ ℤ} (hm: Injective m)
    {A B: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hBm: ∀ i,Qai (B i))
    (hAl: ∀ i,MemLp (A i) 2 pA) (hBl: ∀ i,MemLp (B i) 2 pA)
    {p q: Qaa→ ℝ} (hpm: Qai p) (hqm: Qai q)
    (hpi: Integrable p zA) (hqi: Integrable q zA)
    (hpn: ∀ z,0≤ p z) (hqn: ∀ z,0≤ q z)
    (hAp: zC φ m A= zA.withDensity (fun z=>Qau (p z)))
    (hBq: zC φ m B= zA.withDensity (fun z=>Qau (q z))) :
    (∫ z, |p z-q z| ∂zA) ≤
      (‖(yA hAl).toLp (cA m A)‖+
       ‖(yA hBl).toLp (cA m B)‖)*
        mA (cA m A) (cA m B) :=by
  have ha:=sE hAm hAl
  have hb:=sE hBm hBl
  have he:=cT hm hAm hBm hAl hBl
  calc
    _≤ ∫ x, |‖A x.1 x.2‖^2-‖B x.1 x.2‖^2| ∂rE:=
      jS (kI hφ m)
        (QdC hAm) (QdC hBm)
        ha hb hpm hqm hpi hqi hpn hqn hAp hBq
    _≤ _:=by
      have hh:=eW ha hb
      rw [mG hm hAm hAl,mG hm hBm hBl,he] at hh
      exact hh
end
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal
namespace PkT
lemma wZ {ι: Type*} [Qan ι] (m: ι→ ℤ)
    (A: ι→ Qaa × Qaa→ ℂ) (J: Finset ℤ) (hJ: ∀ i,m i ∈ J) :
    cA (fun k: ↥J=>k.val)
      (fun k x=> ∑ i,if m i=k.val then A i x else 0) = cA m A:=by
  classical
  funext x
  simp only [cA,kA,Qcr]
  rw [QdD]
  apply Qbg rfl
  intro i _
  let k: ↥J:= ⟨m i,hJ i⟩
  rw [Qcc k]
  · simp [k]
  · intro l _ hli
    have hn: m i ≠ l.val:=fun h=>hli (QbK h.symm)
    simp [hn]
  · simp
namespace aA
variable {ι κ: Type*} [Qan ι] [Qan κ]
lemma nG (F: aA ι) :
    (∑ i,qA (fun u=>(F.periodic.lift u:Qaa)) (F.m i) (F.A i)) =
      zA.withDensity (fun z=>Qau (∑ i,F.jB i z)) :=by
  simp_rw [F.dI]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>F.wD i _)]
  ext s hs
  rw [Measure.finsetSum_apply,withDensity_apply _ hs]
  simp_rw [withDensity_apply _ hs]
  rw [lintegral_finsetSum]
  intro i _
  exact (F.sD i).ennreal_ofReal
theorem fW (F: aA ι) (G: aA κ)
    (hV: G.V=F.V)
    (hF: ∀ x i j,i ≠ j→ F.m i=F.m j→ F.A i x=0∨ F.A j x=0)
    (hG: ∀ x i j,i ≠ j→ G.m i=G.m j→ G.A i x=0∨ G.A j x=0) :
    (∫ z, |(∑ i,F.jB i z)-(∑ j,G.jB j z)| ∂zA) ≤
      (mA (cA F.m F.A) 0+mA (cA G.m G.A) 0)*
        mA (cA F.m F.A) (cA G.m G.A) :=by
  classical
  let J:=Finset.univ.image F.m ∪ Finset.univ.image G.m
  have hJF i: F.m i ∈ J:=Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Qdd i))
  have hJG j: G.m j ∈ J:=Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Qdd j))
  let A: ↥J→ Qaa × Qaa→ ℂ:=fun k x=> ∑ i,if F.m i=k.val then F.A i x else 0
  let B: ↥J→ Qaa × Qaa→ ℂ:=fun k x=> ∑ i,if G.m i=k.val then G.A i x else 0
  have hAc k: Qac (A k) :=QaE _ (fun i _=>by
    by_cases hi: F.m i=k.val <;> simp only [hi,QcI,Qde]
    · exact F.jA i
    · exact Qbv)
  have hBc k: Qac (B k) :=QaE _ (fun i _=>by
    by_cases hi: G.m i=k.val <;> simp only [hi,QcI,Qde]
    · exact G.jA i
    · exact Qbv)
  have hAl k: MemLp (A k) 2 pA:=(hAc k).memLp_of_hasCompactSupport (Qap _)
  have hBl k: MemLp (B k) 2 pA:=(hBc k).memLp_of_hasCompactSupport (Qap _)
  let φ: Qaa→ Qaa:=fun u=>(F.periodic.lift u:Qaa)
  have hφ: Qai φ:=AddCircle.measurable_mk'.comp F.cI.measurable
  have hφG: (fun u=>(G.periodic.lift u:Qaa))=φ:=by
    funext x
    obtain ⟨x,rfl⟩ :=QeL x
    exact congrArg (fun t: ℝ=>(t:Qaa)) (Qcs hV x)
  have hp: zC φ (fun k: ↥J=>k.val) A=
      zA.withDensity (fun z=>Qau (∑ i,F.jB i z)) :=by
    rw [kH hφ _ (fun k=>(hAc k).measurable)]
    exact (hX F.m (fun i=>(F.jA i).measurable) J hJF hφ hF).trans
      F.nG
  have hq: zC φ (fun k: ↥J=>k.val) B=
      zA.withDensity (fun z=>Qau (∑ i,G.jB i z)) :=by
    rw [kH hφ _ (fun k=>(hBc k).measurable)]
    refine (hX G.m (fun i=>(G.jA i).measurable) J hJG hφ hG).trans ?_
    rw [← hφG]
    exact G.nG
  have he:=nR hφ Subtype.val_injective
    (fun k=>(hAc k).measurable) (fun k=>(hBc k).measurable) hAl hBl
    (QcF _ (fun i _=>F.sD i))
    (QcF _ (fun i _=>G.sD i))
    (integrable_finsetSum _ (fun i _=>F.tD i))
    (integrable_finsetSum _ (fun i _=>G.tD i))
    (fun z=>Qdz (fun i _=>F.wD i z))
    (fun z=>Qdz (fun i _=>G.wD i z)) hp hq
  have ha:=wZ F.m F.A J hJF
  have hb:=wZ G.m G.A J hJG
  have hnA: ‖(yA hAl).toLp (cA (fun k: ↥J=>k.val) A)‖ =
      mA (cA (fun k: ↥J=>k.val) A) 0:=by
    rw [cC (yA hAl) MemLp.zero]
    simp
  have hnB: ‖(yA hBl).toLp (cA (fun k: ↥J=>k.val) B)‖ =
      mA (cA (fun k: ↥J=>k.val) B) 0:=by
    rw [cC (yA hBl) MemLp.zero]
    simp
  rw [hnA,hnB,ha,hb] at he
  exact he
end aA
end PkT
end
end
section
noncomputable section
open Function
open scoped BigOperators
namespace PkT
def qa {ι: Type*} (m: ι→ ℤ) (hm: ∀ i,m i ≠ 0)
    (τ: ι→ ι) (hτ: Involutive τ) (hr: ∀ i,m (τ i) = -m i) :
    ({i: ι // 0 < m i} ⊕ {i: ι // 0 < m i}) ≃ ι where
  toFun:=QbL Subtype.val (fun i=>τ i.val)
  invFun:=fun i=>if h: 0 < m i then Sum.inl ⟨i,h⟩ else
    Sum.inr ⟨τ i,by rw [hr]; have hn:=hm i; omega⟩
  left_inv:=by
    intro i
    rcases i with i|i
    · dsimp only [Qdf]
      rw [dif_pos i.property]
    · have hn: ¬ 0 < m (τ i.val) :=by rw [hr]; have hp:=i.property; omega
      dsimp only [Qdg]
      rw [dif_neg hn]
      exact congrArg Sum.inr (QbK (hτ i.val))
  right_inv:=by
    intro i
    dsimp only
    split_ifs
    · rfl
    · exact hτ i
lemma vY {ι M: Type*} [Qan ι] [AddCommMonoid M]
    (m: ι→ ℤ) (hm: ∀ i,m i ≠ 0) (τ: ι→ ι) (hτ: Involutive τ)
    (hr: ∀ i,m (τ i) = -m i) (f: ι→ M) :
    ∑ i,f i= (∑ i: {i: ι // 0 < m i},f i.val)+(∑ i: {i: ι // 0 < m i},f (τ i.val)) :=by
  classical
  rw [← (qa m hm τ hτ hr).sum_comp f,QeO]
  rfl
end PkT
end
end
section
noncomputable section
open Function Set MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace PkT
variable {ι: Type*} [Qan ι]
abbrev sC (m: ι→ ℤ) := {i: ι // 0 < m i}
def yF (m: ι→ ℤ) (τ: ι→ ι)
    (A: sC m→ Qaa × Qaa→ ℂ) (x: dA) : ℂ:=
  (∑ i,kA (m i.val) (A i) x)+(∑ i,kA (m (τ i.val)) (fun p=>conj (A i p)) x)
lemma dT {m: ι→ ℤ} (hm: ∀ i,m i ≠ 0)
    {τ: ι→ ι} (hτ: Involutive τ) (hr: ∀ i,m (τ i) = -m i)
    {A: ι→ Qaa × Qaa→ ℂ} (hAr: ∀ i p,A (τ i) p=conj (A i p)) :
    cA m A= yF m τ (fun i=>A i.val) :=by
  funext x
  rw [cA,vY m hm τ hτ hr]
  unfold yF
  congr 1
  apply Qbg rfl
  intro i _
  congr 1
  exact funext (hAr i.val)
lemma iV {α: Type*} [Qas α] {μ: Measure α} {f: α→ ℂ}
    (hf: MemLp f 2 μ) : MemLp (fun x=>conj (f x)) 2 μ:=hf.star
lemma eLpNorm_conj {α: Type*} [Qas α] {μ: Measure α} (f: α→ ℂ) :
    eLpNorm (fun x=>conj (f x)) 2 μ= eLpNorm f 2 μ:=
  eLpNorm_star
lemma aK {m: ι→ ℤ} (τ: ι→ ι)
    {A B: sC m→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,MemLp (A i) 2 pA) (hB: ∀ i,MemLp (B i) 2 pA)
    {ε: ℝ} (hε: 0 < ε)
    (he: ∀ i,eLpNorm (fun p=>A i p-B i p) 2 pA <
      Qau ((ε/2)/(QaI (sC m)+1))) :
    mA (yF m τ A) (yF m τ B) < ε:=by
  have he2: 0 < ε/2:=by positivity
  have hp:=gO (m:=fun i: sC m=>m i.val) hA hB he2 he
  have hn:=gO (m:=fun i: sC m=>m (τ i.val))
    (fun i=>iV (hA i)) (fun i=>iV (hB i)) he2 (fun i=>by
      simpa only [← map_sub,eLpNorm_conj] using he i)
  have ht:=oa
    (yA (m:=fun i: sC m=>m i.val) hA)
    (yA (m:=fun i: sC m=>m i.val) hB)
    (yA (m:=fun i: sC m=>m (τ i.val)) (fun i=>iV (hA i)))
    (yA (m:=fun i: sC m=>m (τ i.val)) (fun i=>iV (hB i)))
  exact ht.trans_lt (by linarith)
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace PkT
variable {ι: Type} [Qan ι] (F: aA ι)
variable (J: sC F.m→ Type)
abbrev xZ:= Σ i: sC F.m,J i
abbrev rG:=xZ F J ⊕ xZ F J
def lE (τ: ι→ ι) : rG F J→ ι:=
  QbL (fun p=>p.1.val) (fun p=>τ p.1.val)
def gC (χ: ∀ i,J i→ ℝ × Qaa→ ℝ) :
    rG F J→ ℝ × Qaa→ ℝ:=
  QbL (fun p=>χ p.1 p.2) (fun p=>χ p.1 p.2)
def mM (b: ∀ i,J i→ ℂ) : rG F J→ ℂ:=
  QbL (fun p=>b p.1 p.2) (fun p=>conj (b p.1 p.2))
lemma ec (b: ∀ i,J i→ ℂ) (i: rG F J) :
    mM F J b i.swap= conj (mM F J b i) :=by
  have _:=(inferInstance: Qan ι)
  cases i <;> simp only [mM,Sum.swap_inl,Sum.swap_inr,Qdf,Qdg,QdR]
variable {F J}
lemma cb {τ: ι→ ι} (hr: F.Reflection τ)
    {χ: ∀ i,J i→ ℝ × Qaa→ ℝ}
    (hχ: ∀ k,xA (gC F J χ k))
    (hc: ∀ k,Qaj (gC F J χ k))
    (hs: ∀ k,support (gC F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ) :
    (F.iF (lE F J τ) (gC F J χ) hχ hc hs).Reflection Sum.swap:=by
  have _:=(inferInstance: Qan ι)
  constructor
  · intro i
    cases i with
    | inl p=>exact hr.index p.1.val
    | inr p=>change F.m p.1.val= -F.m (τ p.1.val); rw [hr.index,Qbz]
  · intro i p
    cases i <;> simp only [aA.iF,lE,gC,Sum.swap_inl,
      Sum.swap_inr,Qdf,Qdg,hr.bG,QbO,QdA,QdR]
  · intro i a x
    cases i <;> simp only [aA.iF,lE,gC,Sum.swap_inl,
      Sum.swap_inr,Qdf,Qdg,hr.lift,QbO,QdA,QdR]
lemma fT (hi: Injective F.m) {τ: ι→ ι} (hr: F.Reflection τ)
    {χ: ∀ i,J i→ ℝ × Qaa→ ℝ}
    (hχ: ∀ k,xA (gC F J χ k))
    (hc: ∀ k,Qaj (gC F J χ k))
    (hs: ∀ k,support (gC F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ)
    (hd: ∀ i,QaH (fun j k=>Qar (Qak (χ i j)) (Qak (χ i k)))) :
    ∀ i j,i ≠ j →
      (F.iF (lE F J τ) (gC F J χ) hχ hc hs).m i=
      (F.iF (lE F J τ) (gC F J χ) hχ hc hs).m j →
      Qar ((F.iF (lE F J τ) (gC F J χ) hχ hc hs).qB i)
        ((F.iF (lE F J τ) (gC F J χ) hχ hc hs).qB j) :=by
  have _:=(inferInstance: Qan ι)
  intro i j hij he
  apply Disjoint.mono (F.sR _ _ hχ hc hs i)
    (F.sR _ _ hχ hc hs j)
  rcases i with ⟨i,r⟩|⟨i,r⟩ <;> rcases j with ⟨j,s⟩|⟨j,s⟩
  · change F.m i.val=F.m j.val at he
    have hei: i=j:=QbK (hi he)
    subst j
    exact hd i (by intro h; change r=s at h; subst s; exact hij rfl)
  · change F.m i.val=F.m (τ j.val) at he
    rw [hr.index] at he
    have h1:=i.property; have h2:=j.property
    omega
  · change F.m (τ i.val)=F.m j.val at he
    rw [hr.index] at he
    have h1:=i.property; have h2:=j.property
    omega
  · change F.m (τ i.val)=F.m (τ j.val) at he
    rw [hr.index,hr.index,neg_inj] at he
    have hei: i=j:=QbK (hi he)
    subst j
    exact hd i (by intro h; change r=s at h; subst s; exact hij rfl)
variable [∀ i,Qan (J i)]
lemma cP {τ: ι→ ι} (hr: F.Reflection τ)
    {χ: ∀ i,J i→ ℝ × Qaa→ ℝ}
    (hχ: ∀ k,xA (gC F J χ k))
    (hc: ∀ k,Qaj (gC F J χ k))
    (hs: ∀ k,support (gC F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ)
    (b: ∀ i,J i→ ℂ) :
    (fun x=> ∑ k,mM F J b k *
      kA ((F.iF (lE F J τ) (gC F J χ) hχ hc hs).m k)
        ((F.iF (lE F J τ) (gC F J χ) hχ hc hs).A k) x) =
    yF F.m τ (fun i p=> ∑ j,b i j*((oC (χ i j) p:ℂ)*F.A i.val p)) :=by
  classical
  funext x
  simp only [QeO,QdV,mM,lE,gC,
    aA.iF,Qdf,Qdg,yF,kA,hr.bG,
    map_sum,QbO,QdA,Qcr,QbU]
lemma aX {τ: ι→ ι} (hr: F.Reflection τ)
    {χ: ∀ i,J i→ ℝ × Qaa→ ℝ}
    (hχ: ∀ k,xA (gC F J χ k))
    (hc: ∀ k,Qaj (gC F J χ k))
    (hs: ∀ k,support (gC F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ) :
    cA (F.iF (lE F J τ) (gC F J χ) hχ hc hs).m
      (F.iF (lE F J τ) (gC F J χ) hχ hc hs).A=
    yF F.m τ (fun i p=> ∑ j, (oC (χ i j) p:ℂ)*F.A i.val p) :=by
  have hh:=cP hr hχ hc hs (fun _ _=>1)
  have h1 (k: rG F J) : mM F J (fun _ _=>1) k= 1:=by
    cases k <;> simp only [mM,Qdf,Qdg,map_one]
  change (fun x=> ∑ k,kA ((F.iF (lE F J τ) (gC F J χ) hχ hc hs).m k)
    ((F.iF (lE F J τ) (gC F J χ) hχ hc hs).A k) x) = _
  simpa only [h1,QaZ] using hh
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace PkT
lemma kS {X: Type*} [Qas X]
    (μ: Measure X) [SFinite μ] {F H: X→ ℂ}
    (hF: Qai F) (hH: Qai H) :
    ∀ᵐ t: ℝ, ∀ᵐ x ∂μ,F x + (t: ℂ) * H x= 0→ H x= 0:=by
  have hm: QaX
      {p: X × ℝ | F p.1 + (p.2: ℂ) * H p.1= 0→ H p.1= 0} :=by
    apply MeasurableSet.imp
    · exact measurableSet_eq_fun ((hF.comp QaV).add
        ((Complex.measurable_ofReal.comp measurable_snd).mul (hH.comp QaV)))
        Qdy
    · exact measurableSet_eq_fun (hH.comp QaV) Qdy
  apply (Measure.ae_ae_comm hm).1
  filter_upwards [] with x
  by_cases hx: H x= 0
  · exact Qbe (fun _ _=>hx)
  · have hc: {t: ℝ | F x + (t: ℂ) * H x= 0}.Subsingleton:=by
      intro t ht u hu
      apply Complex.ofReal_injective
      exact mul_right_cancel₀ hx (Qek (ht.trans hu.symm))
    have hz:=hc.countable.measure_zero volume
    have hne: ∀ᵐ t: ℝ,F x + (t: ℂ) * H x ≠ 0:=by
      simpa only [ae_iff,not_not] using hz
    filter_upwards [hne] with t ht
    exact fun h=>(ht h).elim
lemma gT {X ι: Type*} [Qas X] [Countable ι]
    (μ: Measure X) [SFinite μ] {F H: ι→ X→ ℂ}
    (hF: ∀ i,Qai (F i)) (hH: ∀ i,Qai (H i)) :
    ∀ᵐ t: ℝ, ∀ i, ∀ᵐ x ∂μ,F i x + (t: ℂ) * H i x= 0→ H i x= 0:=by
  rw [ae_all_iff]
  intro i
  exact kS μ (hF i) (hH i)
lemma rQ {X ι: Type*} [Qas X] [Countable ι]
    (μ: Measure X) [SFinite μ] {F H: ι→ X→ ℂ}
    (hF: ∀ i,Qai (F i)) (hH: ∀ i,Qai (H i))
    {ε: ℝ} (hε: 0 < ε) :
    ∃ t: ℝ,0 < t∧ t < ε∧
      ∀ i, ∀ᵐ x ∂μ,F i x + (t: ℂ) * H i x= 0→ H i x= 0:=by
  have hvol: volume (Ioo (0: ℝ) ε) ≠ 0:=by
    rw [Real.volume_Ioo,QaQ]
    exact (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨t,ht,hgood⟩ :=Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae (gT μ hF hH))
  exact ⟨t,ht.1,ht.2,hgood⟩
def mE {X: Type*} [Qas X]
    (μ: Measure X) (F: X→ ℂ) : Measure X:=
  μ.withDensity (fun x=>(‖F x‖₊ ^ 2: ℝ≥0∞))
lemma db {X: Type*} [Qas X]
    {μ: Measure X} {F H: X→ ℂ}
    (hzero: ∀ᵐ x ∂μ,F x= 0→ H x= 0) :
    (fun x=>H x / F x * F x) =ᵐ[μ] H:=by
  filter_upwards [hzero] with x hx
  by_cases h: F x= 0
  · simp [h,hx h]
  · exact div_mul_cancel₀ _ h
lemma nd {X: Type*} [Qas X]
    {μ: Measure X} {F H: X→ ℂ} (hF: Qai F) (hH: Qai H)
    (hH₂: MemLp H 2 μ) (hzero: ∀ᵐ x ∂μ,F x= 0→ H x= 0) :
    MemLp (fun x=>H x / F x) 2 (mE μ F) :=by
  apply (memLp_two_iff_integrable_sq_norm (hH.div hF).aestronglyMeasurable).2
  change Integrable (fun x=> ‖H x / F x‖ ^ 2)
    (μ.withDensity (fun x=>((‖F x‖₊ ^ 2: ℝ≥0) : ℝ≥0∞)))
  rw [integrable_withDensity_iff_integrable_smul (hF.nnnorm.pow_const 2)]
  apply hH₂.integrable_norm_pow (by norm_num) |>.congr
  filter_upwards [db hzero] with x hx
  have he:=congrArg (fun z: ℂ=> ‖z‖ ^ 2) hx
  simpa only [QaC,QbH,NNReal.smul_def,NNReal.coe_pow,
    coe_nnnorm,QaK,QaT] using he.symm
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
namespace PkT
lemma aY (ν: Measure (ℝ × Qaa)) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] (s: SimpleFunc (ℝ × Qaa) ℂ)
    {U: Set (ℝ × Qaa)} (hU: Qao U) (hν: ν Uᶜ= 0)
    {ε: ℝ≥0∞} (hε: ε ≠ 0) :
    ∃ K: ↥s.range→ Set (ℝ × Qaa),
      (∀ i,Qaz (K i) ∧ K i ⊆ U ∩ s ⁻¹' {i.val}) ∧
      QaH (Qar on K) ∧ ν (⋃ i,K i)ᶜ < ε:=by
  classical
  let I:= ↥s.range
  obtain ⟨δ,hδ,hδε⟩ :=ENNReal.exists_pos_mul_lt (a:=(QaI I: ℝ≥0∞))
    (by finiteness) hε
  have he (i: I) :=(hU.measurableSet.inter (s.measurableSet_preimage {i.val})).exists_isCompact_sdiff_lt
    (μ:=ν) (measure_ne_top _ _) hδ.ne'
  choose K hKU hK hdiff using he
  refine ⟨K,fun i=> ⟨hK i,hKU i⟩,?_,?_⟩
  · intro i j hij
    change Qar (K i) (K j)
    rw [Qem]
    intro x hxi hxj
    apply hij
    apply QbK
    exact (hKU i hxi).2.symm.trans (hKU j hxj).2
  · have hsub: (⋃ i,K i)ᶜ ⊆ Uᶜ ∪ ⋃ i: I, (U ∩ s ⁻¹' {i.val}) \ K i:=by
      intro x hx
      by_cases hxU: x ∈ U
      · right
        let i: I:= ⟨s x,s.mem_range_self x⟩
        exact mem_iUnion.mpr ⟨i,⟨⟨hxU,rfl⟩,fun h=>hx (mem_iUnion.mpr ⟨i,h⟩)⟩⟩
      · exact Or.inl hxU
    calc
      ν (⋃ i,K i)ᶜ≤ ν (Uᶜ ∪ ⋃ i: I, (U ∩ s ⁻¹' {i.val}) \ K i) :=measure_mono hsub
      _≤ ν Uᶜ + ν (⋃ i: I, (U ∩ s ⁻¹' {i.val}) \ K i) :=measure_union_le _ _
      _= ν (⋃ i: I, (U ∩ s ⁻¹' {i.val}) \ K i) :=by rw [hν,Qba]
      _≤ ∑ i: I,ν ((U ∩ s ⁻¹' {i.val}) \ K i) :=by
        simpa only [tsum_fintype] using measure_iUnion_le (fun i: I=>(U ∩ s ⁻¹' {i.val}) \ K i)
      _≤ ∑ _i: I,δ:=Qcb (fun i _=>(hdiff i).le)
      _= δ * (QaI I: ℝ≥0∞) :=by simp [QaT]
      _ < ε:=hδε
lemma bY {ι: Type*} [Qan ι]
    {K: ι→ Set (ℝ × Qaa)} {χ: ι→ ℝ × Qaa→ ℝ}
    (hχ: ∀ i x,x ∈ K i→ χ i x= 1)
    (hd: QaH (fun i j=>Qar (Qak (χ i)) (Qak (χ j))))
    {i: ι} {x: ℝ × Qaa} (hx: x ∈ K i) :
    χ i x= 1∧ ∀ j,j ≠ i→ χ j x= 0:=by
  refine ⟨hχ i x hx,fun j hji=> ?_⟩
  by_contra hj
  have hi: x ∈ Qak (χ i) :=Qaq _ (by change χ i x ≠ 0; rw [hχ i x hx]; exact one_ne_zero)
  exact Set.disjoint_left.1 (hd hji) (Qaq _ hj) hi
theorem sQ (ν: Measure (ℝ × Qaa)) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] (s: SimpleFunc (ℝ × Qaa) ℂ)
    {U: Set (ℝ × Qaa)} (hU: Qao U) (hν: ν Uᶜ= 0)
    {ε: ℝ≥0∞} (hε: ε ≠ 0) :
    ∃ χ: ↥s.range→ ℝ × Qaa→ ℝ,
      (∀ i,xA (χ i) ∧ Qaj (χ i) ∧ Qak (χ i) ⊆ U∧
        ∀ x,0≤ χ i x∧ χ i x≤ 1) ∧
      QaH (fun i j=>Qar (Qak (χ i)) (Qak (χ j))) ∧
      ∃ Z: Set (ℝ × Qaa),QaX Z∧ ν Z < ε∧
        ∀ x ∉ Z, (∑ i,χ i x) = 1∧ (∑ i,i.val * (χ i x:ℂ)) = s x:=by
  classical
  obtain ⟨K,hK,hd,hεK⟩ :=aY ν s hU hν hε
  obtain ⟨χ,hχ,hdχ⟩ :=vH K (fun _=>U)
    (fun i=>(hK i).1) (fun _=>hU) (fun i=>(hK i).2.trans inter_subset_left) hd
  refine ⟨χ,fun i=> ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,(hχ i).2.2.2.1⟩,
    hdχ,(⋃ i,K i)ᶜ,(isClosed_iUnion_of_finite (fun i=>(hK i).1.isClosed)).measurableSet.compl,
    hεK,?_⟩
  intro x hx
  have hx' : x ∈ ⋃ i,K i:=not_not.mp hx
  obtain ⟨i,hi⟩ :=mem_iUnion.mp hx'
  have hh:=bY (fun r y hy=>((hχ r).2.2.2.2 y hy).self_of_nhds) hdχ hi
  have hs: s x= i.val:=(hK i).2 hi |>.2
  constructor
  · rw [Qcc i]
    · exact hh.1
    · intro j _ hj; exact hh.2 j hj
    · simp
  · rw [Qcc i]
    · rw [hh.1,QcK,QaN,hs]
    · intro j _ hj; rw [hh.2 j hj,Complex.ofReal_zero,mul_zero]
    · simp
end PkT
end
end
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PkT
lemma pP {X E: Type*} [Qas X]
    [QaO E] (μ: Measure X) {B: ℝ} (hB: 0≤ B)
    {ε: ℝ≥0∞} (hε: ε ≠ 0) :
    ∃ δ: ℝ≥0∞,0 < δ∧ ∀ (Z: Set X),QaX Z→ μ Z < δ →
      ∀ f: X→ E,AEStronglyMeasurable f μ →
        (∀ x, ‖f x‖ ≤ B) → (∀ x ∉ Z,f x= 0) → eLpNorm f 2 μ < ε:=by
  obtain ⟨c,hc,hcε⟩ :=ENNReal.exists_pos_mul_lt (a:= ‖B‖ₑ) (by finiteness) hε
  refine ⟨c^2,by positivity,fun Z hZ hμ f hfm hf hz=> ?_⟩
  have hmono: eLpNorm f 2 μ≤ eLpNorm (Z.indicator (fun _: X=>B)) 2 μ:=by
    apply eLpNorm_mono
    intro x
    by_cases hx: x ∈ Z
    · simpa [Qep hx,Qav,QaB hB] using hf x
    · simp [Qeq hx,hz x hx]
  have hr: (c^2) ^ (1/(2:ℝ)) = c:=by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  calc
    eLpNorm f 2 μ≤ eLpNorm (Z.indicator (fun _: X=>B)) 2 μ:=hmono
    _= ‖B‖ₑ * μ Z ^ (1/(2:ℝ)) :=by
      rw [eLpNorm_indicator_const (c:=B) hZ (by norm_num) (by norm_num)]
      norm_num
    _≤ ‖B‖ₑ * (c^2) ^ (1/(2:ℝ)) :=mul_le_mul' Qbf (ENNReal.rpow_le_rpow hμ.le (by positivity))
    _= c * ‖B‖ₑ:=by rw [hr,QaT]
    _ < ε:=hcε
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
namespace PkT
theorem qP (ν: Measure (ℝ × Qaa)) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] {R: ℝ × Qaa→ ℂ} (hR: MemLp R 2 ν)
    {U: Set (ℝ × Qaa)} (hU: Qao U) (hν: ν Uᶜ= 0)
    {ε: ℝ≥0∞} (hε: ε ≠ 0) :
    ∃ s: SimpleFunc (ℝ × Qaa) ℂ,
    ∃ χ: ↥s.range→ ℝ × Qaa→ ℝ,
      (∀ i,xA (χ i) ∧ Qaj (χ i) ∧ Qak (χ i) ⊆ U∧
        ∀ x,0≤ χ i x∧ χ i x≤ 1) ∧
      QaH (fun i j=>Qar (Qak (χ i)) (Qak (χ j))) ∧
      eLpNorm (fun x=>(1:ℂ) - ∑ i, (χ i x:ℂ)) 2 ν < ε∧
      eLpNorm (fun x=>R x - ∑ i,i.val * (χ i x:ℂ)) 2 ν < ε:=by
  classical
  have hε2: ε / 2 ≠ 0:=ENNReal.div_ne_zero.mpr ⟨hε,by norm_num⟩
  obtain ⟨s,hs,_⟩ :=hR.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) hε2
  let I:= ↥s.range
  let B: ℝ:=1 + QaI I + 2 * ∑ i: I, ‖i.val‖
  have hB: 0≤ B:=by dsimp [B]; positivity
  obtain ⟨δ,hδ,hsmall⟩ :=pP (E:= ℂ) ν hB hε2
  obtain ⟨χ,hχ,hd,Z,hZ,hZδ,heq⟩ :=sQ ν s hU hν hδ.ne'
  have hnχ (i: I) (x: ℝ × Qaa) : ‖(χ i x:ℂ)‖ ≤ 1:=by
    simpa only [QbQ,Qav,QaB ((hχ i).2.2.2 x).1]
      using ((hχ i).2.2.2 x).2
  have hnχsum (x: ℝ × Qaa) : ‖∑ i: I, (χ i x:ℂ)‖ ≤ QaI I:=calc
    _≤ ∑ i: I, ‖(χ i x:ℂ)‖ :=norm_sum_le _ _
    _≤ ∑ _i: I, (1:ℝ) :=Qcb (fun i _=>hnχ i x)
    _= _:=by simp
  have hntagsum (x: ℝ × Qaa) : ‖∑ i: I,i.val * (χ i x:ℂ)‖ ≤ ∑ i: I, ‖i.val‖ :=calc
    _≤ ∑ i: I, ‖i.val * (χ i x:ℂ)‖ :=norm_sum_le _ _
    _≤ _:=Qcb (fun i _=>by rw [QaC]; exact QeN (QaL _) (hnχ i x))
  have hns (x: ℝ × Qaa) : ‖s x‖ ≤ ∑ i: I, ‖i.val‖ :=by
    let i: I:= ⟨s x,s.mem_range_self x⟩
    exact Finset.single_le_sum (fun j _=>QaL j.val) (Qdd i)
  have hu: eLpNorm (fun x=>(1:ℂ) - ∑ i, (χ i x:ℂ)) 2 ν < ε/2:=by
    apply hsmall Z hZ hZδ
    · apply QdH
      exact continuous_const.sub (QaE _ (fun i _=>
        Complex.continuous_ofReal.comp (hχ i).1.continuous))
    · intro x
      have hh:=QcT (1:ℂ) (∑ i: I, (χ i x:ℂ))
      rw [norm_one] at hh
      change ‖(1:ℂ) - ∑ i: I, (χ i x:ℂ)‖ ≤ 1 + QaI I + 2 * ∑ i: I, ‖i.val‖
      have hp: 0≤ ∑ i: I, ‖i.val‖ :=Qdz (fun i _=>QaL _)
      linarith [hnχsum x]
    · intro x hx
      rw [sub_eq_zero]
      have hh:=congrArg (fun t: ℝ=>(t:ℂ)) (heq x hx).1
      simpa using hh.symm
  have ht: eLpNorm (fun x=>s x - ∑ i,i.val * (χ i x:ℂ)) 2 ν < ε/2:=by
    apply hsmall Z hZ hZδ
    · apply s.measurable.aestronglyMeasurable.sub
      apply QdH
      exact QaE _ (fun i _=>
        continuous_const.mul (Complex.continuous_ofReal.comp (hχ i).1.continuous))
    · intro x
      have hh:=QcT (s x) (∑ i: I,i.val * (χ i x:ℂ))
      have hc: (0:ℝ) ≤ QaI I:=Qbb _
      change ‖s x - ∑ i: I,i.val * (χ i x:ℂ)‖ ≤ 1 + QaI I + 2 * ∑ i: I, ‖i.val‖
      linarith [hns x,hntagsum x]
    · intro x hx
      exact sub_eq_zero.mpr ((heq x hx).2.symm)
  refine ⟨s,χ,hχ,hd,hu.trans_le (by simpa only [ENNReal.add_halves] using (le_self_add: ε/2≤ ε/2+ε/2)),?_⟩
  calc
    eLpNorm (fun x=>R x - ∑ i,i.val * (χ i x:ℂ)) 2 ν=
      eLpNorm ((R - ⇑s) + (fun x=>s x - ∑ i,i.val * (χ i x:ℂ))) 2 ν:=by
        congr 1; funext x; simp
    _≤ eLpNorm (R-⇑s) 2 ν + eLpNorm (fun x=>s x - ∑ i,i.val * (χ i x:ℂ)) 2 ν:=
      eLpNorm_add_le (hR.1.sub s.aestronglyMeasurable) (by
        apply s.measurable.aestronglyMeasurable.sub
        exact (QaE _ (fun i _=>continuous_const.mul
          (Complex.continuous_ofReal.comp (hχ i).1.continuous))).aestronglyMeasurable) (by norm_num)
    _ < ε/2 + ε/2:=ENNReal.add_lt_add hs ht
    _= ε:=ENNReal.add_halves ε
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
namespace PkT
lemma rK {X: Type*} [Qas X]
    {μ: Measure X} {F g: X→ ℂ} (hF: Qai F) (hg: Qai g) :
    eLpNorm g 2 (mE μ F) = eLpNorm (fun x=>g x * F x) 2 μ:=by
  change eLpNorm g 2 (mE μ F) = eLpNorm (g * F) 2 μ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num: (2:ℝ≥0∞) ≠ 0)
    (by norm_num: (2:ℝ≥0∞) ≠ ∞),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num: (2:ℝ≥0∞) ≠ 0)
    (by norm_num: (2:ℝ≥0∞) ≠ ∞)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  change (∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂μ.withDensity (fun x=>(‖F x‖₊ ^ 2:ℝ≥0∞))) = _
  rw [lintegral_withDensity_eq_lintegral_mul μ (hF.nnnorm.coe_nnreal_ennreal.pow_const 2)
    (hg.enorm.pow_const _)]
  apply lintegral_congr
  intro x
  simp [Pi.mul_apply,QbH,enorm_eq_nnnorm,QaT]
lemma jV {X: Type*} [Qas X]
    {μ: Measure X} {F: X→ ℂ} (hF: MemLp F 2 μ) : IsFiniteMeasure (mE μ F) :=by
  apply isFiniteMeasure_withDensity
  have hf:=(hasFiniteIntegral_iff_norm _).1
    (hF.integrable_norm_pow (by norm_num: (2: ℕ) ≠ 0)).hasFiniteIntegral
  simpa only [Qav,abs_pow,abs_norm,ENNReal.ofReal_pow (QaL _),
    ofReal_norm,enorm_eq_nnnorm,ENNReal.coe_pow] using hf.ne
theorem rN (μ: Measure (ℝ × Qaa))
    {F H: ℝ × Qaa→ ℂ} (hFm: Qai F) (hHm: Qai H)
    (hF: MemLp F 2 μ) (hH: MemLp H 2 μ)
    (hzero: ∀ᵐ x ∂μ,F x= 0→ H x= 0)
    {U: Set (ℝ × Qaa)} (hU: Qao U)
    (hsupp: ∀ᵐ x ∂μ,x ∉ U→ F x= 0) {ε: ℝ≥0∞} (hε: ε ≠ 0) :
    ∃ s: SimpleFunc (ℝ × Qaa) ℂ,
    ∃ χ: ↥s.range→ ℝ × Qaa→ ℝ,
      (∀ i,xA (χ i) ∧ Qaj (χ i) ∧ Qak (χ i) ⊆ U∧
        ∀ x,0≤ χ i x∧ χ i x≤ 1) ∧
      QaH (fun i j=>Qar (Qak (χ i)) (Qak (χ j))) ∧
      eLpNorm (fun x=>F x - ∑ i, (χ i x:ℂ)*F x) 2 μ < ε∧
      eLpNorm (fun x=>H x - ∑ i,i.val * ((χ i x:ℂ)*F x)) 2 μ < ε:=by
  let:=jV hF
  have hν: mE μ F Uᶜ= 0:=by
    rw [mE,withDensity_apply _ hU.measurableSet.compl]
    calc
      _= ∫⁻ x, (0: ℝ≥0∞) ∂μ.restrict Uᶜ:=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hsupp,ae_restrict_mem hU.measurableSet.compl] with x hx hxu
        simp [hx hxu]
      _= 0:=lintegral_zero
  have hR:=nd hFm hHm hH hzero
  obtain ⟨s,χ,hχ,hd,hu,ht⟩ :=qP (mE μ F) hR hU hν hε
  have hc: ∀ i,Qai (fun x=>(χ i x:ℂ)) :=fun i=>
    Complex.measurable_ofReal.comp (hχ i).1.continuous.measurable
  have hsum: Qai (fun x=> ∑ i, (χ i x:ℂ)) :=QcF _ (fun i _=>hc i)
  have htsum: Qai (fun x=> ∑ i,i.val * (χ i x:ℂ)) :=
    QcF _ (fun i _=>measurable_const.mul (hc i))
  rw [rK (g:=fun x=>(1: ℂ) - ∑ i, (χ i x:ℂ)) hFm (measurable_const.sub hsum)] at hu
  rw [rK (g:=fun x=>H x / F x - ∑ i,i.val * (χ i x:ℂ)) hFm ((hHm.div hFm).sub htsum)] at ht
  refine ⟨s,χ,hχ,hd,?_,?_⟩
  · convert hu using 1
    congr 1; funext x
    simp only [sub_mul,QaZ,Qcr]
  · rw [← eLpNorm_congr_ae (show (fun x=>(H x/F x - ∑ i,i.val*(χ i x:ℂ))*F x) =ᵐ[μ]
      (fun x=>H x - ∑ i,i.val*((χ i x:ℂ)*F x)) from ?_)]
    · exact ht
    · filter_upwards [db hzero] with x hx
      simp only [sub_mul,hx,Qcr,QbU]
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
namespace PkT
def xD (o: ℝ) : Measure (ℝ × Qaa) :=
  (volume.restrict (Ioc o (o+1))).prod zA
def yD (p: ℝ × Qaa) : Qaa × Qaa:=(p.1,p.2)
def jF (o: ℝ) (p: Qaa × Qaa) : ℝ × Qaa:=
  (kE o p.1,p.2)
lemma eF (o: ℝ) :
    MeasurePreserving yD (xD o) pA:=by
  have h: MeasurePreserving (fun x: ℝ=>(x: Qaa))
      (volume.restrict (Ioc o (o+1))) zA:=by
    simpa [zA,QcS] using QeG 1 o
  exact h.prod (MeasurePreserving.id zA)
lemma rL (o: ℝ) : Qai (jF o) :=
  ((sZ o).comp QaV).prodMk measurable_snd
lemma lJ (o: ℝ) (p: Qaa × Qaa) :
    yD (jF o p) = p:=by
  simp [yD,jF,gU]
lemma oR (o: ℝ) :
    (jF o ∘ yD) =ᵐ[xD o] id:=by
  have hh: ∀ᵐ x ∂volume.restrict (Ioc o (o+1)),x ∈ Ioc o (o+1) :=
    ae_restrict_mem Qcm
  have hm: ∀ᵐ p ∂xD o,p.1 ∈ Ioc o (o+1) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage QaV)).2
      (hh.mono (fun x hx=>Qbe (fun _y: Qaa=>hx)))
  filter_upwards [hm] with x hx
  simp only [Qbs,yD,jF,id_eq]
  congr 1
  exact zc hx
lemma uO (o: ℝ) :
    MeasurePreserving (jF o) pA (xD o) :=by
  refine ⟨rL o,?_⟩
  rw [← (eF o).map_eq,
    Measure.map_map (rL o) (eF o).measurable,
    Measure.map_congr (oR o),Measure.map_id]
lemma nU (o: ℝ) (f: ℝ × Qaa→ ℂ)
    (hf: AEStronglyMeasurable f (xD o)) :
    eLpNorm (f ∘ jF o) 2 pA= eLpNorm f 2 (xD o) :=
  eLpNorm_comp_measurePreserving hf (uO o)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace PkT
lemma bd (o: ℝ) (u: Qaa) : kE o u ∈ Ioc o (o+1) :=
  ((QdT 1 o) u).property
lemma bX {χ: ℝ × Qaa→ ℝ} {o: ℝ}
    (hs: support χ ⊆ Ioo o (o+1) ×ˢ univ) (p: Qaa × Qaa) :
    oC χ p= χ (kE o p.1,p.2) :=by
  have hh:=tN hs (bd o p.1) p.2
  simpa only [gU] using hh
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace PkT
lemma tZ (o: ℝ) :
    ∀ᵐ p ∂xD o,p ∈ Ioo o (o+1) ×ˢ (univ: Set Qaa) :=by
  have hh: ∀ᵐ x ∂volume.restrict (Ioc o (o+1)),x ∈ Ioo o (o+1) :=by
    filter_upwards [ae_restrict_mem Qcm,
      ae_restrict_of_ae (volume.ae_ne (o+1))] with x hx hn
    exact ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩
  apply (Measure.ae_prod_iff_ae_ae (isOpen_Ioo.prod QdF).measurableSet).2
  filter_upwards [hh] with x hx
  exact .of_forall fun _=> ⟨hx,mem_univ _⟩
theorem mK (o: ℝ)
    {F H: Qaa × Qaa→ ℂ} (hFm: Qai F) (hHm: Qai H)
    (hF: MemLp F 2 pA) (hH: MemLp H 2 pA)
    (hzero: ∀ᵐ x ∂pA,F x=0→ H x=0)
    {ε: ℝ≥0∞} (hε: ε ≠ 0) :
    ∃ s: SimpleFunc (ℝ × Qaa) ℂ,
    ∃ χ: ↥s.range→ ℝ × Qaa→ ℝ,
      (∀ i,xA (χ i) ∧ Qaj (χ i) ∧
        Qak (χ i) ⊆ Ioo o (o+1) ×ˢ univ∧ ∀ x,0≤ χ i x∧ χ i x≤ 1) ∧
      QaH (fun i j=>Qar (Qak (χ i)) (Qak (χ j))) ∧
      eLpNorm (fun x=>F x - ∑ i, (oC (χ i) x:ℂ)*F x) 2 pA < ε∧
      eLpNorm (fun x=>H x - ∑ i,i.val*((oC (χ i) x:ℂ)*F x)) 2 pA < ε:=by
  let π:=yD
  have hπ:=eF o
  have hFm' :=hFm.comp hπ.measurable
  have hHm' :=hHm.comp hπ.measurable
  have hF' :=hF.comp_measurePreserving hπ
  have hH' :=hH.comp_measurePreserving hπ
  obtain ⟨s,χ,hχ,hd,hu,ht⟩ :=rN (xD o)
    hFm' hHm' hF' hH' (hπ.quasiMeasurePreserving.ae hzero)
    (isOpen_Ioo.prod QdF)
    ((tZ o).mono (fun x hx hn=>False.elim (hn hx))) hε
  simp only [comp_apply] at hu ht
  have hχsupp i: support (χ i) ⊆ Ioo o (o+1) ×ˢ univ:=Qaq (χ i) |>.trans (hχ i).2.2.1
  have hcm i: Qai (χ i) :=(hχ i).1.continuous.measurable
  have hum: AEStronglyMeasurable (fun x=>F (yD x)-∑ i, (χ i x:ℂ)*F (yD x))
      (xD o) :=
    (hFm'.sub (QcF _ (fun i _=>(Complex.measurable_ofReal.comp (hcm i)).mul hFm'))).aestronglyMeasurable
  have htm: AEStronglyMeasurable (fun x=>H (yD x)-∑ i,i.val*((χ i x:ℂ)*F (yD x)))
      (xD o) :=
    (hHm'.sub (QcF _ (fun i _=>measurable_const.mul
      ((Complex.measurable_ofReal.comp (hcm i)).mul hFm')))).aestronglyMeasurable
  have he i x: χ i (jF o x) = oC (χ i) x:=
    (bX (hχsupp i) x).symm
  refine ⟨s,χ,hχ,hd,?_,?_⟩
  · rw [← nU o _ hum] at hu
    simpa only [Qbw,lJ,he] using hu
  · rw [← nU o _ htm] at ht
    simpa only [Qbw,lJ,he] using ht
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace PkT
lemma uZ {ι κ: Type*} [Qan ι] [Qan κ]
    (F: aA ι) (e: κ ≃ ι) :
    cA (F.reindex e).m (F.reindex e).A= cA F.m F.A:=by
  funext x
  exact e.sum_comp (fun i=>kA (F.m i) (F.A i) x)
lemma iT {ι κ: Type*} [Qan ι] [Qan κ]
    (F: aA ι) (e: κ ≃ ι) (b: ι→ ℂ) :
    (fun x=> ∑ i,b (e i)*kA ((F.reindex e).m i) ((F.reindex e).A i) x) =
      fun x=> ∑ i,b i*kA (F.m i) (F.A i) x:=by
  funext x
  exact e.sum_comp (fun i=>b i*kA (F.m i) (F.A i) x)
theorem tQ {ι: Type} [Qan ι]
    (F: aA ι) (hi: Injective F.m)
    {τ: ι→ ι} (hr: F.Reflection τ)
    (H: ι→ Qaa × Qaa→ ℂ)
    (hHm: ∀ i,Qai (H i)) (hHl: ∀ i,MemLp (H i) 2 pA)
    (hHr: ∀ i p,H (τ i) p=conj (H i p))
    (hzero: ∀ i, ∀ᵐ p ∂pA,F.A i p=0→ H i p=0)
    {δ ε: ℝ} (hg: F.qD δ) (hε: 0 < ε) :
    ∃ n: ℕ, ∃ G: aA (Fin n), ∃ σ: Fin n→ Fin n, ∃ b: Fin n→ ℂ,
      G.V=F.V∧ G.qD δ∧ Involutive σ∧ G.Reflection σ∧
      (∀ i,b (σ i)=conj (b i)) ∧
      (∀ i j,i ≠ j→ G.m i=G.m j→ Qar (G.qB i) (G.qB j)) ∧
      mA (cA F.m F.A) (cA G.m G.A) < ε∧
      mA (cA F.m H) (fun x=> ∑ i,b i*kA (G.m i) (G.A i) x) < ε:=by
  classical
  have hFl i: MemLp (F.A i) 2 pA:=(F.jA i).memLp_of_hasCompactSupport
    (Qap _)
  let η:=(ε/2)/(QaI (sC F.m)+1)
  have hη: 0 < η:=by dsimp [η]; positivity
  have ht (i: sC F.m) :=mK F.o
    (F.jA i.val).measurable (hHm i.val) (hFl i.val) (hHl i.val)
    (hzero i.val) ((ENNReal.ofReal_pos.mpr hη).ne')
  choose s χ hχ hd hFe hHe using ht
  let J: sC F.m→ Type:=fun i=> ↥(s i).range
  let (i: sC F.m) : Qan (J i) :=inferInstanceAs (Qan ↥(s i).range)
  have hcs: ∀ k,xA (gC F J χ k) :=by
    intro k; cases k with
    | inl p=>exact (hχ p.1 p.2).1
    | inr p=>exact (hχ p.1 p.2).1
  have hcc: ∀ k,Qaj (gC F J χ k) :=by
    intro k; cases k with
    | inl p=>exact (hχ p.1 p.2).2.1
    | inr p=>exact (hχ p.1 p.2).2.1
  have hss: ∀ k,support (gC F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ:=by
    intro k; cases k with
    | inl p=>exact (Qaq _).trans (hχ p.1 p.2).2.2.1
    | inr p=>exact (Qaq _).trans (hχ p.1 p.2).2.2.1
  let G₀:=F.iF (lE F J τ) (gC F J χ) hcs hcc hss
  let b₀: rG F J→ ℂ:=mM F J (fun _ j=>j.val)
  let e: Fin (QaI (rG F J)) ≃ rG F J:=(Qct _).symm
  let G:=G₀.reindex e
  let σ: Fin (QaI (rG F J)) → Fin (QaI (rG F J)) :=
    fun i=>e.symm (e i).swap
  have heσ i: e (σ i)=(e i).swap:=e.apply_symm_apply _
  have hσ: Involutive σ:=by intro i; simp only [σ,Equiv.apply_symm_apply,Sum.swap_swap,Qeu]
  have hr₀: G₀.Reflection Sum.swap:=cb hr hcs hcc hss
  have hd₀:=fT hi hr hcs hcc hss hd
  have hv: cA G.m G.A= cA G₀.m G₀.A:=uZ G₀ e
  have htv: (fun x=> ∑ i,b₀ (e i)*kA (G.m i) (G.A i) x) =
      (fun x=> ∑ i,b₀ i*kA (G₀.m i) (G₀.A i) x) :=iT G₀ e b₀
  refine ⟨_,G,σ,b₀ ∘ e,rfl,hg,hσ,G₀.ab hr₀ heσ,?_,?_,?_,?_⟩
  · intro i
    exact (congrArg b₀ (heσ i)).trans (ec F J _ (e i))
  · intro i j hij hm
    exact hd₀ (e i) (e j) (fun h=>hij (e.injective h)) hm
  · rw [hv,aX hr hcs hcc hss,
        dT F.nonzero (hr.nZ hi) hr.index hr.bG]
    apply aK τ (fun i=>hFl i.val) _ hε hFe
    intro i
    apply QeW _ (Qap _)
    exact QaE _ (fun j _=>
      (Complex.continuous_ofReal.comp (rF (hχ i j).1 (hχ i j).2.1)).mul
        (F.jA i.val))
  · change mA _ (fun x=> ∑ i,b₀ (e i)*kA (G.m i) (G.A i) x) < ε
    rw [htv,cP hr hcs hcc hss,
      dT F.nonzero (hr.nZ hi) hr.index hHr]
    apply aK τ (fun i=>hHl i.val) _ hε hHe
    intro i
    apply QeW _ (Qap _)
    exact QaE _ (fun j _=>continuous_const.mul
      ((Complex.continuous_ofReal.comp (rF (hχ i j).1 (hχ i j).2.1)).mul
        (F.jA i.val)))
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate
namespace PkT
lemma wY {f g: dA→ ℂ}
    (hf: MemLp f 2 fA) (hg: MemLp g 2 fA) (c: ℂ) :
    mA f (fun x=>f x+c*g x) = ‖c‖*‖hg.toLp g‖ :=by
  change mA f (f+c • g) = _
  rw [cC hf (hf.add (hg.const_smul c)),MemLp.toLp_add,
    MemLp.toLp_const_smul]
  · simp only [sub_add_cancel_left,norm_neg,norm_smul]
  · exact hg
  · exact hf
  · exact hg.const_smul c
namespace aA
variable {ι κ: Type*} [Qan ι] [Qan κ]
lemma iO (F: aA ι) (H: aA κ) {δ: ℝ}
    (hδ: 0≤ δ) (hgF: F.qD δ) (hgH: H.qD δ) (hV: H.V=F.V)
    (a b: ℂ) :
    (fun x=> ∑ i,QbL (fun _=>a) (fun _=>b) i *
      kA ((F.append H hδ hgF hgH hV).m i) ((F.append H hδ hgF hgH hV).A i) x) =
      fun x=>a*cA F.m F.A x+b*cA H.m H.A x:=by
  funext x
  simp only [QeO,Qdf,Qdg,append,cA,QcJ]
lemma xY (F: aA ι) (a b: ι→ ℂ) (t: ℂ)
    (k: F.kM) (p: Qaa × Qaa) :
    (F.zJ (fun i=>a i+t*b i)).A k p=
      (F.zJ a).A k p+t*(F.zJ b).A k p:=by
  classical
  change (∑ i, (if F.m i=k.val then a i+t*b i else 0)*F.A i p) =
    (∑ i, (if F.m i=k.val then a i else 0)*F.A i p)+t*∑ i, (if F.m i=k.val then b i else 0)*F.A i p
  rw [QcJ,← Finset.sum_add_distrib]
  apply Qbg rfl
  intro i _
  split_ifs <;> ring
end aA
theorem pR {ι κ: Type} [Qan ι] [Qan κ]
    (F: aA ι) (H: aA κ) {δ: ℝ}
    (hδ: 0≤ δ) (hgF: F.qD δ) (hgH: H.qD δ) (hV: H.V=F.V)
    (τ: ι→ ι) (σ: κ→ κ) (hτ: Involutive τ) (hσ: Involutive σ)
    (hrF: F.Reflection τ) (hrH: H.Reflection σ)
    {ε: ℝ} (hε: 0 < ε) :
    ∃ n: ℕ, ∃ G: aA (Fin n), ∃ ρ: Fin n→ Fin n, ∃ b: Fin n→ ℂ,
      G.V=F.V∧ G.qD δ∧ Involutive ρ∧ G.Reflection ρ∧
      (∀ i,b (ρ i)=conj (b i)) ∧
      (∀ i j,i ≠ j→ G.m i=G.m j→ Qar (G.qB i) (G.qB j)) ∧
      mA (cA F.m F.A) (cA G.m G.A) < ε∧
      mA (cA H.m H.A) (fun x=> ∑ i,b i*kA (G.m i) (G.A i) x) < ε:=by
  classical
  let U:=F.append H hδ hgF hgH hV
  let a: ι ⊕ κ→ ℂ:=QbL (fun _=>1) (fun _=>0)
  let b: ι ⊕ κ→ ℂ:=QbL (fun _=>0) (fun _=>1)
  let B:=U.zJ a
  let C:=U.zJ b
  let r: ι ⊕ κ→ ι ⊕ κ:=Sum.map τ σ
  have hr: U.Reflection r:=F.pb H hδ hgF hgH hV hrF hrH
  have hri: Involutive r:=by
    intro i; cases i with
    | inl i=>exact congrArg Sum.inl (hτ i)
    | inr i=>exact congrArg Sum.inr (hσ i)
  have ha: ∀ i,a (r i)=conj (a i) :=by intro i; cases i <;> simp [a,r]
  have hb: ∀ i,b (r i)=conj (b i) :=by intro i; cases i <;> simp [b,r]
  have hcv: cA C.m C.A= cA H.m H.A:=by
    rw [U.tY b,F.iO H hδ hgF hgH hV]
    simp only [zero_mul,QaZ,Qba]
  have hbl i: MemLp (B.A i) 2 pA:=(B.jA i).memLp_of_hasCompactSupport
    (Qap _)
  have hcl i: MemLp (C.A i) 2 pA:=(C.jA i).memLp_of_hasCompactSupport
    (Qap _)
  have hFl: MemLp (cA F.m F.A) 2 fA:=yA
    (fun i=>(F.jA i).memLp_of_hasCompactSupport (Qap _))
  have hHl: MemLp (cA H.m H.A) 2 fA:=yA
    (fun i=>(H.jA i).memLp_of_hasCompactSupport (Qap _))
  let M:= ‖hHl.toLp (cA H.m H.A)‖+1
  have hM: 0 < M:=by dsimp [M]; positivity
  obtain ⟨t,ht,htε,htz⟩ :=rQ pA
    (fun i=>(B.jA i).measurable) (fun i=>(C.jA i).measurable)
    (QbJ (half_pos hε) hM)
  let D:=U.zJ (fun i=>a i+(t:ℂ)*b i)
  have hD: D.Reflection (U.pc hr) :=U.bT hri hr (by
    intro i; simp only [ha,hb,map_add,QbO,QdA])
  have hC: C.Reflection (U.pc hr) :=U.bT hri hr hb
  have hz i: ∀ᵐ p ∂pA,D.A i p=0→ C.A i p=0:=by
    simpa only [D,U.xY] using htz i
  obtain ⟨n,G,ρ,q,hGV,hGg,hρ,hrG,hq,hd,hDG,hCG⟩ :=tQ D
    (U.rb _) hD C.A (fun i=>(C.jA i).measurable)
    hcl hC.bG hz (U.jd _ (F.md H hδ hgF hgH hV)) (half_pos hε)
  have hDv: cA D.m D.A= fun x=>cA F.m F.A x+(t:ℂ)*cA H.m H.A x:=by
    rw [U.tY]
    have he: (fun i=>a i+(t:ℂ)*b i) = QbL (fun _=>1) (fun _=>(t:ℂ)) :=by
      funext i; cases i <;> simp [a,b]
    simp_rw [Qcs he]
    rw [F.iO H hδ hgF hgH hV]
    simp only [QaZ]
  have hDt: mA (cA F.m F.A) (cA D.m D.A) < ε/2:=by
    rw [hDv,wY hFl hHl,QbQ,Qav,QaD ht]
    have hh:=(lt_div_iff₀ hM).mp htε
    have hn:=QaL (hHl.toLp (cA H.m H.A))
    dsimp only [M] at hh
    nlinarith
  refine ⟨n,G,ρ,q,hGV,hGg,hρ,hrG,hq,hd,?_,?_⟩
  · have hDl: MemLp (cA D.m D.A) 2 fA:=yA (fun i=>(D.jA i).memLp_of_hasCompactSupport
      (Qap _))
    have hGl: MemLp (cA G.m G.A) 2 fA:=yA (fun i=>(G.jA i).memLp_of_hasCompactSupport
      (Qap _))
    exact (cH hFl hDl hGl).trans_lt (by linarith)
  · change mA (cA C.m C.A) _ < ε/2 at hCG
    rw [hcv] at hCG
    exact hCG.trans (by linarith)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace PkT
structure yC where
  Index: Type
  finite: Qan Index
  data: aA Index
  neg: Index→ Index
  me: Involutive neg
  vc: data.Reflection neg
instance  (x: yC) : Qan x.Index:=x.finite
namespace yC
variable (F: yC)
def vector: dA→ ℂ:=cA F.data.m F.data.A
def density: Qaa→ ℝ:=fun z=> ∑ i,F.data.jB i z
lemma sb: Qac F.vector:=
  QaE _ (fun i _=>eC (F.data.jA i))
lemma nM: MemLp F.vector 2 fA:=
  F.sb.memLp_of_hasCompactSupport (Qap _)
lemma density_nonneg (z: Qaa) : 0≤ F.density z:=
  Qdz (fun i _=>F.data.wD i z)
lemma oM: Integrable F.density zA:=
  integrable_finsetSum _ (fun i _=>F.data.tD i)
end yC
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma vZ {p q r: Qaa→ ℝ}
    (hp: Integrable p zA) (hq: Integrable q zA) (hr: Integrable r zA) :
    (∫ z, |p z-r z| ∂zA) ≤ (∫ z, |p z-q z| ∂zA)+(∫ z, |q z-r z| ∂zA) :=by
  calc
    _≤ ∫ z, |p z-q z|+|q z-r z| ∂zA:=
      integral_mono (hp.sub hr).abs (((hp.sub hq).abs).add ((hq.sub hr).abs))
        (fun z=>abs_sub_le (p z) (q z) (r z))
    _= _:=integral_add (hp.sub hq).abs (hq.sub hr).abs
end PkT
end
end
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace PkT
def xd: sP ≃ᵐ dA:=
  (MeasurableEquiv.piFinSuccAbove (fun _: Fin 3=>Qaa) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Qaa)
      (MeasurableEquiv.piFinTwo (fun _: Fin 2=>Qaa)))
lemma zd (x: sP) : xd x= (x 0,x 1,x 2) :=rfl
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
namespace qF
variable {ι: Type*} {F: aA ι} (s: qF F)
lemma core_eq (i: gA s.S) : s.final.core i=
    Qak (pE s.S s.cE.ψ s.χ F.m (s.fD.H s.n) F.A s.n i) :=by
  unfold aA.core
  rw [s.lift]
  congr 1
  funext x
  simp only [pB,pE,fourier_eval_zero,QaN]
theorem qc [Qan ι]
    (hd: QaH (fun i j=>Qar (Qak (s.χ i).uncurry) (Qak (s.χ j).uncurry)))
    {τ: gA s.S→ gA s.S}
    (hτ: Involutive τ) (hr: s.final.Reflection τ) :
    ∃ c: ℕ,0 < c∧ (∀ x: ℝ, (c:ℝ)+s.final.V x ≠ 0) ∧
      ∃ ξ: gA s.S→ ℝ→ ℝ,
        (∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (ξ i) ∧ Qaj (ξ i) ∧
          ξ i 0= 0∧ (∀ x,0≤ ξ i x∧ ξ i x≤ 1) ∧
          ∀ (C: Set ℝ) a x,bA C
            (fun t=>(s.final.m i:ℝ)*((c:ℝ)+s.final.V t)) (s.final.A₀ i a) x ≠ 0→ ξ i x= 1) ∧
        QaH (fun i j=>Qar (Qak (ξ i)) (Qak (ξ j))) ∧
        ∀ i x,ξ (τ i) x= ξ i (-x) :=by
  classical
  have hφi: InjOn (fun x: ℝ=>s.final.periodic.lift (x:Qaa))
      (Ioo s.δ (1-s.δ)) :=by
    change InjOn s.final.V (Ioo s.δ (1-s.δ))
    apply StrictMonoOn.injOn
    apply QcY (convex_Ioo _ _) s.final.lB.continuous.continuousOn
    intro x hx
    exact s.good.2.2.2 x (Qbo hx)
  obtain ⟨c,hc,h0,ξ,_T,hξ,hξd,_hT0,_hTd,_hTexact⟩ :=oN
    s.S s.cE.ψ s.χ F.m (s.fD.H s.n) F.A s.n s.nonzero s.cE.tG
      (Ioo s.δ (1-s.δ)) s.cE.cK hd s.final.periodic.lift s.final.cI hφi
  let η: gA s.S→ ℝ→ ℝ:=fun i x=>ξ i x*ξ (τ i) (-x)
  have hsub i: Qak (η i) ⊆ Qak (ξ i) :=tsupport_mul_subset_left
  have hξone i {x: ℝ} (hx: x ∈ (fun t=>(s.final.m i:ℝ)*((c:ℝ)+s.final.V t)) ''
      s.final.core i) : ξ i x= 1:=by
    have hh:=(hξ i).2.2.2.2 x
    rw [s.core_eq,s.mode] at hx
    exact (hh hx).self_of_nhds
  refine ⟨c,hc,h0,η,fun i=> ⟨(hξ i).1.mul ((hξ (τ i)).1.comp contDiff_neg),
    (hξ i).2.1.mul_right,?_,?_,?_⟩,?_,?_⟩
  · simp only [η,(hξ i).2.2.1,zero_mul]
  · intro x
    exact ⟨Qbq ((hξ i).2.2.2.1 x).1 ((hξ (τ i)).2.2.2.1 (-x)).1,
      (Qdq ((hξ i).2.2.2.1 x).2 ((hξ (τ i)).2.2.2.1 (-x)).2
        ((hξ (τ i)).2.2.2.1 (-x)).1 zero_le_one).trans (by norm_num)⟩
  · intro C a x hx
    have hm:=mF (s.final.ga s.gX i a) hx
    have hrm: -x ∈ (fun t=>(s.final.m (τ i):ℝ)*((c:ℝ)+s.final.V t)) '' s.final.core (τ i) :=by
      rcases hm with ⟨t,ht,he⟩
      refine ⟨t,(hr.core i).symm ▸ ht,?_⟩
      simp only [hr.index,QbZ,neg_mul,he]
    simp only [η,hξone i hm,hξone (τ i) hrm,QaN]
  · intro i j hij
    exact (hξd hij).mono (hsub i) (hsub j)
  · intro i x
    simp only [η,hτ i,Qbz,QaT]
end qF
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma cX {f: ℝ→ ℝ} (hf: Qaj f) :
    Qaj (fun p: ℝ × Qaa=>f p.1) :=by
  apply (hf.prod QbB).of_isClosed_subset (Qbh _)
  apply Qbn _ (hf.isClosed.prod QdN)
  intro p hp
  exact ⟨Qaq f hp,mem_univ _⟩
theorem uQ {ι: Type} [Qan ι]
    (F: aA ι)
    (hd: ∀ i j,i ≠ j→ F.m i= F.m j→ Qar (F.qB i) (F.qB j))
    (τ: ι→ ι) (hτ: Involutive τ) (hr: F.Reflection τ)
    (Q: dD) (frame: fB)
    {ε κ ζ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) (hζ: 0 < ζ) :
    ∃ s: qF F, ∃ t: qF s.final,
      Injective t.final.m∧ t.δ < κ∧
      (∃ τT: gA t.S→ gA t.S,
        Involutive τT∧ t.final.Reflection τT∧ ∀ i, (τT i).1.1= τ i.1.1) ∧
      Q.kK ζ frame F.V (t.bP (s.bP frame)) t.final.V∧
      ∀ i,dB (kA (F.m i) (F.A i))
        (rC t.final i ∘ s.kD.trans t.kD) < ε∧
        (∫ z, |qE t.final i z-F.jB i z| ∂zA) < ε:=by
  classical
  obtain ⟨c,hc,h0,χ,hχ,hχd,hχr⟩ :=aW F hd τ hτ hr
  obtain ⟨s,hsχ,_hsc,_hsδ,hjet1,hs⟩ :=qL F hc h0 χ
    (fun i=>(hχ i).1) (fun i=>(hχ i).2.1) (fun i=>(hχ i).2.2.1)
    (fun i=>(hχ i).2.2.2.1) (fun i=>(hχ i).2.2.2.2) Q frame
    (show 0 < ε/8 by positivity) hκ (show 0 < ζ/2 by positivity)
  have hsd: QaH (fun i j=>Qar (Qak (s.χ i).uncurry) (Qak (s.χ j).uncurry)) :=by
    simpa only [hsχ] using hχd
  obtain ⟨τS,hτSroot,hτS,hrS⟩ :=s.reflection hr hτ (by simpa only [hsχ] using hχr)
  obtain ⟨d,hdpos,hd0,ξ,hξ,hξd,hξr⟩ :=s.qc hsd hτS hrS
  obtain ⟨e,he,hecard⟩ :=wW s.S (show 0 < ε/8 by positivity)
  obtain ⟨t,htχ,_htc,htδ,hjet2,ht⟩ :=qL s.final hdpos hd0
    (fun i x _=>ξ i x)
    (fun i=>(hξ i).1.comp QbE)
    (fun i=>cX (hξ i).2.1)
    (fun i _=>(hξ i).2.2.1) (fun i x _=>(hξ i).2.2.2.1 x)
    (fun i=>(hξ i).2.2.2.2) Q (s.bP frame) he hκ (show 0 < ζ/2 by positivity)
  have hTd: QaH (fun i j=>Qar (t.S i) (t.S j)) :=by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    obtain ⟨a,ha⟩ :=(t.indices i k).mp hki
    obtain ⟨b,hb⟩ :=(t.indices j k).mp hkj
    rw [htχ] at ha hb
    exact Set.disjoint_left.mp (hξd hij) (Qaq _ ha) (Qaq _ hb)
  have hTi: Injective t.final.m:=by
    intro i j hij
    apply tX hTd
    simpa only [t.mode] using hij
  obtain ⟨τT,hτTroot,hτT,hrT⟩ :=t.reflection hrS hτS (by
    intro i x a
    simpa only [htχ] using hξr i x)
  refine ⟨s,t,hTi,htδ,⟨τT,hτT,hrT,fun i=> ?_⟩,?_,fun i=> ?_⟩
  · rw [hτTroot,hτSroot]
  · exact (hjet1.trans hjet2).mono (by linarith)
  · have hphys: dB (mC s.final i)
        (rC t.final i ∘ t.kD) < ε/8:=
      fU s.final t.final (t.fD.pF t.n) i
        (fun j=>(ht j).1) (hecard i).2
    have hden: (∫ z, |qE t.final i z-wC s.final i z| ∂zA) < ε/8:=by
      apply eV t.final s.final.density s.final.pD i
        (fun j=> ?_) (hecard i).1
      simpa only [s.final.za s.gX] using (ht j).2
    constructor
    · have hb:=vX (eC (m:=F.m i) (F.jA i))
        ((rI s.final i).comp (bD (s.fD.pF s.n)))
        ((zS t.final i).comp
          ((bD (t.fD.pF t.n)).comp
            (bD (s.fD.pF s.n))))
      change dB (kA (F.m i) (F.A i)) (rC t.final i ∘ s.kD.trans t.kD) ≤
        2*dB (kA (F.m i) (F.A i)) (mC s.final i ∘ s.kD) +
        2*dB ((mC s.final i) ∘ s.kD)
          ((rC t.final i ∘ t.kD) ∘ s.kD) at hb
      have hchart:=ka (s.fD.pF s.n).measurable
        (mC s.final i) (rC t.final i ∘ t.kD)
      change dB (mC s.final i ∘ s.kD)
        ((rC t.final i ∘ t.kD) ∘ s.kD) = _ at hchart
      rw [hchart] at hb
      have hsphys: dB (kA (F.m i) (F.A i)) (mC s.final i ∘ s.kD) < ε/8:=(hs i).1
      linarith
    · have hb:=nH
        (nE (iS t.final i))
        (nE (eI s.final i))
        (F.tD i)
      linarith [(hs i).2]
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma tI {f: dA→ ℂ} (hf: Qac f) : MemLp f 2 fA:=
  hf.memLp_of_hasCompactSupport (Qap _)
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
namespace xC
variable {m: ℕ} (C: xC (Fin m))
def uK (x: dA) : ℂ:= ∑ r,C.vector r x
lemma tc (x: dA) :
    C.uK x= ∑ i,kA (C.vE.m i) (C.vE.A i) x:=by
  classical
  simp only [uK,vector,cJ]
  rw [QdD]
  simp
lemma kc (z: Qaa) :
    dN C.density z= ∑ i,C.vE.density i z:=by
  classical
  simp only [dN,density,yJ]
  rw [QdD]
  simp
lemma cY: Qac C.uK:=
  QaE _ (fun r _=>C.mJ r)
end xC
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
theorem kV {n: ℕ} (F: aA (Fin n))
    (hd: ∀ i j,i ≠ j→ F.m i= F.m j→ Qar (F.qB i) (F.qB j))
    (τ: Fin n→ Fin n) (hτ: Involutive τ) (hr: F.Reflection τ)
    (Q: dD) (frame: fB)
    {ε κ ζ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) (hζ: 0 < ζ) :
    ∃ C: xC (Fin n), ∃ α: Equiv.Perm dA, ∃ frame' : fB,
      Qac α∧ MeasurePreserving α fA fA∧
      frame'.kD= frame.kD.trans α∧ C.Reflection τ∧
      (∃ δ: ℝ,0 < δ∧ δ < 1/8∧ δ < κ∧ C.vE.qD δ) ∧
      Q.kK ζ frame F.V frame' C.vE.V∧
      ∀ i,dB (kA (F.m i) (F.A i)) (C.vector i ∘ α) < ε∧
        (∫ z, |C.density i z-F.jB i z| ∂zA) < ε:=by
  classical
  obtain ⟨s,t,hi,hδ,⟨τT,_hτT,hrT,hparent⟩,hjet,herr⟩ :=
    uQ F hd τ hτ hr Q frame hε hκ hζ
  let C: xC (Fin n) := {
    Index:=gA t.S
    finite:=inferInstance
    vE:=t.final
    injective:=hi
    gX:=t.gX
    color:=fun i=>i.1.1
    scale:=1
    td:=Qdx }
  have hv (i: Fin n) : C.vector i= rC t.final i:=by
    funext x
    change cJ t.final (id ∘ QcH ∘ QcH) i x= _
    rw [dc]
    simp
  have hp (i: Fin n) : C.density i= qE t.final i:=by
    funext z
    change yJ t.final (id ∘ QcH ∘ QcH) i z= _
    rw [ob]
    simp
  refine ⟨C,s.kD.trans t.kD,t.bP (s.bP frame),?_,?_,?_,?_,?_,hjet,?_⟩
  · exact (bD (t.fD.pF t.n)).comp
      (bD (s.fD.pF s.n))
  · exact (iC (t.fD.pF t.n).measurable).comp
      (iC (s.fD.pF s.n).measurable)
  · rfl
  · exact ⟨τT,hrT,hparent⟩
  · exact ⟨t.δ,t.je,t.ee,hδ,t.good⟩
  · intro i
    rw [hv,hp]
    exact herr i
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma dX {f g: dA→ ℂ} (b: ℂ) :
    dB (fun x=>b*f x) (fun x=>b*g x) = ‖b‖^2*dB f g:=by
  unfold dB
  simp_rw [← QbG,QaC,QbH]
  rw [integral_const_mul]
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma dY {f g: dA→ ℂ} (b: ℂ) :
    mA (fun x=>b*f x) (fun x=>b*g x) = ‖b‖*mA f g:=by
  rw [mA,dX,Real.sqrt_mul (Qaw _),QdJ (QaL _)]
  rfl
lemma iN {ι: Type*} [Qan ι] {f g: ι→ dA→ ℂ}
    (hf: ∀ i,Qac (f i)) (hg: ∀ i,Qac (g i))
    (b: ι→ ℂ) {r: ℝ} (hd: ∀ i,mA (f i) (g i) ≤ r) :
    mA (fun x=> ∑ i,b i*f i x) (fun x=> ∑ i,b i*g i x) ≤ (∑ i, ‖b i‖)*r:=by
  calc
    _≤ ∑ i,mA (fun x=>b i*f i x) (fun x=>b i*g i x) :=
      uR (fun i=>(continuous_const.mul (hf i)).memLp_of_hasCompactSupport (Qap _))
        (fun i=>(continuous_const.mul (hg i)).memLp_of_hasCompactSupport (Qap _))
    _≤ ∑ i, ‖b i‖*r:=by
      simp_rw [dY]
      exact Qcb (fun i _=>QaF (hd i) (QaL _))
    _= _:=(Qcr _ _ _).symm
theorem rP {n: ℕ} (F: aA (Fin n))
    (hd: ∀ i j,i ≠ j→ F.m i= F.m j→ Qar (F.qB i) (F.qB j))
    (τ: Fin n→ Fin n) (hτ: Involutive τ) (hr: F.Reflection τ)
    (b: Fin n→ ℂ) (Q: dD) (frame: fB)
    {ε κ ζ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) (hζ: 0 < ζ) :
    ∃ C: xC (Fin n), ∃ α: Equiv.Perm dA, ∃ frame' : fB,
      Qac α∧ MeasurePreserving α fA fA∧
      frame'.kD=frame.kD.trans α∧ C.Reflection τ∧
      (∃ δ: ℝ,0 < δ∧ δ < 1/8∧ δ < κ∧ C.vE.qD δ) ∧
      Q.kK ζ frame F.V frame' C.vE.V∧
      mA (cA F.m F.A) (C.uK ∘ α) < ε∧
      mA (fun x=> ∑ i,b i*kA (F.m i) (F.A i) x)
        ((fun x=> ∑ i,b i*C.vector i x) ∘ α) < ε∧
      (∫ z, |dN C.density z-(∑ i,F.jB i z)| ∂zA) < ε:=by
  classical
  let B: ℝ:=n+∑ i, ‖b i‖
  have hB: 0≤ B:=by dsimp [B]; positivity
  let r:=min (ε/(B+1)) 1
  have hrp: 0 < r:=lt_min (QbJ hε (by positivity)) Qdx
  have hr1: r≤ 1:=QcE _ _
  have hbr: (B+1)*r≤ ε:=by
    have hh:=(le_div_iff₀ (by positivity: 0 < B+1)).1 (QcG (ε/(B+1)) 1)
    dsimp [r]; nlinarith
  have hnr: (n:ℝ)*r < ε:=by
    have hn: (n:ℝ) ≤ B:=by dsimp [B]; exact QeI (Qdz (fun i _=>QaL _))
    nlinarith
  have htr: (∑ i, ‖b i‖)*r < ε:=by
    have hn: (∑ i, ‖b i‖) ≤ B:=by dsimp [B]; exact le_add_of_nonneg_left (Qbb _)
    nlinarith
  obtain ⟨C,α,frame',hαc,hαm,hfr,hCr,hgood,hjet,herr⟩ :=
    kV F hd τ hτ hr Q frame (sq_pos_of_pos hrp) hκ hζ
  have hdist (i: Fin n) : mA (kA (F.m i) (F.A i)) (C.vector i ∘ α) ≤ r:=
    ((la _ _ hrp).2 (herr i).1).le
  refine ⟨C,α,frame',hαc,hαm,hfr,hCr,hgood,hjet,?_,?_,?_⟩
  · have hh:=iN (fun i=>eC (F.jA i))
      (fun i=>(C.mJ i).comp hαc) (fun _=>(1:ℂ)) hdist
    simp only [QaZ,norm_one,Qdv,QdB,Fintype.card_fin,Qdw,QaN] at hh
    exact hh.trans_lt hnr
  · exact (iN (fun i=>eC (F.jA i))
      (fun i=>(C.mJ i).comp hαc) b hdist).trans_lt htr
  · have hh:=vL
      (fun i=>(C.pD i).integrable_of_hasCompactSupport (Qap _))
      (fun i=>F.tD i)
    have hsum:=Qcb (fun i (_: i ∈ (QbF: Finset (Fin n))) =>(herr i).2.le)
    simp only [Qdv,QdB,Fintype.card_fin,Qdw] at hsum
    refine (hh.trans hsum).trans_lt ?_
    have hn:=Qbb (α:= ℝ) n
    nlinarith
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
namespace PkT
lemma pM (x y: ℝ) : dist (x:Qaa) (y:Qaa) ≤ dist x y:=by
  rw [Qcl,Qcl,← Qce]
  exact QuotientAddGroup.norm_mk_le_norm
lemma yY (x y: Cover) : dist (qC x) (qC y) ≤ dist x y:=by
  change max (dist (x 0:Qaa) (y 0:Qaa))
    (max (dist (x 1:Qaa) (y 1:Qaa)) (dist (x 2:Qaa) (y 2:Qaa))) ≤ _
  exact max_le ((pM _ _).trans (dist_le_pi_dist x y 0))
    (max_le ((pM _ _).trans (dist_le_pi_dist x y 1))
      ((pM _ _).trans (dist_le_pi_dist x y 2)))
def dG (z: dA) : Cover:=
  ![kE 0 z.1,kE 0 z.2.1,kE 0 z.2.2]
lemma zY (z: dA) : qC (dG z)=z:=by
  change ((kE 0 z.1:Qaa),(kE 0 z.2.1:Qaa),(kE 0 z.2.2:Qaa))=z
  simp only [gU]
lemma eb (z: dA) : ‖dG z‖ ≤ 1:=by
  apply pi_norm_le_iff_of_nonneg zero_le_one |>.2
  intro i
  have h (w: Qaa) : ‖kE 0 w‖ ≤ 1:=by
    have hw:=((QdT 1 0) w).2
    change 0 < kE 0 w∧ kE 0 w≤ 0+1 at hw
    simpa only [Qav,QaD hw.1,Qba] using hw.2
  fin_cases i <;> exact h _
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
def cF (N: ℕ) : Finset (ℤ × ℕ) :=
  (Qci (-(N:ℤ)) N).product (Finset.range (N+1))
def sK (N: ℕ) : dD where
  size:=QaI ↥(cF N)
  sign i:=((Qct ↥(cF N)).symm i).val.1
  order i:=((Qct ↥(cF N)).symm i).val.2
  domain _:=Metric.closedBall (0:Cover) (N+1)
  od _:=isCompact_closedBall _ _
lemma aZ {N: ℕ} {k: ℤ} {d: ℕ} :
    (k,d) ∈ cF N ↔ k.natAbs≤ N∧ d≤ N:=by
  simp only [cF,Finset.product_eq_sprod,Finset.mem_product,Qcz,Finset.mem_range]
  omega
lemma eX {N: ℕ} {ε: ℝ} {F G: fB} {V W: ℝ→ ℝ} :
    (sK N).kK ε F V G W ↔
      ∀ k: ℤ,k.natAbs≤ N→ ∀ d: ℕ,d≤ N→ ∀ x: Cover, ‖x‖ ≤ (N:ℝ)+1 →
        dist (QaG ℝ d (G.mapLift W k) x)
          (QaG ℝ d (F.mapLift V k) x) ≤ ε:=by
  constructor
  · intro h k hk d hd x hx
    let j: ↥(cF N) := ⟨(k,d),aZ.mpr ⟨hk,hd⟩⟩
    let P (q: ℤ × ℕ) : Prop:= ∀ y: Cover, ‖y‖ ≤ (N:ℝ)+1 →
      dist (QaG ℝ q.2 (G.mapLift W q.1) y)
        (QaG ℝ q.2 (F.mapLift V q.1) y) ≤ ε
    have hh: P (((Qct ↥(cF N)).symm
        ((Qct ↥(cF N)) j)).val) :=by
      intro y hy
      exact h _ y (by simpa only [sK,Qda,QbX] using hy)
    have he: ((Qct ↥(cF N)).symm
        ((Qct ↥(cF N)) j)).val= (k,d) :=
      congrArg Subtype.val ((Qct ↥(cF N)).symm_apply_apply j)
    exact (Eq.mp (congrArg P he) hh) x hx
  · intro h i x hx
    let j:=(Qct ↥(cF N)).symm i
    have hj:=aZ.mp j.property
    exact h j.val.1 hj.1 j.val.2 hj.2 x
      (by simpa only [sK,Qda,QbX] using hx)
end PkT
end
end
end OAI
open MeasureTheory Function Set OAI.PkT
open scoped ContDiff ComplexConjugate
noncomputable section
namespace LocalPrep
def angle {V: ℝ→ ℝ} (p: Periodic V 1) (z: Qaa) : Qaa:=(p.lift z:Qaa)
private theorem graph (F: fB) {V: ℝ→ ℝ} (p: Periodic V 1) (k: ℤ) (x: Cover) :
 qC (F.mapLift V k x) = F.kD.symm (jD (angle p) k (F.kD (qC x))) :=by
  rw [fB.mapLift,Qbs,Qbs,F.cN]
  rw [← F.jO]
  congr 1
  change (((F.forward x 0+(k:ℝ)*V (F.forward x 1):ℝ):Qaa),
    (F.forward x 1:Qaa),(F.forward x 2:Qaa)) = _
  change (((F.forward x 0+(k:ℝ)*V (F.forward x 1):ℝ):Qaa),
    (F.forward x 1:Qaa),(F.forward x 2:Qaa)) =
    ((F.forward x 0:Qaa)+k • (V (F.forward x 1):Qaa),
      (F.forward x 1:Qaa),(F.forward x 2:Qaa))
  simp only [QbS,← QcR,Qdj]


theorem close {F G: fB} {V W: ℝ→ ℝ} (p: Periodic V 1) (q: Periodic W 1) {N: ℕ} {ε: ℝ}
 (hj: (sK N).kK ε F V G W) {k: ℤ} (hk: k.natAbs≤ N) (z: dA) :
 dist (G.kD.symm (jD (angle q) k (G.kD z))) (F.kD.symm (jD (angle p) k (F.kD z))) ≤ ε:=by
  have hx: ‖dG z‖ ≤ (N:ℝ)+1:=
    (eb z).trans (le_add_of_nonneg_left (Qbb N))
  have hh:=eX.mp hj k hk 0 (Nat.zero_le _) (dG z) hx
  have h0 (F: Cover→ Cover) :
      (continuousMultilinearCurryFin0 ℝ Cover Cover) (QaG ℝ 0 F (dG z)) =
        F (dG z) :=by simp
  have hd:=(continuousMultilinearCurryFin0 ℝ Cover Cover).dist_map
    (QaG ℝ 0 (G.mapLift W k) (dG z))
    (QaG ℝ 0 (F.mapLift V k) (dG z))
  rw [h0,h0] at hd
  rw [← hd] at hh
  have he:=(yY _ _).trans hh
  simpa only [graph G q,graph F p,zY] using he
end LocalPrep
end
open OAI.PkT MeasureTheory Function Set
open scoped ContDiff ComplexConjugate
open OAI.PkT MeasureTheory Function Set
open scoped ContDiff ComplexConjugate
namespace PairCut
noncomputable section
private theorem tagged {n} (C:xC (Fin n)) (b: Fin n→ ℂ) (x:dA) :
 (∑ i,b (C.color i)*kA (C.vE.m i) (C.vE.A i) x) = ∑ k,b k*C.vector k x:=by
 classical
 simp only [xC.vector,cJ,QcJ]
 rw [QdD]
 simp [mul_ite]
theorem refinePair: OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1.H2:=by
 classical
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1.H2]
 intro V p d f g b hd hd' hs hv ⟨I,fi,m,A,s,G,⟨nz,iv,idx,amp⟩,⟨l,u,r,hl,hu,hud,hr,hw,hA⟩,hf,hM⟩ ⟨J,fj,n,B,t,H,⟨nz',iv',idx',amp'⟩,⟨l',u',r',hl',hu',hud',hr',hw',hB⟩,hh,_⟩ N ε hε
 letI: Qan I:=fi
 letI: Qan J:=fj
 obtain ⟨inj,mb,nb,sp⟩ :=hM rfl
 let P: aA I:= ⟨m,nz,A,G,0,l,u,r,hd.trans hl.le,by linarith,hu,hr,fun i a x hx=>(hA i).2.2.1 a x (by simpa using hx),fun i=>(hA i).2.2.2.1,fun i=>(hA i).2.2.2.2.1,fun i=>(hA i).2.2.2.2.2.1,fun i=>(hA i).2.2.2.2.2.2.1,fun i=>(hA i).2.2.2.2.2.2.2.1,fun i=>(hA i).1,fun i=>(hA i).2.1,V,p,hs,hw⟩
 let F: yC:= ⟨I,inferInstance,P,s,iv,idx,amp,fun i=>(hA i).2.2.2.2.2.2.2.2⟩
 have hg: P.qD d:= ⟨rfl,hl,hud,hv⟩
 let Q: aA J:= ⟨n,nz',B,H,0,l',u',r',hd.trans hl'.le,by linarith,hu',hr',fun i a x hx=>(hB i).2.2.1 a x (by simpa using hx),fun i=>(hB i).2.2.2.1,fun i=>(hB i).2.2.2.2.1,fun i=>(hB i).2.2.2.2.2.1,fun i=>(hB i).2.2.2.2.2.2.1,fun i=>(hB i).2.2.2.2.2.2.2.1,fun i=>(hB i).1,fun i=>(hB i).2.1,V,p,hs,hw'⟩
 let F' : yC:= ⟨J,inferInstance,Q,t,iv',idx',amp',fun i=>(hB i).2.2.2.2.2.2.2.2⟩
 have hg' : Q.qD d:= ⟨rfl,hl',hud',hv⟩
 have ef: f=F.vector:=by funext x;simpa [F,P,yC.vector,cA,kA] using Qcs hf x
 have eg: g=F'.vector:=by funext x;simpa [F',Q,yC.vector,cA,kA] using Qcs hh x
 subst f; subst g
 have hdens: F.density=ᵐ[zA] b:=by
   have eq:=P.nG.symm.trans sp
   have ae:=(withDensity_eq_iff_of_sigmaFinite F.oM.aestronglyMeasurable.aemeasurable.ennreal_ofReal mb.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mp eq
   filter_upwards [ae] with z hz
   exact (ENNReal.ofReal_eq_ofReal_iff (F.density_nonneg z) (nb z)).mp hz
 let v:=mA F.vector 0
 have v0: 0≤v:=tR _ _
 let e:=min (ε/(4*(v+1))) 1
 have he: 0<e:=lt_min (QbJ hε (by positivity)) Qdx
 have he1: e≤1:=QcE _ _
 have heε: e*(4*(v+1))≤ε:=(le_div_iff₀ (by positivity)).mp (QcG _ _)
 obtain ⟨k,R,ρ,c,hRV,hRg,hρ,hRr,hc,hdR,hGR,hHR⟩ :=pR P Q hd hg hg' rfl s t iv iv' F.vc F'.vc he
 let R' : yC:= ⟨Fin k,inferInstance,R,ρ,hρ,hRr⟩
 change mA F.vector R'.vector < e at hGR
 change mA F'.vector (fun x=> ∑ i,c i*kA (R.m i) (R.A i) x) < e at hHR
 have hnR: mA R'.vector 0≤ v+e:=by
   have ht:=cH R'.nM F.nM MemLp.zero
   rw [qb R'.vector F.vector] at ht
   exact ht.trans (by dsimp [v];linarith)
 have hpR: (∫ z, |R'.density z-F.density z| ∂zA) ≤ (2*v+1)*e:=by
   have hh:=P.fW R hRV (by intro x i j hij hm; exact (hij (inj hm)).elim) (R.qN hdR)
   change (∫ z, |F.density z-R'.density z| ∂zA) ≤ (v+mA R'.vector 0)*mA F.vector R'.vector at hh
   simp_rw [abs_sub_comm (R'.density _) (F.density _)]
   exact hh.trans (Qdq (by linarith) hGR.le (tR _ _) (by positivity))
 obtain ⟨C,α,P',hα,hμ,hP,⟨t',ht,hcol⟩,⟨a,ha,ha8,hae,ho,hL,hH,hW⟩,hjet,hRC,hRb,hpC⟩ :=rP R hdR ρ hρ hRr c (sK N) fB.ident he hε hε
 let S:=C.vE
 refine ⟨C.Index,C.finite,S.m,S.A,S.A₀,t',c ∘ C.color,S.V,S.periodic,a,α,ha,lt_min hae ha8,S.lB,hW,C.injective,⟨S.nonzero,ht.nZ C.injective,ht.index,ht.bG⟩,⟨S.l,S.u,S.R,hL,S.lu,hH,S.bJ,S.fC,fun i=>⟨S.jA i,S.dC i,fun y x hx=>S.tC i y x (by simpa [S,ho] using hx),S.two i,S.continuous_lift i,S.continuous_deriv i,S.vD i,S.yB i,ht.lift i⟩⟩,fun i=>by simp only [comp_apply,hcol,hc],C.gX.2,C.gX.1,hα,hμ,?_,?_,?_,fun i=>⟨S.density i,S.pD i⟩,fun i=>⟨S.density_nonneg i,S.zV C.gX i⟩,?_⟩
 · intro k hk z
   rw [hRV] at hjet
   simpa only [LocalPrep.angle,jD,hP,fB.ident,Equiv.refl_trans,Equiv.refl_symm,Equiv.refl_apply] using LocalPrep.close p S.periodic hjet hk z
 · have ht:=cH F.nM R'.nM (tI (C.cY.comp hα))
   change mA R'.vector (C.uK ∘ α)<e at hRC
   have hb: mA F.vector (C.uK ∘ α)<ε:=by nlinarith [Qbq he.le v0]
   simpa [mA,dB,C.tc,kA,S,F,P,yC.vector,cA] using hb
 · have hc₁: Qac (fun x=>∑ i,c i*kA (R.m i) (R.A i) x) :=QaE _ (fun i _=>continuous_const.mul (eC (R.jA i)))
   have hc₂: Qac (fun x=>∑ i,c i*C.vector i x) :=QaE _ (fun i _=>continuous_const.mul (C.mJ i))
   have ht:=cH F'.nM (tI (show Qac (fun x=>∑ i,c i*kA (R.m i) (R.A i) x) from hc₁)) (tI (hc₂.comp hα))
   have hb: mA F'.vector ((fun x=>∑ i,c i*C.vector i x) ∘ α)<ε:=by nlinarith [Qbq he.le v0]
   simp only [mA,dB,Qbs,←tagged,kA,S,F',Q,yC.vector,cA] at hb ⊢
   simpa using hb
 · change (∫ z,|(∑i,S.density i z)-b z| ∂zA)<ε
   have eq: (∫ z,|(∑i,S.density i z)-b z| ∂zA)=(∫ z,|dN C.density z-F.density z| ∂zA) :=by
     apply integral_congr_ae
     filter_upwards [hdens] with z hz
     rw [←hz,C.kc]
   rw [eq]
   have hci: Integrable (dN C.density) zA:=integrable_finsetSum _ (fun i _=>(C.pD i).integrable_of_hasCompactSupport (Qap _))
   have ht:=vZ hci R'.oM F.oM
   change (∫z,|dN C.density z-R'.density z| ∂zA)<e at hpC
   nlinarith [Qbq he.le v0]
end
end PairCut
theorem OMA.solution : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1.H2 := PairCut.refinePair

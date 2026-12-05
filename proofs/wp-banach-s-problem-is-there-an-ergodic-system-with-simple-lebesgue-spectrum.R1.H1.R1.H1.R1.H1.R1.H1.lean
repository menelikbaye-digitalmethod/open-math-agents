import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. Modified packet-pair proof.
/- OpenAI ThreeTorus, openai/math @3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). Port with revised passage mass, joint-torus transfer and signal periodization and direct-shift fast averaging arguments. -/
open _root_ renaming UnitAddCircle → Qaa, ContDiff → Qab, Continuous → Qac, deriv → Qad, WithTop → Qae, Measurable → Qai, fourier → Qaj, HasCompactSupport → Qak, iteratedDeriv → Qal, tsupport → Qam, sq_nonneg → Qaq, MeasurableSpace → Qas, IsOpen → Qat, subset_tsupport → Qau, starRingEnd → Qav, mul_le_mul_of_nonneg_left → Qaw, fourierCoeff → Qax, norm_mul → Qay, continuous_fst → Qaz, abs_of_nonneg → QaA, abs_of_pos → QaB, smul_eq_mul → QaC, iteratedFDeriv → QaD, mul_one → QaE, abs_nonneg → QaF, Fintype → QaG, Summable → QaH, continuous_id → QaI, NormedAddCommGroup → QaJ, NormedSpace → QaK, sub_zero → QaL, norm_nonneg → QaM, IsCompact → QaN, le_max_left → QaQ, abs_mul → QaS, mul_comm → QaT, continuous_snd → QaU, UnitAddTorus → QaV, contDiff_const → QaW, one_mul → QaX, zero_add → QaY, le_max_right → QaZ, measurable_fst → Qba, MeasurableSet → Qbb, lt_of_le_of_lt → Qbc, contDiff_apply → Qbe, le_rfl → Qbf, isOpen_Ioo → Qbg, contDiff_fst → Qbh, continuous_const → Qbi, abs_div → Qbm, contDiff_id → Qbn, mul_pos → Qbo, one_smul → Qbp, HasDerivAt → Qbq, add_le_add → Qbr, neg_neg → Qbs, min_le_left → Qbu, le_top → Qbv, continuous_finsetSum → Qbw, le_abs_self → Qbx, abs_le → Qby, TendstoUniformly → Qbz, div_pos → QbA, min_le_right → QbD, HasDerivWithinAt → QbE, lt_min → QbG, mul_sub → QbJ, mul_pow → QbL, sub_eq_add_neg → QbM, mul_nonneg → QbN, ContinuousOn → QbO, isCompact_univ → QbP, map_mul → QbS, add_comm → QbU, add_zero → QbW, div_le_iff₀ → QbX, mul_le_mul_of_nonneg_right → QbY, interior_subset → QbZ, dist_zero_right → Qca, dist_eq_norm → Qcb, isClosed_tsupport → Qcc, LipschitzWith → Qcd, Disjoint → Qce, IntervalIntegrable → Qch, contDiff_snd → Qcj, abs_zero → Qck, convex_Icc → Qcl, continuous_swap → Qcm, ContDiffAt → Qco, closure_minimal → Qcp, lt_of_not_ge → Qcq, FiniteDimensional → Qcs, intervalIntegrable_const → Qct, sub_self → Qcu, TopologicalSpace → Qcv, mul_ne_zero → Qcx, norm_add_le → Qcy, zero_sub → Qcz, congrFun → QcC, half_pos → QcD, fourier_apply → QcF, abs_of_nonpos → QcI, TendstoUniformlyOn → QcJ, exists_nat_gt → QcK, zsmul_eq_mul → QcM, measurableSet_Icc → QcN, Differentiable → QcP, iteratedDeriv_succ → QcQ, continuous_parametric_integral_of_continuous → QcS, measurableSet_Ioc → QcU, MeasurableSingletonClass → QcX, add_lt_add → QcY, CompleteSpace → QcZ, sub_add_cancel → Qda, div_le_div_of_nonneg_right → Qdc, isClosed_closure → Qdd, abs_add_le → Qde, div_nonneg → Qdf, iteratedDeriv_one → Qdg, gt_mem_nhds → Qdh, deriv_const_mul → Qdk, contDiffAt_const → Qdl, le_of_not_gt → Qdm, measurable_from_prod_countable_right → Qdq, integral_withDensity_eq_integral_toReal_smul → Qds, fourier_neg → Qdu, add_left_comm → Qdv, contDiff_iff_contDiffAt → Qdy, norm_sub_le → QdB, strictMonoOn_of_deriv_pos → QdC, ContinuousAt → QdD, exists_nat_ge → QdE, mul_inv_cancel_left₀ → QdF, tendsto_const_nhds → QdG, tsum_eq_sum → QdH, iteratedDeriv_const_mul_field → QdR, iteratedDeriv_zero → QdS, fourier_coe_apply → QdT, mul_le_of_le_one_left → QdU, contDiffAt_fst → QdV, measurable_const → Qeb, tendsto_natCast_atTop_atTop → Qeo, iteratedDeriv_comp_add_const → Qev, starRingEnd_self_apply → Qey, real_inner_self_eq_norm_sq → QeF, hasFDerivAt_integral_of_dominated_of_fderiv_le'' → QeJ, iteratedDerivWithin_eq_iteratedDeriv → QeO, tendsto_of_tendsto_of_tendsto_of_le_of_le' → QeP
open AddCircle renaming haarAddCircle → Qaf, measurable_mk' → QbF, coe_add → QbV, coe_sub → Qcf, volume_eq_smul_haarAddCircle → QcO, coe_zsmul → Qdb, equivIoc → Qdo, coe_eq_zero_iff → QdJ, integral_preimage → QdM, measurableEquivIoc → QdY, continuous_mk' → Qem
open Real renaming pi → Qag, sqrt → Qan, norm_eq_abs → Qar, sqrt_nonneg → QcR, sq_sqrt → Qdi, volume_real_Icc_of_le → QeA, norm_exp_I_mul_ofReal_sub_one_le → QeN
open Complex renaming exp → Qah, norm_real → QbK, ofReal_one → QcG, I → QcT, norm_exp_ofReal_mul_I → QdA, cpow_def_of_ne_zero → QdN, exp_add → QdO, conj_ofReal → Qee
open HasCompactSupport renaming of_compactSpace → Qao, intro → QcA
open ENNReal renaming ofReal → Qap, toReal_ofReal → Qbj, toReal → Qec, ofReal_lt_top → Qek
open Function renaming support → QaO, Periodic → Qbl, comp_def → QbI, uncurry → QbR, comp_apply → QbT, invFunOn → Qdj
open Sum renaming inl → QaP, inr → QbH
open UnitAddTorus renaming mFourier → QaR
open Fintype renaming card → Qbd, equivFin → QcE
open Filter.Eventually renaming of_forall → Qbk
open Finset renaming sum_congr → Qbt, Icc → Qcw, mem_Icc → QcL, sum_sub_distrib → Qdn, univ → Qdp, mul_sum → Qdt, sum_le_sum → QdI, sum_const → QdW, mem_insert_of_mem → QdZ, sum_coe_sort → Qea, sum_nonneg → Qed, abs_sum_le_sum_abs → Qez, measurable_sum → QeC
open Circle renaming norm_coe → QbB
open Nat renaming cast_nonneg → QbC
open ContinuousLinearMap renaming inl → QbQ, inr → Qen
open intervalIntegral renaming integral_const_mul → Qcg, integral_add_adjacent_intervals → Qdx, integral_add → QdK, integral_congr → QdQ, norm_integral_le_integral_norm → Qes, integral_const → Qet, integral_eq_integral_of_support_subset → Qeu, continuous_parametric_intervalIntegral_of_continuous' → QeK, differentiable_integral_of_continuous → QeL, integral_hasDerivAt_right → QeM
open Prod renaming fst → Qci, swap → Qcr
open Int renaming cast_neg → Qcn, cast_natCast → QcW, lt_floor_add_one → Qew
open Subtype renaming ext → QcB
open Equiv renaming Perm → QcH, trans_apply → Qdw
open Metric renaming mem_closedBall → QcV, closedBall_mem_nhds → Qei, ball_mem_nhds → Qeq
open Finsupp renaming sum → Qdr, single → Qeh, sum_add_index' → QeG, filter_apply → QeI
open ContDiff renaming sum → Qdz
open Continuous renaming quotient_lift → QdL, aestronglyMeasurable → Qer
open ContinuousOn renaming intervalIntegrable → QdP
open Homeomorph renaming prodComm → QdX
open Quotient renaming mk_surjective → Qef
open Submodule renaming span → Qeg
open Summable renaming of_nonneg_of_le → Qej
open MeasurableEquiv renaming piFinTwo → Qel
open QuotientAddGroup renaming mk_surjective → Qep
open Set renaming indicator_nonneg → Qex, indicator_apply → QeB, indicator_of_mem → QeD, indicator_of_notMem → QeE
open ContinuousMap renaming smul_apply → QeH
namespace OAI
section TorusInterface
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace PkT
abbrev aM:=Fin 3→ Qaa
abbrev Cover:=Fin 3→ ℝ
def project (x: Cover) : aM:=fun i=>(x i: Qaa)
def Smooth (T: aM→ aM) : Prop:=
  ∀ x: Cover, ∃ U: Set Cover,Qat U∧ x ∈ U∧
    ∃ F: Cover→ Cover,ContDiffOn ℝ ((⊤:ℕ∞):Qae ℕ∞) F U∧
      ∀ y ∈ U,T (project y) = project (F y)
def μ: Measure aM:=Measure.pi (fun _: Fin 3=>Qaf)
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
lemma aG
    {E: Type} {G: Type*} [QaJ E] [QaK ℝ E] [Qcs ℝ E]
    [QaJ G] [QaK ℝ G] [QcZ G]
    {F: E × ℝ→ G} (hF: Qab ℝ 1 F) (a b: ℝ) (x: E) :
    HasFDerivAt (fun y=> ∫ t in a..b,F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (QbQ ℝ E ℝ)) x:=by
  let D: E × ℝ→ E →L[ℝ] G:=fun p=>
    (fderiv ℝ F p).comp (QbQ ℝ E ℝ)
  have hD: Qac D:=hF.continuous_fderiv (by norm_num) |>.clm_comp Qbi
  obtain ⟨C,hC⟩ :=((isCompact_closedBall x 1).prod (isCompact_uIcc (a:=a) (b:=b))).exists_bound_of_continuousOn hD.continuousOn
  refine QeJ
    (F:=fun y t=>F (y,t)) (F' :=fun y t=>D (y,t))
    (bound:=fun _=>C) (Qei x (by norm_num: (0:ℝ)<1)) ?_ ?_ ?_ ?_
    Qct ?_
  · exact Eventually.of_forall (fun y=>(hF.continuous.comp (continuous_const.prodMk QaI)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk QaI)).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk QaI)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    exact hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall (fun t y _=>by
      simpa [D,QbI] using ((hF.differentiable one_ne_zero ((QbQ ℝ E ℝ) y+(0,t))).hasFDerivAt).comp y
        ((QbQ ℝ E ℝ).hasFDerivAt.add_const (0,t)))
lemma eH
    {E: Type} {G: Type*} [QaJ E] [QaK ℝ E] [Qcs ℝ E]
    [QaJ G] [QaK ℝ G] [QcZ G]
    (n: ℕ) {F: E × ℝ→ G} (hF: Qab ℝ n F) (a b: ℝ) :
    Qab ℝ n (fun y=> ∫ t in a..b,F (y,t)) :=by
  induction n generalizing G with
  | zero=>
    apply contDiff_zero.mpr
    exact QeK
      (show Qac (QbR (fun y t=>F (y,t))) from hF.continuous) a b
  | succ n ih=>
    let D: E × ℝ→ E →L[ℝ] G:=fun p=>
      (fderiv ℝ F p).comp (QbQ ℝ E ℝ)
    have hD: Qab ℝ n D:=(hF.fderiv_right (by simp)).clm_comp QaW
    have hder (x: E) :=aG (hF.of_le (by exact_mod_cast Nat.succ_pos n)) a b x
    rw [show ((n+1: ℕ) : Qae ℕ∞) = (n: Qae ℕ∞)+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(hder x).differentiableAt, ?_, ?_⟩
    · simp
    · have heq: fderiv ℝ (fun y=> ∫ t in a..b,F (y,t)) =
          fun y=> ∫ t in a..b,D (y,t) :=by
        funext y
        exact (hder y).fderiv
      rw [heq]
      exact ih hD
lemma eI
    {E: Type} {G: Type*} [QaJ E] [QaK ℝ E] [Qcs ℝ E]
    [QaJ G] [QaK ℝ G] [QcZ G]
    {F: E × ℝ→ G} (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (a b: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun y=> ∫ t in a..b,F (y,t)) :=by
  rw [contDiff_infty]
  intro n
  exact eH n (hF.of_le (by exact_mod_cast (Qbv: (n: ℕ∞) ≤ ⊤))) a b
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
abbrev aA:=Qaa × Qaa × Qaa
abbrev nA: Measure (Qaa × Qaa) :=
  AddCircle.haarAddCircle.prod Qaf
abbrev bA: Measure aA:=AddCircle.haarAddCircle.prod nA
def oA (m: ℤ) (A: Qaa × Qaa→ ℂ) (x: aA) : ℂ:=
  A x.2 * Qaj m x.1
def iC (φ: Qaa→ Qaa) (n: ℤ) (x: aA) : aA:=
  (x.1+n • φ x.2.1,x.2)
lemma uJ (φ: Qaa→ Qaa) (n m: ℤ)
    (A: Qaa × Qaa→ ℂ) (x: aA) :
    oA m A (iC φ n x) = Qaj n (m • φ x.2.1) * oA m A x:=by
  change A x.2 * Qaj m (x.1+n • φ x.2.1) =
    Qaj n (m • φ x.2.1)*(A x.2*Qaj m x.1)
  simp only [QcF,smul_add,AddCircle.toCircle_add,Circle.coe_mul,smul_smul]
  rw [QaT n m]
  ring
lemma qD {m: ℤ} {A: Qaa × Qaa→ ℂ}
    (hA: Qac A) : Qac (oA m A) :=
  (hA.comp QaU).mul ((Qaj m).continuous.comp Qaz)
lemma uG (m k: ℤ) :
    (∫ θ: Qaa,Qav ℂ (Qaj m θ)*Qaj k θ
      ∂Qaf) = if m= k then 1 else 0:=by
  have hh:=(orthonormal_iff_ite.mp (orthonormal_fourier (T:=(1:ℝ)))) m k
  rw [ContinuousMap.inner_toLp] at hh
  simpa only [RCLike.inner_apply,QaT] using hh
lemma xO {A B: Qaa × Qaa→ ℂ}
    (hA: Qac A) (hB: Qac B) (m k: ℤ) :
    (∫ x: aA,Qav ℂ (oA m A x)*oA k B x ∂bA) =
      if m= k then ∫ ua,Qav ℂ (A ua)*B ua ∂nA else 0:=by
  have hi: Integrable (fun x: aA=>
      Qav ℂ (oA m A x)*oA k B x) bA:=
    ((Complex.continuous_conj.comp (qD hA)).mul
      (qD hB)).integrable_of_hasCompactSupport (Qao _)
  rw [MeasureTheory.integral_prod_symm _ hi]
  have he (ua: Qaa × Qaa) :
      (∫ θ: Qaa,Qav ℂ (oA m A (θ,ua))*oA k B (θ,ua)
        ∂Qaf) =
      (Qav ℂ (A ua)*B ua)*(if m= k then 1 else 0) :=by
    simp only [oA,QbS]
    have hr (θ: Qaa) :
        Qav ℂ (A ua)*Qav ℂ (Qaj m θ)*(B ua*Qaj k θ) =
        (Qav ℂ (A ua)*B ua)*(Qav ℂ (Qaj m θ)*Qaj k θ) :=by ring
    simp_rw [hr]
    rw [integral_const_mul,uG]
  simp_rw [he]
  split_ifs <;> simp
lemma yI (z: ℂ) : Qav ℂ z*z= (‖z‖^2: ℝ) :=by
  simp only [Complex.conj_mul',Complex.ofReal_pow]
lemma sZ {A: Qaa × Qaa→ ℂ}
    (hA: Qac A) {φ: Qaa→ Qaa} (hφ: Qac φ)
    (m n: ℤ) :
    (∫ x: aA,Qav ℂ (oA m A x)*
      oA m A (iC φ n x) ∂bA) =
    ∫ ua: Qaa × Qaa,
      Qaj n (m • φ ua.1)*(‖A ua‖^2: ℝ) ∂nA:=by
  let B: Qaa × Qaa→ ℂ:=
    fun ua=>Qaj n (m • φ ua.1)*A ua
  have hB: Qac B:=((Qaj n).continuous.comp
    ((hφ.comp Qaz).const_smul m)).mul hA
  have he: ∀ x,oA m A (iC φ n x) = oA m B x:=by
    intro x
    rw [uJ]
    dsimp [oA,B]
    ring
  simp_rw [he]
  rw [xO hA hB,if_pos rfl]
  apply integral_congr_ae
  filter_upwards [] with ua
  dsimp only [B]
  rw [show Qav ℂ (A ua)*(Qaj n (m • φ ua.1)*A ua) =
    Qaj n (m • φ ua.1)*(Qav ℂ (A ua)*A ua) by ring,yI]
def zA (φ: Qaa→ Qaa) (m: ℤ)
    (A: Qaa × Qaa→ ℂ) : Measure Qaa:=
  Measure.map (fun ua: Qaa × Qaa=>m • φ ua.1)
    (nA.withDensity (fun ua=>Qap (‖A ua‖^2)))
lemma sW {φ: Qaa→ Qaa} (hφ: Qac φ)
    {A: Qaa × Qaa→ ℂ} (hA: Qac A) (m n: ℤ) :
    (∫ z,Qaj n z ∂zA φ m A) =
      ∫ x: aA,Qav ℂ (oA m A x)*
        oA m A (iC φ n x) ∂bA:=by
  rw [sZ hA hφ]
  unfold zA
  erw [integral_map ((hφ.measurable.comp Qba).const_smul m).aemeasurable
    (Qaj n).continuous.aestronglyMeasurable]
  erw [Qds
    (hA.norm.pow 2).measurable.ennreal_ofReal (by filter_upwards [] with ua; finiteness)]
  apply integral_congr_ae
  filter_upwards [] with ua
  simp only [Pi.pow_apply,QbT,Pi.smul_apply]
  rw [Qbj (Qaq _),Complex.real_smul,QaT]
lemma mG {f: Qaa→ ℂ} (hf: Qac f) :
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
lemma eY {f: Qaa→ ℂ} (hf: Qac f)
    (S: Finset ℤ) (χ: ℤ→ ℂ) :
    (∫ θ: Qaa,
      ‖f θ-∑ j ∈ S,χ j*Qax f j*Qaj j θ‖^2 ∂Qaf) =
    ∑' j: ℤ, ‖(1-(if j ∈ S then χ j else 0))*Qax f j‖^2:=by
  classical
  let g: Qaa→ ℂ:=fun θ=>
    f θ-∑ j ∈ S,χ j*Qax f j*Qaj j θ
  have hg: Qac g:=hf.sub (Qbw _
    (fun j _hj=>continuous_const.mul (Qaj j).continuous))
  rw [← mG hg]
  congr 1
  funext j
  congr 1
  have hcoeff: Qax g j=
      Qax f j - (if j ∈ S then χ j else 0)*Qax f j:=by
    change (∫ θ: Qaa,Qaj (-j) θ*(f θ-
      ∑ k ∈ S,χ k*Qax f k*Qaj k θ) ∂Qaf) =
      (∫ θ: Qaa,Qaj (-j) θ*f θ ∂Qaf) -
        (if j ∈ S then χ j else 0)*Qax f j
    simp only [QbJ,Qdt]
    have hif: Integrable (fun θ: Qaa=>Qaj (-j) θ*f θ)
        Qaf:=
      ((Qaj (-j)).continuous.mul hf).integrable_of_hasCompactSupport
        (Qao _)
    have his: Integrable (fun θ: Qaa=> ∑ k ∈ S,
        Qaj (-j) θ*(χ k*Qax f k*Qaj k θ)) Qaf:=
      (Qbw _ (fun k _=>(Qaj (-j)).continuous.mul
        (continuous_const.mul (Qaj k).continuous))).integrable_of_hasCompactSupport
          (Qao _)
    rw [integral_sub hif his]
    rw [integral_finsetSum]
    · congr 1
      have he (k: ℤ) :
          (∫ θ: Qaa,Qaj (-j) θ*(χ k*Qax f k*Qaj k θ)
            ∂Qaf) = (χ k*Qax f k)*(if j= k then 1 else 0) :=by
        simp_rw [show ∀ θ: Qaa,
          Qaj (-j) θ*(χ k*Qax f k*Qaj k θ) =
          (χ k*Qax f k)*(Qav ℂ (Qaj j θ)*Qaj k θ) by
            intro θ; rw [Qdu]; ring]
        rw [integral_const_mul,uG]
      simp_rw [he]
      by_cases hj: j ∈ S
      · rw [if_pos hj,Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · exact fun hh=>(hh hj).elim
      · rw [if_neg hj,zero_mul]
        apply Finset.sum_eq_zero
        intro k hk
        have hh: j ≠ k:=by intro he; subst k; exact hj hk
        simp [hh]
    · intro k _
      exact ((Qaj (-j)).continuous.mul (continuous_const.mul
        (Qaj k).continuous)).integrable_of_hasCompactSupport
          (Qao _)
  rw [hcoeff]
  ring_nf
lemma vR {c: ℂ} {χ w: ℝ}
    (hχ: 0≤ χ∧ χ≤ 1) (hw: w ≠ 0→ χ= 1) :
    ‖(1-(χ:ℂ))*c‖^2≤ |‖c‖^2-w| :=by
  by_cases hc: χ= 1
  · simp only [hc,QcG,Qcu,zero_mul,norm_zero,zero_pow (by decide: 2 ≠ 0)]
    exact QaF _
  have hw0: w= 0:=by_contra fun hh=>hc (hw hh)
  have hnorm: ‖(1-(χ:ℂ))‖ ≤ 1:=by
    rw [← QcG,← Complex.ofReal_sub,QbK,Qar]
    rw [QaA (by linarith)]
    linarith [hχ.1,hχ.2]
  rw [hw0,QaL,QaA (Qaq _),Qay,QbL]
  have hs: ‖(1-(χ:ℂ))‖^2≤ 1:=by nlinarith [QaM (1-(χ:ℂ))]
  nlinarith [Qaq ‖c‖]
lemma aR {f: Qaa→ ℂ} (hf: Qac f)
    (S: Finset ℤ) (χ W: ℤ→ ℝ) (hχ: ∀ j,0≤ χ j∧ χ j≤ 1)
    (hW: ∀ j,W j ≠ 0→ j ∈ S∧ χ j= 1)
    (hE: QaH (fun j=> |‖Qax f j‖^2-W j|)) :
    (∫ θ: Qaa,
      ‖f θ-∑ j ∈ S, (χ j:ℂ)*Qax f j*Qaj j θ‖^2
        ∂Qaf) ≤ ∑' j: ℤ, |‖Qax f j‖^2-W j| :=by
  classical
  rw [eY hf]
  have hb (j: ℤ) :
      ‖(1-(if j ∈ S then (χ j:ℂ) else 0))*Qax f j‖^2≤
        |‖Qax f j‖^2-W j| :=by
    by_cases hj: j ∈ S
    · rw [if_pos hj]
      exact vR (hχ j) (fun hw=>(hW j hw).2)
    · rw [if_neg hj]
      have hw: W j= 0:=by_contra fun hh=>hj (hW j hh).1
      simp only [QaL,QaX,hw]
      exact Qbx _
  exact Summable.tsum_le_tsum hb (Qej (fun _=>Qaq _) hb hE) hE
lemma tW {Ω ι: Type*} [Qas Ω] [Countable ι]
    {μ: Measure Ω} {E: ι→ Ω→ ℝ} (hE: ∀ j,Integrable (E j) μ)
    (h0: ∀ j a,0≤ E j a) (hp: ∀ᵐ a ∂μ,QaH (fun j=>E j a))
    (hs: QaH (fun j=> ∫ a,E j a ∂μ)) :
    Integrable (fun a=> ∑' j,E j a) μ:=by
  refine ⟨(AEMeasurable.tsum (fun j=>(hE j).aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Qbk (fun a=>tsum_nonneg (fun j=>h0 j a)))]
  calc
    (∫⁻ a,Qap (∑' j,E j a) ∂μ) =
        ∫⁻ a, ∑' j,Qap (E j a) ∂μ:=by
      apply lintegral_congr_ae
      filter_upwards [hp] with a ha
      exact ENNReal.ofReal_tsum_of_nonneg (fun j=>h0 j a) ha
    _= ∑' j, ∫⁻ a,Qap (E j a) ∂μ:=
      lintegral_tsum (fun j=>(hE j).aemeasurable.ennreal_ofReal)
    _= ∑' j,Qap (∫ a,E j a ∂μ) :=by
      congr 1; funext j
      exact (ofReal_integral_eq_lintegral_ofReal (hE j)
        (Qbk (h0 j))).symm
    _= Qap (∑' j, ∫ a,E j a ∂μ) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j=>integral_nonneg (h0 j)) hs).symm
    _ < ∞ :=Qek
lemma yJ {Ω: Type*} [Qas Ω]
    {μ: Measure Ω} {f: Ω→ Qaa→ ℂ} (hf: ∀ a,Qac (f a))
    (S: Finset ℤ) (χ W: ℤ→ Ω→ ℝ)
    (hχ: ∀ j a,0≤ χ j a∧ χ j a≤ 1)
    (hW: ∀ j a,W j a ≠ 0→ j ∈ S∧ χ j a= 1)
    (hE: ∀ j,Integrable (fun a=> |‖Qax (f a) j‖^2-W j a|) μ)
    (hp: ∀ᵐ a ∂μ,QaH (fun j=> |‖Qax (f a) j‖^2-W j a|))
    (hs: QaH (fun j=> ∫ a, |‖Qax (f a) j‖^2-W j a| ∂μ)) :
    (∫ a, ∫ θ: Qaa,
      ‖f a θ-∑ j ∈ S, (χ j a:ℂ)*Qax (f a) j*Qaj j θ‖^2
        ∂Qaf ∂μ) ≤
      ∑' j: ℤ, ∫ a, |‖Qax (f a) j‖^2-W j a| ∂μ:=by
  have hsum:=tW hE (fun _ _=>QaF _) hp hs
  have hs' : QaH (fun j=> ∫ a, ‖|‖Qax (f a) j‖^2-W j a|‖ ∂μ) :=by
    simpa only [Qar,abs_abs] using hs
  rw [integral_tsum_of_summable_integral_norm hE hs']
  apply integral_mono_of_nonneg (Qbk (fun _=>integral_nonneg (fun _=>Qaq _))) hsum
  filter_upwards [hp] with a ha
  exact aR (hf a) S (fun j=>χ j a) (fun j=>W j a)
    (fun j=>hχ j a) (fun j=>hW j a) ha
end PkT
namespace PkT
def uR: aA ≃ aA where
  toFun x:=(x.2.1,x.2.2,x.1)
  invFun x:=(x.2.2,x.1,x.2.1)
  left_inv _:=rfl
  right_inv _:=rfl
def rH (H: Qaa→ Qaa) : aA ≃ aA where
  toFun x:=(x.1+H x.2.1,x.2)
  invFun x:=(x.1-H x.2.1,x.2)
  left_inv x:=by simp
  right_inv x:=by simp
def rA (H: Qaa→ Qaa) : aA ≃ aA:=
  (rH (fun u=> -H u)).trans uR
def wU (σ: Qaa→ Qaa) : aA ≃ aA:=
  rH σ
def cM (H σ: Qaa→ Qaa) : aA ≃ aA where
  toFun x:=(x.1+H (x.2.1+σ x.2.2)-H x.2.1,x.2.1+σ x.2.2,x.2.2)
  invFun x:=(x.1-H x.2.1+H (x.2.1-σ x.2.2),x.2.1-σ x.2.2,x.2.2)
  left_inv x:=by
    simp only [add_sub_cancel_right]
    ext <;> simp [QbM,add_assoc,Qdv,QbU]
  right_inv x:=by
    simp only [Qda]
    ext <;> simp [QbM,add_assoc,Qdv,QbU]
lemma da (H σ: Qaa→ Qaa) (x: aA) :
    rA H (cM H σ ((rA H).symm x)) = wU σ x:=by
  simp only [rA,cM,wU,rH,uR,
    Qdw,Equiv.symm_trans_apply]
  ext <;> simp [QbM,add_assoc,Qdv,QbU]
lemma zP:
    MeasurePreserving uR bA bA:=by
  exact (measurePreserving_prodAssoc Qaf Qaf
    Qaf).comp Measure.measurePreserving_swap
lemma rN {Ω: Type*} [Qas Ω]
    (μ: Measure Ω) [SFinite μ] {g: Ω→ Qaa} (hg: Qai g) :
    MeasurePreserving (fun p: Ω × Qaa=>(p.1,p.2+g p.1))
      (μ.prod Qaf) (μ.prod Qaf) :=by
  exact (MeasurePreserving.id μ).skew_product (measurable_snd.add (hg.comp Qba))
    (Qbk (fun x=>(measurePreserving_add_right Qaf (g x)).map_eq))
lemma dH {H: Qaa→ Qaa} (hH: Qai H) :
    MeasurePreserving (rH H) bA bA:=by
  exact Measure.measurePreserving_swap.comp
    ((rN (AddCircle.haarAddCircle.prod Qaf)
      (hH.comp Qba)).comp Measure.measurePreserving_swap)
lemma cC {H: Qaa→ Qaa} (hH: Qai H) :
    MeasurePreserving (rA H) bA bA:=
  zP.comp (dH hH.neg)
lemma aI {H: Qaa→ Qaa} (hH: Qai H) :
    Qai (rA H).symm:=by
  change Qai (fun x: aA=>(x.2.2-(-H x.1),x.1,x.2.1))
  exact (measurable_snd.snd.sub (hH.comp Qba).neg).prodMk
    (measurable_fst.prodMk measurable_snd.fst)
lemma gK {H: Qaa→ Qaa} (hH: Qai H) :
    MeasurePreserving (rA H).symm bA bA:=by
  let e: aA ≃ᵐ aA:=
    { toEquiv:=rA H
      measurable_toFun:=(cC hH).measurable
      measurable_invFun:=aI hH }
  exact MeasurePreserving.symm e (cC hH)
lemma fY (H σ: Qaa→ Qaa) :
    (cM H σ: aA→ aA) =
      (rA H).symm ∘ wU σ ∘ rA H:=by
  funext x
  have hh:=da H σ (rA H x)
  simpa only [Equiv.symm_apply_apply,QbT] using
    congrArg (rA H).symm hh
lemma bR {H σ: Qaa→ Qaa}
    (hH: Qai H) (hσ: Qai σ) :
    MeasurePreserving (cM H σ) bA bA:=by
  rw [fY]
  exact (gK hH).comp
    ((dH hσ).comp (cC hH))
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
def nF: aM ≃ᵐ aA:=
  (MeasurableEquiv.piFinSuccAbove (fun _: Fin 3=>Qaa) 0).trans
    ((MeasurableEquiv.refl Qaa).prodCongr
      (Qel (fun _: Fin 2=>Qaa)))
lemma ea (x: aM) : nF x= (x 0,x 1,x 2) :=rfl
lemma aN (x: aA) : nF.symm x= ![x.1,x.2.1,x.2.2] :=by
  ext i
  fin_cases i <;> rfl
lemma rI: MeasurePreserving nF μ bA:=by
  exact ((MeasurePreserving.id Qaf).prod
    (measurePreserving_piFinTwo (fun _: Fin 2=>Qaf))).comp
      (measurePreserving_piFinSuccAbove (fun _: Fin 3=>Qaf) 0)
def kB (h s: Qaa→ Qaa) : QcH aM:=
  (nF.toEquiv.trans (cM h s)).trans nF.symm.toEquiv
lemma wR (h s: Qaa→ Qaa) (x: aM) :
    kB h s x= ![x 0+h (x 1+s (x 2))-h (x 1),x 1+s (x 2),x 2] :=by
  rw [kB,Qdw,Qdw]
  rw [show nF.toEquiv x= (x 0,x 1,x 2) from rfl]
  exact aN _
lemma pM (h s: Qaa→ Qaa) (x: aM) :
    (kB h s).symm x= ![x 0-h (x 1)+h (x 1-s (x 2)),x 1-s (x 2),x 2] :=by
  change nF.symm ((cM h s).symm (nF x)) = _
  rw [ea,aN]
  rfl
lemma yO {h s: Qaa→ Qaa}
    (hh: Qai h) (hs: Qai s) : MeasurePreserving (kB h s) μ μ:=by
  exact (MeasurePreserving.symm nF rI).comp
    ((bR hh hs).comp rI)
def kH (h s: ℝ→ ℝ) (x: Cover) : Cover:=
  ![x 0+h (x 1+s (x 2))-h (x 1),x 1+s (x 2),x 2]
def wD (h s: ℝ→ ℝ) (x: Cover) : Cover:=
  ![x 0-h (x 1)+h (x 1-s (x 2)),x 1-s (x 2),x 2]
lemma gY {h s: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) h)
    (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) s) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (kH h s) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((Qbe ℝ ℝ 0).add (hh.comp ((Qbe ℝ ℝ 1).add (hs.comp (Qbe ℝ ℝ 2))))).sub
      (hh.comp (Qbe ℝ ℝ 1))
  · exact (Qbe ℝ ℝ 1).add (hs.comp (Qbe ℝ ℝ 2))
  · exact Qbe ℝ ℝ 2
lemma xR {h s: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) h)
    (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) s) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (wD h s) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((Qbe ℝ ℝ 0).sub (hh.comp (Qbe ℝ ℝ 1))).add
      (hh.comp ((Qbe ℝ ℝ 1).sub (hs.comp (Qbe ℝ ℝ 2))))
  · exact (Qbe ℝ ℝ 1).sub (hs.comp (Qbe ℝ ℝ 2))
  · exact Qbe ℝ ℝ 2
lemma zY {h s: Qaa→ Qaa} {H S: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) H)
    (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) S)
    (hH: ∀ x: ℝ,h (x: Qaa) = (H x: Qaa))
    (hS: ∀ x: ℝ,s (x: Qaa) = (S x: Qaa)) :
    Smooth (kB h s) :=by
  intro x
  refine ⟨Set.univ,isOpen_univ,Set.mem_univ x,kH H S,
    (gY hh hs).contDiffOn,?_⟩
  intro y _
  rw [wR]
  ext i
  fin_cases i <;> simp only [project,kH,hS,← QbV,hH,← Qcf] <;> rfl
lemma xU {h s: Qaa→ Qaa} {H S: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) H)
    (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) S)
    (hH: ∀ x: ℝ,h (x: Qaa) = (H x: Qaa))
    (hS: ∀ x: ℝ,s (x: Qaa) = (S x: Qaa)) :
    Smooth (kB h s).symm:=by
  intro x
  refine ⟨Set.univ,isOpen_univ,Set.mem_univ x,wD H S,
    (xR hh hs).contDiffOn,?_⟩
  intro y _
  rw [pM]
  ext i
  fin_cases i <;> simp only [project,wD,hS,← Qcf,hH,← QbV] <;> rfl
end PkT
noncomputable section
open MeasureTheory Set Function
open scoped Topology
namespace PkT
lemma mE {v: ℝ→ ℝ}
    (hv: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) v) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=> ∫ t in 0..x,v t) :=by
  rw [contDiff_infty_iff_deriv]
  refine ⟨QeL hv.continuous,?_⟩
  have hd: Qad (fun x=> ∫ t in 0..x,v t) = v:=by
    funext x
    exact (QeM (hv.continuous.intervalIntegrable 0 x)
      hv.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuous.continuousAt).deriv
  rw [hd]
  exact hv
lemma uV {v: ℝ→ ℝ} (hv: Qbl v 1)
    (hc: Qac v) (x: ℝ) :
    (∫ t in 0..x+1,v t) = (∫ t in 0..x,v t)+(∫ t in 0..1,v t) :=by
  simpa only [QaY] using hv.intervalIntegral_add_eq_add 0 x (fun a b=>hc.intervalIntegrable a b)
lemma uW {v: ℝ→ ℝ} (hv: Qbl v 1)
    (hc: Qac v) {k: ℤ} (hk: (∫ t in 0..1,v t) = k) :
    Qbl (fun x=>(↑(∫ t in 0..x,v t):Qaa)) 1:=by
  intro x
  dsimp only
  rw [uV hv hc,hk,QbV]
  have hk0: ((k:ℝ):Qaa) = 0:=by
    rw [show (k:ℝ) = k • (1:ℝ) by simp,Qdb,AddCircle.coe_period,smul_zero]
  rw [hk0,QbW]
lemma kL {X: Type*} [Qcv X] {f: ℝ→ X}
    (hf: Qbl f 1) (hc: Qac f) : Qac hf.lift:=by
  exact hc.quotient_lift _
def rK {v: ℝ→ ℝ} (hv: Qbl v 1)
    (hc: Qac v) {k: ℤ} (hk: (∫ t in 0..1,v t) = k) : Qaa→ Qaa:=
  (uW hv hc hk).lift
lemma tQ {v: ℝ→ ℝ} (hv: Qbl v 1)
    (hc: Qac v) {k: ℤ} (hk: (∫ t in 0..1,v t) = k) (x: ℝ) :
    rK hv hc hk (x:Qaa) = (↑(∫ t in 0..x,v t):Qaa) :=rfl
lemma zJ {v: ℝ→ ℝ} (hv: Qbl v 1)
    (hc: Qac v) {k: ℤ} (hk: (∫ t in 0..1,v t) = k) :
    Qac (rK hv hc hk) :=by
  exact kL _ ((Qem 1).comp
    (QeL hc).continuous)
def fK {s: ℝ→ ℝ} (hs: Qbl s 1) : Qaa→ Qaa:=
  fun z=>(hs.lift z: Qaa)
lemma sK {s: ℝ→ ℝ} (hs: Qbl s 1) (x: ℝ) :
    fK hs (x:Qaa) = (s x:Qaa) :=rfl
lemma vW {s: ℝ→ ℝ} (hs: Qbl s 1) (hc: Qac s) :
    Qac (fK hs) :=by
  exact (Qem 1).comp (kL hs hc)
lemma cR {v s: ℝ→ ℝ}
    (hv: Qbl v 1) (hs: Qbl s 1)
    (hvc: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) v)
    (hsc: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) s)
    {k: ℤ} (hk: (∫ t in 0..1,v t) = k) :
    let T:=kB (rK hv hvc.continuous hk) (fK hs)
    Smooth T∧ Smooth T.symm∧ MeasurePreserving T μ μ:=by
  exact ⟨zY (mE hvc) hsc
      (tQ hv hvc.continuous hk) (sK hs),
    xU (mE hvc) hsc
      (tQ hv hvc.continuous hk) (sK hs),
    yO (zJ hv hvc.continuous hk).measurable
      (vW hs hsc.continuous).measurable⟩
end PkT
noncomputable section
open MeasureTheory Set Function
open scoped Topology
namespace PkT
lemma na (A: ℝ) {N: ℕ} (hN: 0 < N) :
    ∃ d: ℝ, ∃ k: ℤ, |d| ≤ (N:ℝ)⁻¹∧ (N:ℝ)*(A+d) = k:=by
  let k: ℤ:= ⌊(N:ℝ)*A⌋
  let d: ℝ:=((k:ℝ)-(N:ℝ)*A)/(N:ℝ)
  have hn: (0:ℝ) < N:=by exact_mod_cast hN
  refine ⟨d,k,?_,?_⟩
  · have hk1: (k:ℝ) ≤ (N:ℝ)*A:=Int.floor_le _
    have hk2: (N:ℝ)*A-1≤ (k:ℝ) :=(Int.sub_one_lt_floor _).le
    dsimp [d]
    rw [Qbm,QaB hn,QcI (sub_nonpos.mpr hk1),← one_div]
    exact Qdc (by linarith) hn.le
  · dsimp [d]
    field_simp
    ring
lemma cO {v: ℝ→ ℝ}
    (hv: Qbl v 1) (hc: Qac v) (N: ℕ) (d: ℝ) {k: ℤ}
    (hk: (N:ℝ)*((∫ t in 0..1,v t)+d) = k) :
    Qbl (fun x=>(N:ℝ)*(v x+d)) 1∧
    (∫ t in 0..1, (N:ℝ)*(v t+d)) = k:=by
  constructor
  · intro x
    dsimp only
    rw [hv x]
  · rw [Qcg,
      QdK (hc.intervalIntegrable _ _) Qct]
    simpa using hk
lemma hY {J: ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (N: ℕ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x=>(N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J x) :=by fun_prop
end PkT
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PkT
lemma iY
    {P E G: Type*} [QaJ P] [QaK ℝ P]
    [QaJ E] [QaK ℝ E]
    [QaJ G] [QaK ℝ G]
    {F: P × E→ G} {n: ℕ} (hF: Qab ℝ n F) (p: P) (x: E) :
    QaD ℝ n (fun y=>F (p,y)) x=
      (QaD ℝ n F (p,x)).compContinuousLinearMap
        (fun _=>Qen ℝ P E) :=by
  have hh: Qab ℝ n (fun q: P × E=>F ((p,0)+q)) :=
    hF.comp (contDiff_const.add Qbn)
  have he:=(Qen ℝ P E).iteratedFDeriv_comp_right hh x (le_refl (n:Qae ℕ∞))
  simpa only [QbI,ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk,QbW,QaY,iteratedFDeriv_comp_add_left] using he
lemma kO
    {P E G: Type*} [QaJ P] [QaK ℝ P]
    [QaJ E] [QaK ℝ E]
    [QaJ G] [QaK ℝ G]
    {F: P × E→ G} {n: ℕ} (hF: Qab ℝ n F) :
    Qac (fun q: P × E=>QaD ℝ n (fun y=>F (q.1,y)) q.2) :=by
  simp_rw [iY hF]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _: Fin n=>Qen ℝ P E)).continuous.comp
      hF.continuous_iteratedFDeriv'
lemma sI
    {P E G: Type*} [QaJ P] [QaK ℝ P] [ProperSpace P]
    [QaJ E] [QaK ℝ E]
    [QaJ G] [QaK ℝ G]
    {F: P × E→ G} (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (p: P) {K: Set E} (hK: QaN K) (n: ℕ) :
    QcJ (fun a x=>QaD ℝ n (fun y=>F (a,y)) x)
      (fun x=>QaD ℝ n (fun y=>F (p,y)) x) (𝓝 p) K:=by
  have hc:=kO (hF.of_le
    (by exact_mod_cast (Qbv: (n:ℕ∞) ≤ ⊤)))
  have hu:=((isCompact_closedBall p 1).prod hK).uniformContinuousOn_of_continuous hc.continuousOn
  have ht:=UniformContinuousOn.tendstoUniformlyOn
    (F:=fun a x=>QaD ℝ n (fun y=>F (a,y)) x)
    hu (by simp: p ∈ Metric.closedBall p (1:ℝ))
  simpa only [nhdsWithin_eq_nhds.mpr (Qei p (by norm_num: (0:ℝ)<1))] using ht
end PkT
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PkT
def qB (v J: ℝ→ ℝ) (r: ℝ) (p: ℝ × ℝ) (x: Cover) : Cover:=
  let s:=r*p.1*(1+p.1*J (x 2))
  ![x 0+r*(1+p.1*J (x 2))*(∫ t in (0:ℝ)..1,v (x 1+t*s)+p.2),
    x 1+s,x 2]
lemma zO {v J: ℝ→ ℝ}
    (hv: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) v)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (r: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun q: (ℝ × ℝ) × Cover=>qB v J r q.1 q.2) :=by
  have hc: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun q: ((ℝ × ℝ) × Cover) × ℝ=>
        v (q.1.2 1+q.2*(r*q.1.1.1*(1+q.1.1.1*J (q.1.2 2))))+q.1.1.2) :=by
    fun_prop
  have hi:=eI hc 0 1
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
lemma yR (v J: ℝ→ ℝ) (r: ℝ) :
    qB v J r (0,0) = fun x: Cover=> ![x 0+r*v (x 1),x 1,x 2] :=by
  funext x
  simp [qB]
lemma fI {v J: ℝ→ ℝ} (hv: Qac v)
    {N: ℕ} (hN: 0 < N) (d r u a: ℝ) :
    (∫ t in 0..u+r*((N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a), (N:ℝ)*(v t+d))
      -(∫ t in 0..u, (N:ℝ)*(v t+d)) =
    r*(1+(N:ℝ)⁻¹*J a)*(∫ t in (0:ℝ)..1,
      v (u+t*(r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)))+d) :=by
  have hn: (N:ℝ) ≠ 0:=by exact_mod_cast hN.ne'
  have hi: ∀ a b: ℝ,Qch (fun t=>(N:ℝ)*(v t+d)) volume a b:=
    fun a b=>(continuous_const.mul (hv.add Qbi)).intervalIntegrable a b
  rw [← Qdx (hi 0 u) (hi u _),add_sub_cancel_left]
  rw [Qcg]
  have hs: r*((N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) = r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a) :=by ring
  rw [hs]
  have he:=intervalIntegral.smul_integral_comp_add_mul (fun t=>v t+d)
    (a:=(0:ℝ)) (b:=1) (r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)) u
  simp only [QaC,mul_zero,QbW,QaE] at he
  rw [← he]
  have hf: (fun t=>v (u+t*(r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)))+d) =
      (fun t=>v (u+r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)*t)+d) :=by
    funext t
    rw [QaT t]
  rw [hf]
  field_simp
lemma dO {v J: ℝ→ ℝ} (hv: Qac v)
    {N: ℕ} (hN: 0 < N) (d: ℝ) :
    kH (fun u=> ∫ t in 0..u, (N:ℝ)*(v t+d))
      (fun a=>(N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) = qB v J 1 ((N:ℝ)⁻¹,d) ∧
    wD (fun u=> ∫ t in 0..u, (N:ℝ)*(v t+d))
      (fun a=>(N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) = qB v J (-1) ((N:ℝ)⁻¹,d) :=by
  have h1 (u a: ℝ) :=fI (J:=J) hv hN d 1 u a
  have h2 (u a: ℝ) :=fI (J:=J) hv hN d (-1) u a
  constructor
  · funext x i
    fin_cases i
    · dsimp [kH,qB]
      simp only [QaX] at h1 ⊢
      linarith [h1 (x 1) (x 2)]
    · dsimp [kH,qB]
      ring
    · rfl
  · funext x i
    fin_cases i
    · dsimp [wD,qB]
      simp only [neg_one_mul,← QbM] at h2 ⊢
      linarith [h2 (x 1) (x 2)]
    · dsimp [wD,qB]
      ring
    · rfl
lemma wG {d: ℕ→ ℝ}
    (hd: ∀ N: ℕ,0 < N→ |d N| ≤ (N:ℝ)⁻¹) :
    Tendsto (fun N: ℕ=>((N:ℝ)⁻¹,d N)) atTop (𝓝 (0,0)) :=by
  have hn: Tendsto (fun N: ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0) :=tendsto_inv_atTop_zero.comp Qeo
  have hnd: Tendsto d atTop (𝓝 0) :=by
    apply squeeze_zero_norm' ?_ hn
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact hd N hN
  exact hn.prodMk_nhds hnd
lemma jY {v J: ℝ→ ℝ}
    (hv: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) v)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    {d: ℕ→ ℝ} (hd: ∀ N: ℕ,0 < N→ |d N| ≤ (N:ℝ)⁻¹)
    (r: ℝ) {K: Set Cover} (hK: QaN K) (n: ℕ) :
    QcJ
      (fun (N: ℕ) x=>QaD ℝ n (qB v J r ((N:ℝ)⁻¹,d N)) x)
      (fun x=>QaD ℝ n (fun y: Cover=> ![y 0+r*v (y 1),y 1,y 2]) x)
      atTop K:=by
  have ht:=sI (zO hv hJ r) (0,0) hK n
  simp only [yR] at ht
  intro U hU
  exact (wG hd).eventually (ht U hU)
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
lemma eO {E: Type*} [QaJ E] [QaK ℝ E]
    [Qcs ℝ E] {K U: Set E} (hK: QaN K) (hU: Qat U) (hKU: K ⊆ U) :
    ∃ f: E→ ℝ,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) f∧ Qak f∧
      Qam f ⊆ U∧ (∀ x,0≤ f x∧ f x≤ 1) ∧
      ∀ x ∈ K,f=ᶠ[𝓝 x] 1:=by
  obtain ⟨O,hO,hKO,hOc⟩ :=exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V,hV,hKV,hVU⟩ :=hK.exists_isOpen_closure_subset
    ((hU.inter hO).mem_nhdsSet.mpr (subset_inter hKU hKO))
  have hcV: QaN (closure V) :=hOc.of_isClosed_subset Qdd
    (fun x hx=>subset_closure (hVU hx).2)
  obtain ⟨W,hW,hKW,hWV⟩ :=hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨f,hf,hfr,hfs,hf1⟩ :=exists_contMDiff_support_eq_eq_one_iff
    (I:= 𝓘(ℝ,E)) (n:=(⊤ : ℕ∞)) hV Qdd hWV
  refine ⟨f,hf.contDiff,?_,?_,?_,?_⟩
  · simpa only [Qak,Qam,hfs] using hcV
  · rw [Qam,hfs]
    intro x hx
    exact (hVU hx).1
  · intro x
    exact hfr (mem_range_self x)
  · intro x hx
    filter_upwards [hW.mem_nhds (hKW hx)] with y hy
    exact (hf1 y).mp (subset_closure hy)
def rC (p: ℝ × ℝ) : ℝ × Qaa:=(p.1,(p.2: Qaa))
lemma aQ: Qac rC:=
  continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp QaU)
lemma bQ: Surjective rC:=by
  rintro ⟨s,a⟩
  obtain ⟨b,hb⟩ :=Qep a
  exact ⟨(s,b),Prod.ext rfl hb⟩
lemma dR: IsOpenMap rC:=by
  exact IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe
lemma aF: IsQuotientMap rC:=
  dR.isQuotientMap aQ bQ
def rB (f: ℝ × Qaa→ ℝ) : Prop:=
  Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (f ∘ rC)
lemma rB.continuous {f: ℝ × Qaa→ ℝ} (hf: rB f) :
    Qac f:=aF.continuous_iff.mpr (ContDiff.continuous hf)
lemma aP {χ: ℝ × Qaa→ ℝ}
    (hc: Qak χ) (hzero: ∀ a,χ (0,a) = 0) (n: ℕ) (hn: 0 < n) :
    ∃ S: Finset ℤ, (0:ℤ) ∉ S∧ ∀ j ∉ S, ∀ a,χ ((j:ℝ)/n,a) = 0:=by
  classical
  obtain ⟨R,hR⟩ :=(hc.image Qaz).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ :=QcK ((n:ℝ)*R)
  refine ⟨(Qcw (-(N:ℤ)) N).erase 0,Finset.notMem_erase _ _,?_⟩
  intro j hj a
  by_contra ha
  have hj0: j ≠ 0:=by intro hz; subst j; simp [hzero] at ha
  have hb: |(j:ℝ)/(n:ℝ)| ≤ R:=
    hR _ (mem_image_of_mem Qci (Qau χ ha))
  have hn' : (0:ℝ) < n:=by exact_mod_cast hn
  rw [Qbm,QaB hn'] at hb
  have hjN: |(j:ℝ)| < N:=((QbX hn').mp hb).trans_lt (by nlinarith)
  apply hj
  rw [Finset.mem_erase,QcL]
  exact ⟨hj0,by exact_mod_cast (abs_le.mp hjN.le)⟩
end PkT
end
end
section
noncomputable section
open Set Function Filter Topology
open scoped Topology BigOperators
namespace PkT
def sE (χ: ℝ × Qaa→ ℝ) (p: ℝ × Qaa) : ℝ:=
  ∑ᶠ k: ℤ,χ (p.1+k,p.2)
lemma lO (χ: ℝ × Qaa→ ℝ) (a: Qaa) :
    Periodic (fun u=>sE χ (u,a)) 1:=by
  intro u
  have hh:=finsum_comp_equiv (Equiv.addRight (1: ℤ)) (f:=fun k: ℤ=>χ (u+k,a))
  simpa [sE,QbU,Qdv,add_assoc] using hh
lemma lL {χ: ℝ × Qaa→ ℝ}
    (hc: Qak χ) (p: ℝ × ℝ) :
    ∃ S: Finset ℤ, ∀ᶠ q in 𝓝 p,
      support (fun k: ℤ=>χ (q.1+k,(q.2:Qaa))) ⊆ (S: Set ℤ) :=by
  obtain ⟨R,hR⟩ :=(hc.image Qaz).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ :=QcK (R+|p.1|+1)
  refine ⟨Qcw (-(N:ℤ)) N,?_⟩
  filter_upwards [continuous_fst.tendsto p (Qeq p.1 (by norm_num: (0:ℝ)<1))] with q hq
  intro k hk
  have hq' : |q.1| < |p.1|+1:=by
    have hh:=Qde (q.1-p.1) p.1
    have hi: |q.1-p.1| < 1:=hq
    simpa only [Qda] using hh.trans_lt (by linarith: |q.1-p.1|+|p.1| < |p.1|+1)
  have hk' : |q.1+(k:ℝ)| ≤ R:=hR _ (mem_image_of_mem _ (Qau χ hk))
  have hz: |(k:ℝ)| < (N:ℝ) :=calc
    |(k:ℝ)| = |(q.1+k)-q.1| :=by congr 1; ring
    _≤ |q.1+k|+|q.1| :=abs_sub _ _
    _ < (N:ℝ) :=by linarith
  rw [Finset.mem_coe,QcL]
  exact_mod_cast (abs_le.mp hz.le)
lemma tI {χ: ℝ × Qaa→ ℝ}
    (hχ: rB χ) (hc: Qak χ) :
    rB (sE χ) :=by
  classical
  rw [rB,Qdy]
  intro p
  obtain ⟨S,hS⟩ :=lL hc p
  have hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun q: ℝ × ℝ=> ∑ k ∈ S,χ (q.1+k,(q.2:Qaa))) :=
    Qdz (fun _ _=>hχ.comp ((contDiff_fst.add QaW).prodMk Qcj))
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hS] with q hq
  exact finsum_eq_sum_of_support_subset _ hq
def tC (χ: ℝ × Qaa→ ℝ) (p: Qaa × Qaa) : ℝ:=
  (lO χ p.2).lift p.1
lemma aK {χ: ℝ × Qaa→ ℝ}
    (hχ: rB χ) (hc: Qak χ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>tC χ ((p.1:Qaa),(p.2:Qaa))) :=
  tI hχ hc
lemma kI {χ: ℝ × Qaa→ ℝ}
    (hχ: rB χ) (hc: Qak χ) :
    Qac (tC χ) :=by
  have hq: IsQuotientMap (fun p: ℝ × Qaa=>((p.1:Qaa),p.2)) :=
    (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id).isQuotientMap
      (QuotientAddGroup.continuous_mk.prodMap QaI)
      (QuotientAddGroup.mk_surjective.prodMap surjective_id)
  apply hq.continuous_iff.mpr
  exact (tI hχ hc).continuous
lemma cU {χ: ℝ × Qaa→ ℝ} {o: ℝ}
    (hs: support χ ⊆ Ioo o (o+1) ×ˢ univ) {u: ℝ} (hu: u ∈ Ioc o (o+1))
    (a: Qaa) : sE χ (u,a) = χ (u,a) :=by
  classical
  unfold sE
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
lemma jG {χ: ℝ × Qaa→ ℝ} {o: ℝ}
    (hs: support χ ⊆ Ioo o (o+1) ×ˢ univ) {u: ℝ} (hu: u ∈ Ioc o (o+1))
    (a: Qaa) : tC χ ((u:Qaa),a) = χ (u,a) :=
  cU hs hu a
end PkT
end
end
section
noncomputable section
open Set Function Filter Topology
open scoped Topology
namespace PkT
lemma nE {E: Type*} [QaJ E] [QaK ℝ E]
    {f: ℝ × Qaa→ E}
    (hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (f ∘ rC)) :
    (∀ a,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>f (x,a))) ∧
    Qac f∧ Qac (fun p: ℝ × Qaa=>Qad (fun x=>f (x,p.2)) p.1) :=by
  have ht a: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>f (x,a)) :=by
    obtain ⟨b,rfl⟩ :=Qep a
    exact hf.comp (contDiff_id.prodMk QaW)
  refine ⟨ht,aF.continuous_iff.mpr hf.continuous,?_⟩
  apply aF.continuous_iff.mpr
  have he (p: ℝ × ℝ) : Qad (fun x: ℝ=>f (x,(p.2:Qaa))) p.1=
      fderiv ℝ (f ∘ rC) p (1,0) :=by
    have hd: HasFDerivAt (f ∘ rC) (fderiv ℝ (f ∘ rC) p) p:=
      (hf.differentiable (by simp) p).hasFDerivAt
    have hh:=hd.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    simpa only [QbI,rC,id_eq] using hh.deriv
  change Qac (fun p: ℝ × ℝ=>Qad (fun x: ℝ=>f (x,(p.2:Qaa))) p.1)
  simp_rw [he]
  exact (hf.continuous_fderiv (by simp)).clm_apply Qbi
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
def dF (f: ℝ→ ℝ) (x: ℝ) : ℝ:= ∑ᶠ k: ℤ,f (x + k)
lemma dC (f: ℝ→ ℝ) : Periodic (dF f) 1:=by
  intro x
  have hh:=finsum_comp_equiv (Equiv.addRight (1: ℤ)) (f:=fun k: ℤ=>f (x + k))
  simpa [dF,QbU,Qdv,add_assoc] using hh
lemma nG {f: ℝ→ ℝ}
    (hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) f) (hc: Qak f) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (dF f) :=by
  classical
  rw [Qdy]
  intro x
  obtain ⟨R,hR⟩ :=hc.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ :=QcK (R + |x| + 1)
  let s: Finset ℤ:=Qcw (-(N: ℤ)) N
  have hs: ∀ᶠ y in 𝓝 x,support (fun k: ℤ=>f (y+k)) ⊆ (s: Set ℤ) :=by
    filter_upwards [Qeq x (by norm_num: (0: ℝ) < 1)] with y hy
    intro k hk
    have hy' : |y| < |x| + 1:=by
      have:=Qde (y-x) x
      have hy'' : |y-x| < 1:=hy
      simpa only [Qda] using this.trans_lt (by linarith: |y-x|+|x| < |x|+1)
    have hk' : |y+(k: ℝ)| ≤ R:=by
      simpa only [Qar] using hR (y+k) (Qau f hk)
    have hz: |(k: ℝ)| < (N: ℝ) :=calc
      |(k: ℝ)| = |(y+k)-y| :=by congr 1; ring
      _≤ |y+k| + |y| :=abs_sub _ _
      _ < ↑N:=by linarith
    have hh: -(N: ℝ) ≤ (k: ℝ) ∧ (k: ℝ) ≤ ↑N:=(abs_le.mp hz.le)
    show k ∈ Qcw (-(N: ℤ)) N
    rw [QcL]
    exact_mod_cast hh
  have hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun y=> ∑ k ∈ s,f (y+k)) :=
    Qdz fun k _=>hf.comp (contDiff_id.add QaW)
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hs] with y hy
  exact finsum_eq_sum_of_support_subset _ hy
lemma kE {f: ℝ→ ℝ} (hs: support f ⊆ Ioo (0: ℝ) 1)
    {x: ℝ} (hx: x ∈ Icc (0: ℝ) 1) : dF f x= f x:=by
  unfold dF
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
lemma tZ {f: ℝ→ ℝ} (hs: support f ⊆ Ioo (0: ℝ) 1) (x: ℝ) :
    dF f x= f (Int.fract x) :=by
  have hh:=(dC f).sub_zsmul_eq (x:=x) ⌊x⌋
  have he: dF f (Int.fract x) = dF f x:=by
    simpa only [Int.fract,QcM,QaE] using hh
  rw [← he]
  exact kE hs ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
structure zB (δ: ℝ) where
  ξ: ℝ→ ℝ
  ψ: ℝ→ ℝ
  kc: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ξ
  xG: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ
  fc: Qak ξ
  eF: Qak ψ
  ic: Qam ξ ⊆ Ioo (0: ℝ) 1
  lI: Qam ψ ⊆ Ioo δ (1-δ)
  oc: ∀ a ∈ Icc δ (1-δ),ξ a= 1
  ψ_one: ∀ a ∈ Icc (2*δ) (1-2*δ),ψ a= 1
  oa: ∀ a,0≤ ψ a
  pa: ∀ a,ψ a≤ 1
def ec (δ: ℝ) (hδ: 0 < δ) (hδ' : δ < 1/8) : zB δ:=by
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
    rw [Qby]
    constructor <;> linarith [ha.1,ha.2]
  · intro a ha
    apply ψ.one_of_mem_closedBall
    change |a-1/2| ≤ 1/2-2*δ
    rw [Qby]
    constructor <;> linarith [ha.1,ha.2]
def bP {δ: ℝ} (c: zB δ) : ℝ→ ℝ:=dF c.ψ
lemma ib {δ: ℝ} (c: zB δ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (bP c) :=
  nG c.xG c.eF
lemma fb {δ: ℝ} (c: zB δ) (hδ: 0 < δ)
    {a: ℝ} (ha: a ∈ Icc (0: ℝ) 1) : bP c a= c.ψ a:=by
  apply kE _ ha
  intro x hx
  have hh:=c.lI (Qau _ hx)
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
lemma kb {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (a: ℝ) :
    0≤ bP c a∧ bP c a≤ 1:=by
  have hs: support c.ψ ⊆ Ioo (0: ℝ) 1:=fun x hx=>by
    have hh:=c.lI (Qau _ hx)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  rw [bP,tZ hs]
  exact ⟨c.oa _,c.pa _⟩
lemma iX {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) :
    1-4*δ≤ ∫ a in Ioo (0: ℝ) 1,c.ψ a^2:=by
  have hs: Qak (fun a: ℝ=>c.ψ a^2) :=
    c.eF.comp_left (g:=fun t: ℝ=>t^2) (by norm_num)
  have hi: Integrable (fun a: ℝ=>c.ψ a^2) :=
    (c.xG.continuous.pow 2).integrable_of_hasCompactSupport hs
  calc
    1-4*δ= ∫ a in Icc (2*δ) (1-2*δ), (1: ℝ) :=by
      simp only [integral_const,Measure.restrict_apply_univ,QaC,QaE,
        Measure.real,Real.volume_Icc,Qbj (by linarith: 0≤ 1-2*δ-2*δ)]
      ring
    _= ∫ a in Icc (2*δ) (1-2*δ),c.ψ a^2:=by
      apply setIntegral_congr_fun QcN
      intro a ha
      change 1= c.ψ a^2
      rw [c.ψ_one a ha,one_pow]
    _≤ ∫ a in Ioo (0: ℝ) 1,c.ψ a^2:=by
      apply setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _=>Qaq _)
      exact Eventually.of_forall fun a ha=> ⟨by linarith [ha.1],by linarith [ha.2]⟩
lemma aZ {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) :
    (∫ a in Ioo (0: ℝ) 1, (1-c.ψ a^2)) ≤ 4*δ:=by
  have hs: Qak (fun a: ℝ=>c.ψ a^2) :=
    c.eF.comp_left (g:=fun t: ℝ=>t^2) (by norm_num)
  have hψ: Integrable (fun a: ℝ=>c.ψ a^2) :=
    (c.xG.continuous.pow 2).integrable_of_hasCompactSupport hs
  have hunit: IntegrableOn (fun _: ℝ=>(1: ℝ)) (Ioo (0: ℝ) 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_sub hunit hψ.integrableOn]
  have he: (∫ a in Ioo (0: ℝ) 1, (1: ℝ)) = 1:=by simp
  rw [he]
  linarith [iX c hδ hδ']
end PkT
namespace PkT
open Set Function MeasureTheory
open scoped Topology
def gB {δ: ℝ} (c: zB δ) (L β: ℝ) : ℝ→ ℝ:=
  dF (fun a=>c.ξ a*(L*a+β))
lemma dE {δ: ℝ} (c: zB δ) (L β: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (gB c L β) :=
  nG (c.kc.mul (contDiff_const.mul Qbn |>.add QaW))
    c.fc.mul_right
lemma yG {δ: ℝ} (c: zB δ) (L β: ℝ) :
    Periodic (gB c L β) 1:=dC _
lemma oF {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (L β: ℝ)
    {a: ℝ} (ha: a ∈ Icc δ (1-δ)) : gB c L β a= L*a+β:=by
  unfold gB
  rw [kE (fun x hx=>c.ic (Qau _ (left_ne_zero_of_mul hx)))
    (show a ∈ Icc (0:ℝ) 1 from ⟨by linarith [ha.1],by linarith [ha.2]⟩),c.oc a ha,QaX]
lemma qM {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (L β: ℝ)
    {a: ℝ} (ha: a ∈ Ioo δ (1-δ)) : Qad (gB c L β) a= L:=by
  have he: gB c L β=ᶠ[𝓝 a] (fun x=>L*x+β) :=by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    exact oF c hδ L β ⟨hb.1.le,hb.2.le⟩
  rw [he.deriv_eq]
  simp
def zG {δ: ℝ} (c: zB δ) (L β: ℝ) : Qaa→ ℝ:=
  (yG c L β).lift
lemma wT {δ: ℝ} (c: zB δ) (L β a: ℝ) :
    zG c L β (a: Qaa) = gB c L β a:=rfl
lemma sH {δ: ℝ} (c: zB δ) (L β: ℝ) :
    Qac (zG c L β) :=
by
  apply QdL
  exact (dE c L β).continuous
def vA {δ: ℝ} (c: zB δ) : Qaa→ ℝ:=
  (dC c.ψ).lift
lemma gI {δ: ℝ} (c: zB δ) (a: ℝ) :
    vA c (a: Qaa) = bP c a:=rfl
lemma mC {δ: ℝ} (c: zB δ) :
    Qac (vA c) :=
by
  apply QdL
  exact (ib c).continuous
lemma wE {δ: ℝ} (c: zB δ) (hδ: 0 < δ)
    (a: Qaa) : 0≤ vA c a∧ vA c a≤ 1:=by
  induction a using Quotient.inductionOn with
  | h a=>exact kb c hδ a
lemma tK {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) :
    (∫ a, (1-vA c a^2) ∂Qaf) ≤ 4*δ:=by
  have he:=QdM 1 0 (fun a=>(1-vA c a^2))
  simp only [QaY,QcO,ENNReal.ofReal_one,Qbp] at he
  rw [← he]
  change (∫ a in Ioc (0:ℝ) 1, (1-bP c a^2)) ≤ 4*δ
  have hi: (∫ a in Ioc (0:ℝ) 1, (1-bP c a^2)) =
      ∫ a in Ioo (0:ℝ) 1, (1-c.ψ a^2) :=by
    rw [integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro a ha
    dsimp only
    rw [fb c hδ ⟨ha.1.le,ha.2.le⟩]
  rw [hi]
  exact aZ c hδ hδ'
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
lemma vS (f: 𝓢(ℝ,ℂ)) {b: ℂ} (hb: 0 < b.re) :
    (∫ x: ℝ,f x * Qah (-Qag * b * x ^ 2)) =
      (1 / b ^ (1 / 2: ℂ)) * (∫ ξ: ℝ, (𝓕⁻ f) ξ *
        Qah (-Qag / b * ξ ^ 2)) :=by
  have hi: Integrable (fun x: ℝ=>Qah (-Qag * b * x ^ 2)) :=by
    have hb' : 0 < ((Qag: ℂ) * b).re:=by
      simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,QaL] using Qbo Real.pi_pos hb
    simpa only [neg_mul,mul_zero,zero_mul,QbW] using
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
    simpa only [hinv,QaC] using! h
  rw [h',fourier_gaussian_pi hb, ← integral_const_mul]
  congr 1
  ext x
  ring
lemma uK {b: ℂ} (hb: 0≤ b.re) (x: ℝ) :
    ‖Qah (-(Qag: ℂ) * b * x ^ 2)‖ ≤ 1:=by
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  have he: (-(Qag: ℂ) * b * (x: ℂ) ^ 2).re= -Qag * b.re * x ^ 2:=by
    simp [mul_re,mul_im,pow_two]
  rw [he]
  have:=QbN (QbN Real.pi_pos.le hb) (Qaq x)
  linarith
lemma wS (f: 𝓢(ℝ,ℂ)) {b: ℂ}
    (hb: 0≤ b.re) (hbslit: b ∈ Complex.slitPlane) :
    (∫ x: ℝ,f x * Qah (-Qag * b * x ^ 2)) =
      (1 / b ^ (1 / 2: ℂ)) * (∫ ξ: ℝ, (𝓕⁻ f) ξ *
        Qah (-Qag / b * ξ ^ 2)) :=by
  have hb0: b ≠ 0:=Complex.slitPlane_ne_zero hbslit
  have hparam: Tendsto (fun ε: ℝ=>b + (ε: ℂ)) (𝓝[>] 0) (𝓝 b) :=by
    have hcast: Tendsto (fun ε: ℝ=>(ε: ℂ)) (𝓝[>] 0) (𝓝 (0: ℂ)) :=
      (Complex.continuous_ofReal.tendsto (0: ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [QbW] using hcast.const_add b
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
    · exact Eventually.of_forall (fun ε=>by apply Qer; fun_prop)
    · filter_upwards [hre] with ε hε
      filter_upwards [] with x
      rw [Qay]
      exact (Qaw (uK hε.le x)
        (QaM (f x))).trans_eq (QaE _)
    · filter_upwards [] with x
      exact tendsto_const_nhds.mul (((hparam.const_mul _).mul_const _).cexp)
  have hintegral: Tendsto (fun ε: ℝ=> ∫ x: ℝ,
      (𝓕⁻ f) x * Qah (-Qag / (b + (ε: ℂ)) * x ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ x: ℝ, (𝓕⁻ f) x * Qah (-Qag / b * x ^ 2))) :=by
    refine tendsto_integral_filter_of_dominated_convergence (fun x=> ‖(𝓕⁻ f) x‖)
      ?_ ?_ (𝓕⁻ f).integrable.norm ?_
    · exact Eventually.of_forall (fun ε=>by apply Qer; fun_prop)
    · filter_upwards [hre] with ε hε
      filter_upwards [] with x
      rw [Qay,div_eq_mul_inv]
      have hb' : 0≤ (b + (ε: ℂ))⁻¹.re:=by
        rw [Complex.inv_re]
        exact Qdf hε.le (Complex.normSq_nonneg _)
      exact (Qaw (uK hb' x)
        (QaM ((𝓕⁻ f) x))).trans_eq (QaE _)
    · filter_upwards [] with x
      exact tendsto_const_nhds.mul (((tendsto_const_nhds.div hparam hb0).mul_const _).cexp)
  have hpow: Tendsto (fun ε: ℝ=>1 / (b + (ε: ℂ)) ^ (1 / 2: ℂ))
      (𝓝[>] 0) (𝓝 (1 / b ^ (1 / 2: ℂ))) :=by
    apply tendsto_const_nhds.div
    · exact (continuousAt_cpow_const hbslit).tendsto.comp hparam
    · exact cpow_ne_zero_iff.mpr (Or.inl hb0)
  have hr:=hpow.mul hintegral
  have hright:=hr.congr' (hre.mono (fun ε hε=>(vS f hε).symm))
  exact tendsto_nhds_unique hleft hright
lemma rb {t: ℝ} (ht: 0 < t) {z: ℂ} (hz: z ≠ 0) (w: ℂ) :
    ((t: ℂ) * z) ^ w= (t: ℂ) ^ w * z ^ w:=by
  rw [QdN (Qcx (ofReal_ne_zero.mpr ht.ne') hz),
    QdN (ofReal_ne_zero.mpr ht.ne'),
    QdN hz,Complex.log_ofReal_mul ht hz,
    ← Complex.ofReal_log ht.le,add_mul,QdO]
lemma qa {t: ℝ} (ht: 0 < t) :
    (Qan t: ℂ) / ((t: ℂ) * (-I)) ^ (1 / 2: ℂ) =
      Qah ((Qag: ℂ) / 4 * I) :=by
  have hs: (Qan t: ℂ) = (t: ℂ) ^ (1 / 2: ℂ) :=by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ht.le]
    norm_num
  rw [rb ht (neg_ne_zero.mpr I_ne_zero),hs,div_mul_eq_div_div,
    div_self (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ht.ne'))),
    QdN (neg_ne_zero.mpr I_ne_zero),Complex.log_neg_I,
    one_div, ← Complex.exp_neg]
  congr 1
  ring
lemma bZ (f: 𝓢(ℝ,ℂ)) : (∫ x: ℝ, (𝓕⁻ f) x) = f 0:=by
  have he: (𝓕 ((𝓕⁻ f: 𝓢(ℝ,ℂ)) : ℝ→ ℂ)) 0= f 0:=by
    rw [← SchwartzMap.fourier_coe,FourierTransform.fourier_fourierInv_eq]
  simpa [Real.fourier_eq] using he
lemma cQ (f: 𝓢(ℝ,ℂ)) {t: ℝ} (ht: 0 < t) :
    (Qan t: ℂ) * (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ))) =
      Qah ((Qag: ℂ) / 4 * I) *
        (∫ ξ: ℝ, (𝓕⁻ f) ξ * Qah (I * (-Qag / t * ξ^2: ℝ))) :=by
  have hb: 0≤ ((t: ℂ) * (-I)).re:=by simp
  have hslit: (t: ℂ) * (-I) ∈ Complex.slitPlane:=by
    rw [Complex.mem_slitPlane_iff]
    right
    simpa using ht.ne'
  have he:=wS f hb hslit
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
  rw [he, ← mul_assoc, ← div_eq_mul_one_div,qa ht]
lemma xS (f: 𝓢(ℝ,ℂ)) {t: ℝ} (ht: 0 < t) :
    ‖(Qan t: ℂ) * (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ))) -
      Qah ((Qag: ℂ) / 4 * I) * f 0‖ ≤
        (Qag / t) * (∫ ξ: ℝ,ξ^2 * ‖(𝓕⁻ f) ξ‖) :=by
  rw [cQ f ht, ← QbJ,Qay]
  have hnorm: ‖Qah ((Qag: ℂ) / 4 * I)‖ = 1:=by
    rw [Complex.norm_exp]
    simp
  rw [hnorm,QaX, ← bZ f]
  have hi: Integrable (fun ξ: ℝ=>(𝓕⁻ f) ξ *
      Qah (I * (-Qag / t * ξ^2: ℝ))) :=by
    apply ((𝓕⁻ f).integrable (μ:=volume)).mul_bdd
    · apply Qer
      fun_prop
    · filter_upwards [] with ξ
      have he: ‖Qah (I * (-Qag / t * ξ^2: ℝ))‖ = 1:=by
        rw [QaT I,QdA]
      exact he.le
  rw [← integral_sub hi (𝓕⁻ f).integrable]
  have hd: Integrable (fun ξ: ℝ=>ξ^2 * ‖(𝓕⁻ f) ξ‖) :=by
    have hh:=(𝓕⁻ f).integrable_pow_mul volume 2
    simpa only [Qar,sq_abs] using hh
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hd.const_mul (Qag / t))
  filter_upwards [] with ξ
  have heq: (𝓕⁻ f) ξ * Qah (I * (-Qag / t * ξ^2: ℝ)) - (𝓕⁻ f) ξ=
      (𝓕⁻ f) ξ * (Qah (I * (-Qag / t * ξ^2: ℝ)) - 1) :=by ring
  rw [heq,Qay]
  have he:=QeN (x:= -Qag / t * ξ^2)
  have he' : ‖Qah (I * (-Qag / t * ξ^2: ℝ)) - 1‖ ≤
      Qag / t * ξ^2:=by
    convert he using 1
    rw [Qar,QaS,Qbm,abs_neg,QaB Real.pi_pos,
      QaB ht,QaA (Qaq ξ)]
  calc
    ‖(𝓕⁻ f) ξ‖ * ‖Qah (I * (-Qag / t * ξ^2: ℝ)) - 1‖ ≤
        ‖(𝓕⁻ f) ξ‖ * (Qag / t * ξ^2) :=
      Qaw he' (QaM _)
    _= _:=by ring
lemma yS (f: 𝓢(ℝ,ℂ)) :
    Tendsto (fun t: ℝ=>(Qan t: ℂ) *
        (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ)))) atTop
      (𝓝 (Qah ((Qag: ℂ) / 4 * I) * f 0)) :=by
  have hlim: Tendsto (fun t: ℝ=>(Qan t: ℂ) *
      (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ))) -
        Qah ((Qag: ℂ) / 4 * I) * f 0) atTop (𝓝 0) :=by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_gt_atTop (0: ℝ)] with t ht
      exact xS f ht
    · simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const
        (∫ ξ: ℝ,ξ^2 * ‖(𝓕⁻ f) ξ‖)
  simpa using hlim.add_const (Qah ((Qag: ℂ) / 4 * I) * f 0)
lemma eR {f: ℝ→ ℂ} (hf: Qak f)
    (hsm: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) f) :
    Tendsto (fun t: ℝ=>(Qan t: ℂ) *
        (∫ x: ℝ,f x * Qah (I * (Qag * t * x^2: ℝ)))) atTop
      (𝓝 (Qah ((Qag: ℂ) / 4 * I) * f 0)) :=
  yS (hf.toSchwartzMap hsm)
lemma zS {a b t: ℝ} (ht: t ≠ 0)
    {φ φ' : ℝ→ ℝ} {B B' : ℝ→ ℂ}
    (hφ: ∀ x ∈ uIcc a b,Qbq φ (φ' x) x)
    (hB: ∀ x ∈ uIcc a b,Qbq B (B' x) x)
    (hφ' : QbO φ' (uIcc a b))
    (hB' : Qch B' volume a b) :
    (∫ x in a..b,B x * (φ' x: ℂ) * Qah (I * (t * φ x: ℝ))) =
      (1 / (I * (t: ℂ))) *
        (B b * Qah (I * (t * φ b: ℝ)) -
          B a * Qah (I * (t * φ a: ℝ)) -
            ∫ x in a..b,B' x * Qah (I * (t * φ x: ℝ))) :=by
  have hv (x: ℝ) (hx: x ∈ uIcc a b) :
      Qbq (fun x=>Qah (I * (t * φ x: ℝ)))
        (Qah (I * (t * φ x: ℝ)) * (I * (t * φ' x: ℝ))) x:=by
    exact (((hφ x hx).const_mul t).ofReal_comp.const_mul I).cexp
  have hφc: QbO φ (uIcc a b) :=
    fun x hx=>(hφ x hx).continuousAt.continuousWithinAt
  have hvi: Qch
      (fun x=>Qah (I * (t * φ x: ℝ)) * (I * (t * φ' x: ℝ))) volume a b:=by
    apply QdP
    fun_prop
  have he:=intervalIntegral.integral_mul_deriv_eq_deriv_mul hB hv hB' hvi
  have hj: (∫ x in a..b,B x * (Qah (I * (t * φ x: ℝ)) *
      (I * (t * φ' x: ℝ)))) = (I * (t: ℂ)) *
        (∫ x in a..b,B x * (φ' x: ℂ) * Qah (I * (t * φ x: ℝ))) :=by
    rw [← Qcg]
    apply QdQ
    intro x _
    push_cast
    ring
  rw [hj] at he
  rw [← he]
  field_simp [ofReal_ne_zero.mpr ht]
lemma aT {a b t: ℝ} (hab: a≤ b) (ht: t ≠ 0)
    {φ φ' : ℝ→ ℝ} {B B' : ℝ→ ℂ}
    (hφ: ∀ x ∈ uIcc a b,Qbq φ (φ' x) x)
    (hB: ∀ x ∈ uIcc a b,Qbq B (B' x) x)
    (hφ' : QbO φ' (uIcc a b))
    (hB' : Qch B' volume a b) :
    ‖∫ x in a..b,B x * (φ' x: ℂ) * Qah (I * (t * φ x: ℝ))‖ ≤
      (1 / |t|) * (‖B b‖ + ‖B a‖ + ∫ x in a..b, ‖B' x‖) :=by
  rw [zS ht hφ hB hφ' hB',Qay]
  have he (r: ℝ) : ‖Qah (I * (r: ℂ))‖ = 1:=by
    rw [QaT I,QdA]
  have hc: ‖1 / (I * (t: ℂ))‖ = 1 / |t| :=by simp
  rw [hc]
  apply Qaw _ (by positivity)
  calc
    ‖B b * Qah (I * (t * φ b: ℝ)) -
      B a * Qah (I * (t * φ a: ℝ)) -
        ∫ x in a..b,B' x * Qah (I * (t * φ x: ℝ))‖ ≤
      ‖B b * Qah (I * (t * φ b: ℝ)) -
        B a * Qah (I * (t * φ a: ℝ))‖ +
          ‖∫ x in a..b,B' x * Qah (I * (t * φ x: ℝ))‖ :=QdB _ _
    _≤ (‖B b‖ + ‖B a‖) + ∫ x in a..b, ‖B' x‖ :=by
      apply Qbr
      · simpa only [Qay,he,QaE] using
          QdB (B b * Qah (I * (t * φ b: ℝ)))
            (B a * Qah (I * (t * φ a: ℝ)))
      · simpa only [Qay,he,QaE] using
          Qes hab
            (f:=fun x=>B' x * Qah (I * (t * φ x: ℝ)))
lemma kY {a b r: ℝ} (hab: a≤ b) (hr: 0 < r)
    {q q' : ℝ→ ℝ}
    (hq: ∀ x ∈ Icc a b,Qbq q (q' x) x)
    (hqc: QbO q' (Icc a b))
    (hsep: ∀ x ∈ Icc a b,r≤ |q x|) :
    (∫ x in a..b,q' x / q x ^ 2) = (q a)⁻¹ - (q b)⁻¹∧
      (∫ x in a..b,q' x / q x ^ 2) ≤ 2 / r:=by
  have hne (x: ℝ) (hx: x ∈ Icc a b) : q x ≠ 0:=by
    intro hz
    have:=hsep x hx
    simp only [hz,Qck] at this
    linarith
  have hc: QbO q (Icc a b) :=
    fun x hx=>(hq x hx).continuousAt.continuousWithinAt
  have hi: Qch (fun x=>q' x / q x ^ 2) volume a b:=by
    apply QdP
    rw [uIcc_of_le hab]
    exact hqc.div (hc.pow 2) (fun x hx=>pow_ne_zero _ (hne x hx))
  have hd: ∀ x ∈ uIcc a b,Qbq (fun x=> -(q x)⁻¹) (q' x / q x ^ 2) x:=by
    rw [uIcc_of_le hab]
    intro x hx
    simpa only [Pi.neg_apply,Pi.inv_apply,neg_div,Qbs] using!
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
    _≤ 1 / r + 1 / r:=Qbr (bound a ⟨Qbf,hab⟩) (bound b ⟨hab,Qbf⟩)
    _= 2 / r:=by ring
lemma zI {a b t r C₀ C₁: ℝ}
    (hab: a≤ b) (ht: t ≠ 0) (hr: 0 < r) (hC₀: 0≤ C₀) (hC₁: 0≤ C₁)
    {φ q q' : ℝ→ ℝ} {A A' : ℝ→ ℂ}
    (hφ: ∀ x ∈ Icc a b,Qbq φ (q x) x)
    (hq: ∀ x ∈ Icc a b,Qbq q (q' x) x)
    (hA: ∀ x ∈ Icc a b,Qbq A (A' x) x)
    (hqc: QbO q' (Icc a b)) (hAc: QbO A' (Icc a b))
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
  have hc: QbO q (Icc a b) :=
    fun x hx=>(hq x hx).continuousAt.continuousWithinAt
  have hAf: QbO A (Icc a b) :=
    fun x hx=>(hA x hx).continuousAt.continuousWithinAt
  let B:=fun x=>A x / (q x: ℂ)
  let B' :=fun x=>A' x / (q x: ℂ) - A x * (q' x / q x ^ 2: ℝ)
  have hB: ∀ x ∈ uIcc a b,Qbq B (B' x) x:=by
    rw [uIcc_of_le hab]
    intro x hx
    have he: B' x= (A' x * (q x: ℂ) - A x * (q' x: ℂ)) / (q x: ℂ)^2:=by
      dsimp only [B']
      push_cast
      field_simp [ofReal_ne_zero.mpr (hne x hx)]
    rw [he]
    exact (hA x hx).div (hq x hx).ofReal_comp (ofReal_ne_zero.mpr (hne x hx))
  have hBc: QbO B' (Icc a b) :=by
    dsimp [B']
    exact (hAc.div (Complex.continuous_ofReal.comp_continuousOn hc) (fun x hx=>ofReal_ne_zero.mpr (hne x hx))).sub
      (hAf.mul (Complex.continuous_ofReal.comp_continuousOn
        (hqc.div (hc.pow 2) (fun x hx=>pow_ne_zero _ (hne x hx)))))
  have hBi: Qch B' volume a b:=by
    apply QdP
    simpa only [uIcc_of_le hab] using hBc
  have hbound (x: ℝ) (hx: x ∈ Icc a b) : ‖B x‖ ≤ C₀ / r:=by
    dsimp [B]
    rw [norm_div,norm_real,Qar]
    exact div_le_div₀ hC₀ (hAb x hx) hr (hsep x hx)
  have hbound' (x: ℝ) (hx: x ∈ Icc a b) :
      ‖B' x‖ ≤ C₁ / r + C₀ * (q' x / q x ^ 2) :=by
    dsimp [B']
    calc
      ‖A' x / (q x: ℂ) - A x * (q' x / q x ^ 2: ℝ)‖ ≤
        ‖A' x / (q x: ℂ)‖ + ‖A x * (q' x / q x ^ 2: ℝ)‖ :=QdB _ _
      _≤ C₁ / r + C₀ * (q' x / q x ^ 2) :=by
        apply Qbr
        · rw [norm_div,norm_real,Qar]
          exact div_le_div₀ hC₁ (hA'b x hx) hr (hsep x hx)
        · rw [Qay,norm_real,Qar,
            QaA (Qdf (hqpos x hx) (Qaq _))]
          exact QbY (hAb x hx)
            (Qdf (hqpos x hx) (Qaq _))
  have hiq: Qch (fun x=>q' x / q x ^ 2) volume a b:=by
    apply QdP
    rw [uIcc_of_le hab]
    exact hqc.div (hc.pow 2) (fun x hx=>pow_ne_zero _ (hne x hx))
  have hint: (∫ x in a..b, ‖B' x‖) ≤ (b - a) * (C₁ / r) + C₀ * (2 / r) :=by
    calc
      (∫ x in a..b, ‖B' x‖) ≤ (∫ x in a..b,C₁ / r + C₀ * (q' x / q x ^ 2)) :=
        intervalIntegral.integral_mono_on hab hBi.norm
          ((Qct).add (hiq.const_mul C₀)) hbound'
      _= (b - a) * (C₁ / r) + C₀ * (∫ x in a..b,q' x / q x ^ 2) :=by
        rw [QdK Qct (hiq.const_mul C₀),
          Qet,Qcg,QaC]
      _≤ _:=add_le_add_right (Qaw
        (kY hab hr hq hqc hsep).2 hC₀) _
  have heq: (∫ x in a..b,B x * (q x: ℂ) * Qah (I * (t * φ x: ℝ))) =
      (∫ x in a..b,A x * Qah (I * (t * φ x: ℝ))) :=by
    apply QdQ
    rw [uIcc_of_le hab]
    intro x hx
    simp only [B,div_mul_cancel₀ (A x) (ofReal_ne_zero.mpr (hne x hx))]
  have hh:=aT hab ht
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
lemma jX {φ: ℝ→ ℝ} (hφ: Qab ℝ 3 φ)
    {v x M: ℝ} (hv: Qad φ v= 0)
    (hM: ∀ u ∈ uIcc v x, |Qal 3 φ u| ≤ M) :
    |φ x - φ v - (Qal 2 φ v) / 2 * (x - v)^2| ≤
      M * |x - v|^3 / 6:=by
  by_cases h: v= x
  · subst x
    simp
  have hu:=uniqueDiffOn_uIcc h
  have ht: taylorWithinEval φ 2 (uIcc v x) v x=
      φ v + (Qal 2 φ v) / 2 * (x - v)^2:=by
    rw [taylorWithinEval_succ φ 1,taylorWithinEval_succ φ 0,taylor_within_zero_eval]
    rw [QeO hu (hφ.of_le (by norm_num)).contDiffAt (left_mem_uIcc),
      QeO hu (hφ.of_le (by norm_num)).contDiffAt (left_mem_uIcc)]
    simp only [Qdg,hv,QaY,Nat.factorial_zero,Nat.factorial_one,
      Nat.cast_one,Nat.cast_zero,QaX,pow_one,QaC,mul_zero,QbW]
    ring
  obtain ⟨u,hu',he⟩ :=taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) h hφ.contDiffOn
  rw [ht] at he
  have hu'' : u ∈ uIcc v x:= ⟨hu'.1.le,hu'.2.le⟩
  norm_num at he
  rw [show φ x - φ v - Qal 2 φ v / 2 * (x-v)^2=
    φ x - (φ v + Qal 2 φ v / 2 * (x-v)^2) by ring,he,
      Qbm,QaS,abs_pow]
  norm_num
  exact Qdc (QbY (hM u hu'') (by positivity)) (by norm_num)
lemma lY (s t: ℝ) :
    ‖Qah (I * (s: ℂ)) - Qah (I * (t: ℂ))‖ ≤ |s - t| :=by
  have he: Qah (I * (s: ℂ)) - Qah (I * (t: ℂ)) =
      Qah (I * (t: ℂ)) * (Qah (I * ((s - t: ℝ) : ℂ)) - 1) :=by
    rw [QbJ, ← QdO,QaE]
    congr 2
    push_cast
    ring
  rw [he,Qay,QaT I,QdA,QaX]
  simpa only [Qar] using QeN (x:=s-t)
lemma zR {φ: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hφ: Qab ℝ 3 φ) (hA: Qab ℝ 1 A)
    {r t C₀ C₁ M: ℝ} (hr: 0≤ r) (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: φ 0= 0) (hcrit: Qad φ 0= 0) (hsecond: Qal 2 φ 0= 2 * Qag)
    (hM: ∀ x ∈ Icc (-r) r, |Qal 3 φ x| ≤ M)
    (hAb: ‖A 0‖ ≤ C₀) (hA'b: ∀ x ∈ Icc (-r) r, ‖Qad A x‖ ≤ C₁) :
    ‖(∫ x in -r..r,A x * Qah (I * (t * φ x: ℝ))) -
        A 0 * (∫ x in -r..r,Qah (I * (Qag * t * x^2: ℝ)))‖ ≤
      2 * r * (C₁ * r + C₀ * (|t| * M * r^3 / 6)) :=by
  have h0: (0: ℝ) ∈ Icc (-r) r:= ⟨by linarith,hr⟩
  have ha (x: ℝ) (hx: x ∈ Icc (-r) r) : ‖A x - A 0‖ ≤ C₁ * r:=by
    have h:=Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _=>hA.differentiable (by norm_num) x) hA'b (Qcl (-r) r) h0 hx
    simp only [QaL,Qar] at h
    exact h.trans (Qaw (abs_le.mpr hx) hC₁)
  have hp (x: ℝ) (hx: x ∈ Icc (-r) r) : |φ x - Qag * x^2| ≤ M * r^3 / 6:=by
    have h:=jX hφ hcrit (fun u hu=>hM u (uIcc_subset_Icc h0 hx hu))
    simp only [hzero,hsecond,QaL,mul_div_cancel_left₀ _ (by norm_num: (2: ℝ) ≠ 0)] at h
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
          Qah (I * (Qag * t * x^2: ℝ)))‖ :=Qcy _ _
      _≤ C₁*r + C₀*(|t| *M*r^3/6) :=by
        apply Qbr
        · rw [Qay,QaT I,QdA,QaE]
          exact ha x hx
        · rw [Qay]
          apply mul_le_mul hAb _ (QaM _) hC₀
          calc
            _≤ |t * φ x - Qag * t * x^2| :=lY _ _
            _= |t| * |φ x - Qag * x^2| :=by rw [← QaS]; congr 1; ring
            _≤ |t| * (M*r^3/6) :=Qaw (hp x hx) (QaF _)
            _= _:=by ring
  specialize hh (fun x hx=>hpoint x (by
    rw [uIoc_of_le (by linarith: -r≤ r)] at hx
    exact ⟨hx.1.le,hx.2⟩))
  convert hh using 1
  rw [QaA (by linarith: 0≤ r - -r)]
  ring
lemma cZ {q: ℝ→ ℝ} {R c: ℝ}
    (hR: 0≤ R) (hq: QcP ℝ q) (hq0: q 0= 0)
    (hc: ∀ x ∈ Icc (-R) R,c≤ Qad q x) :
    ∀ x ∈ Icc (-R) R,c * |x| ≤ |q x| :=by
  intro x hx
  have h:=(Qcl (-R) R).mul_sub_le_image_sub_of_le_deriv
    hq.continuous.continuousOn hq.differentiableOn
    (fun x hx=>hc x (QbZ hx))
  have h0: (0: ℝ) ∈ Icc (-R) R:= ⟨by linarith,hR⟩
  rcases le_total 0 x with hp | hn
  · have hh:=h 0 h0 x hx hp
    rw [hq0,QaL,QaL] at hh
    rw [QaA hp]
    exact hh.trans (Qbx _)
  · have hh:=h x hx 0 h0 hn
    rw [hq0,Qcz,Qcz] at hh
    rw [QcI hn]
    exact hh.trans (neg_le_abs _)
lemma vG {φ: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hφ: Qab ℝ 3 φ) (hA: Qab ℝ 2 A)
    {a b R c r t C₀ C₁: ℝ}
    (hab: a≤ b) (ha: -R≤ a) (hb: b≤ R) (ht: t ≠ 0) (hr: 0 < r)
    (hc: 0 < c) (hC₀: 0≤ C₀) (hC₁: 0≤ C₁)
    (hcrit: Qad φ 0= 0)
    (hsecond: ∀ x ∈ Icc (-R) R,c≤ Qal 2 φ x)
    (hsep: ∀ x ∈ Icc a b,r≤ |x|)
    (hAb: ∀ x ∈ Icc (-R) R, ‖A x‖ ≤ C₀)
    (hA'b: ∀ x ∈ Icc (-R) R, ‖Qad A x‖ ≤ C₁) :
    ‖∫ x in a..b,A x * Qah (I * (t * φ x: ℝ))‖ ≤
      (4 * C₀ + 2 * R * C₁) / (|t| * (c * r)) :=by
  have hR: 0≤ R:=by linarith
  have hsub: Icc a b ⊆ Icc (-R) R:=Icc_subset_Icc ha hb
  have hq: Qab ℝ 2 (Qad φ) :=by simpa using (hφ.of_le (by norm_num: (2: Qae ℕ∞) + 1≤ 3)).deriv'
  have hqa: QcP ℝ (Qad φ) :=hq.differentiable (by norm_num)
  have hd: ∀ x,Qad (Qad φ) x= Qal 2 φ x:=by
    intro x
    rw [QcQ,Qdg]
  have hco:=cZ hR hqa hcrit (by simpa only [hd] using hsecond)
  have h:=zI hab ht (Qbo hc hr) hC₀ hC₁
    (φ:=φ) (q:=Qad φ) (q' :=Qad (Qad φ)) (A:=A) (A' :=Qad A)
    (fun x _=>(hφ.differentiable (by norm_num) x).hasDerivAt)
    (fun x _=>(hqa x).hasDerivAt)
    (fun x _=>(hA.differentiable (by norm_num) x).hasDerivAt)
    (hq.continuous_deriv (by norm_num)).continuousOn
    (hA.continuous_deriv (by norm_num)).continuousOn
    (fun x hx=>hc.le.trans (by simpa only [hd] using hsecond x (hsub hx)))
    (fun x hx=>(Qaw (hsep x hx) hc.le).trans (hco x (hsub hx)))
    (fun x hx=>hAb x (hsub hx)) (fun x hx=>hA'b x (hsub hx))
  refine h.trans ?_
  apply Qdc _ (by positivity)
  gcongr
  linarith
lemma aJ (x: ℝ) : Qad (fun x: ℝ=>Qag*x^2) x= 2*Qag*x:=by
  convert ((hasDerivAt_id x).pow 2).const_mul Qag |>.deriv using 1 <;>
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,QaE]; ring
lemma kG (x: ℝ) : Qal 2 (fun x: ℝ=>Qag*x^2) x= 2*Qag:=by
  rw [QcQ,Qdg]
  rw [show Qad (fun x: ℝ=>Qag*x^2) = fun x=>2*Qag*x from funext aJ]
  exact ((hasDerivAt_id x).const_mul (2*Qag)).deriv.trans (QaE _)
lemma cP {F: ℝ→ ℂ} (hF: Qac F) (R r: ℝ) :
    (∫ x in -R..R,F x) = ((∫ x in -R..-r,F x) + (∫ x in -r..r,F x)) +
      (∫ x in r..R,F x) :=by
  rw [Qdx (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    Qdx (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
lemma dP {φ: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hφ: Qab ℝ 3 φ) (hA: Qab ℝ 2 A)
    {R c r t C₀ C₁ M: ℝ} (hr: 0 < r) (hrR: r≤ R) (ht: t ≠ 0)
    (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: φ 0= 0) (hcrit: Qad φ 0= 0)
    (hsecond0: Qal 2 φ 0= 2 * Qag)
    (hsecond: ∀ x ∈ Icc (-R) R,c≤ Qal 2 φ x)
    (hM: ∀ x ∈ Icc (-R) R, |Qal 3 φ x| ≤ M)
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
    vG hφ hA (neg_le_neg hrR) Qbf (by linarith) ht hr hc hC₀ hC₁
      hcrit hsecond (fun x hx=>by rw [QcI (by linarith [hx.2])]; linarith [hx.2]) hAb hA'b
  have hFR: ‖∫ x in r..R,F x‖ ≤ K:=
    vG hφ hA hrR (by linarith) Qbf ht hr hc hC₀ hC₁
      hcrit hsecond (fun x hx=>(Qbx x).trans' hx.1) hAb hA'b
  have hqsm: Qab ℝ 3 (fun x: ℝ=>Qag*x^2) :=by fun_prop
  have hq0: Qad (fun x: ℝ=>Qag*x^2) 0= 0:=by rw [aJ]; ring
  have hqsec: ∀ x ∈ Icc (-R) R,c≤ Qal 2 (fun x: ℝ=>Qag*x^2) x:=by
    intro x _; rwa [kG]
  have hB: Qab ℝ 2 (fun _: ℝ=>A 0) :=QaW
  have hBb: ∀ x ∈ Icc (-R) R, ‖(fun _: ℝ=>A 0) x‖ ≤ C₀:=fun _ _=>hAb 0 h0
  have hB'b: ∀ x ∈ Icc (-R) R, ‖Qad (fun _: ℝ=>A 0) x‖ ≤ C₁:=by
    intro x _; simpa using hC₁
  have hQL: ‖∫ x in -R..-r,Q x‖ ≤ K:=
    vG hqsm hB (neg_le_neg hrR) Qbf (by linarith) ht hr hc hC₀ hC₁
      hq0 hqsec (fun x hx=>by rw [QcI (by linarith [hx.2])]; linarith [hx.2]) hBb hB'b
  have hQR: ‖∫ x in r..R,Q x‖ ≤ K:=
    vG hqsm hB hrR (by linarith) Qbf ht hr hc hC₀ hC₁
      hq0 hqsec (fun x hx=>(Qbx x).trans' hx.1) hBb hB'b
  have hlocal:=zR hφ (hA.of_le (by norm_num))
    hr.le hC₀ hC₁ hM₀ hzero hcrit hsecond0
    (fun x hx=>hM x (hsub hx)) (hAb 0 h0) (fun x hx=>hA'b x (hsub hx)) (t:=t)
  have heQ (a b: ℝ) : (∫ x in a..b,Q x) =
      A 0 * (∫ x in a..b,Qah (I * (Qag * t * x^2: ℝ))) :=by
    rw [← Qcg]
    apply QdQ
    intro x _; dsimp [Q]; congr 3; ring_nf
  rw [← heQ,cP hFc R r,cP hQc R r]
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
      ‖(∫ x in r..R,F x) - (∫ x in r..R,Q x)‖ :=(Qcy _ _).trans (Qbr (Qcy _ _) Qbf)
    _≤ (2*r*(C₁*r+C₀*(|t| *M*r^3/6)) + (K+K)) + (K+K) :=by
      exact Qbr (Qbr hlocal ((QdB _ _).trans (Qbr hFL hQL)))
        ((QdB _ _).trans (Qbr hFR hQR))
    _= _:=by dsimp [K]; ring
lemma fL {φ: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hφ: Qab ℝ 3 φ) (hA: Qab ℝ 2 A)
    {R c s C₀ C₁ M: ℝ} (hs: 0 < s) (hrR: 1/s^4≤ R)
    (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: φ 0= 0) (hcrit: Qad φ 0= 0)
    (hsecond0: Qal 2 φ 0= 2 * Qag)
    (hsecond: ∀ x ∈ Icc (-R) R,c≤ Qal 2 φ x)
    (hM: ∀ x ∈ Icc (-R) R, |Qal 3 φ x| ≤ M)
    (hAb: ∀ x ∈ Icc (-R) R, ‖A x‖ ≤ C₀)
    (hA'b: ∀ x ∈ Icc (-R) R, ‖Qad A x‖ ≤ C₁) :
    ‖(Qan (s^10) : ℂ) * ((∫ x in -R..R,A x * Qah (I * (s^10 * φ x: ℝ))) -
        A 0 * (∫ x in -R..R,Qah (I * (Qag * s^10 * x^2: ℝ))))‖ ≤
      2*C₁/s^3 + C₀*M/(3*s) + 4*(4*C₀+2*R*C₁)/(c*s) :=by
  have he: Qan (s^10) = s^5:=by
    rw [show s^10= (s^5)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [Qay,norm_real,Qar,he,QaB (pow_pos hs 5)]
  have h:=dP hφ hA (by positivity: 0 < 1/s^4) hrR
    (pow_ne_zero 10 hs.ne') hc hπ hC₀ hC₁ hM₀ hzero hcrit hsecond0 hsecond hM hAb hA'b
  have hh:=Qaw h (by positivity: 0≤ s^5)
  refine hh.trans_eq ?_
  rw [QaB (pow_pos hs 10)]
  field_simp
  ring
lemma xF {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {R c C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: ∀ a,φ a 0= 0) (hcrit: ∀ a,Qad (φ a) 0= 0)
    (hsecond0: ∀ a,Qal 2 (φ a) 0= 2 * Qag)
    (hsecond: ∀ a x,x ∈ Icc (-R) R→ c≤ Qal 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc (-R) R→ |Qal 3 (φ a) x| ≤ M)
    (hAb: ∀ a x,x ∈ Icc (-R) R→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (-R) R→ ‖Qad (A a) x‖ ≤ C₁) :
    Qbz (fun t: ℝ=>fun a=>(Qan t: ℂ) *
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
    simpa only [QbW] using Tendsto.add (Tendsto.add h₁ h₂) h₃
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0: ℝ),hr.eventually (Qdh hR),
    hlim.eventually (Qdh hε)] with t ht htR htε
  intro a
  have hs: 0 < s t:=Real.rpow_pos_of_pos ht _
  have he: (s t)^10= t:=Real.rpow_inv_natCast_pow ht.le (by norm_num)
  rw [dist_comm,Qca]
  have hh:=fL (hφ a) (hA a) hs htR.le hc hπ hC₀ hC₁ hM₀
    (hzero a) (hcrit a) (hsecond0 a) (hsecond a) (hM a) (hAb a) (hA'b a)
  rw [he] at hh
  exact hh.trans_lt htε
lemma kX (x: ℝ) : Qal 3 (fun x: ℝ=>Qag*x^2) x= 0:=by
  rw [QcQ,
    show Qal 2 (fun x: ℝ=>Qag*x^2) = fun _=>2*Qag from funext kG]
  exact deriv_const x (2*Qag)
lemma yU {R: ℝ} (hR: 0 < R) :
    Tendsto (fun t: ℝ=>(Qan t: ℂ) *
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
    simp only [B,norm_real,Qar,QaA b.nonneg]
    exact b.le_one
  obtain ⟨C₁,hC₁⟩ :=isCompact_Icc.exists_bound_of_continuousOn
    (hBsm.continuous_deriv (by norm_num)).continuousOn (s:=Icc (-R) R)
  have hC₁pos: 0≤ C₁:=(QaM _).trans (hC₁ 0 h0)
  have hQsm: Qab ℝ 3 (fun x: ℝ=>Qag*x^2) :=by fun_prop
  have hQ0: Qad (fun x: ℝ=>Qag*x^2) 0= 0:=by rw [aJ]; ring
  have hu:=xF
    (α:=Unit) (φ:=fun _ x=>Qag*x^2) (A:=fun _=>B)
    (fun _=>hQsm) (fun _=>hBsm.of_le (by exact WithTop.coe_le_coe.mpr (Qbv: (2: ℕ∞) ≤ ⊤))) hR
    (c:=2*Qag) (by positivity) Qbf (C₀:=1) (by norm_num) hC₁pos
    (M:=0) (by norm_num) (fun _=>by simp) (fun _=>hQ0)
    (fun _=>kG 0)
    (fun _ x _=>by rw [kG])
    (fun _ x _=>by rw [kX]; simp)
    (fun _ x _=>hBb x) (fun _ x hx=>hC₁ x hx)
  have hdiff:=hu.tendsto_at ()
  simp only [hB0,QaX] at hdiff
  have hsupport: QaO B ⊆ Ioc (-R) R:=by
    intro x hx
    have hbx: x ∈ QaO (b: ℝ→ ℝ) :=by
      simpa only [Function.mem_support,B,ofReal_ne_zero] using hx
    rw [b.support_eq,Metric.mem_ball,Real.dist_eq,QaL,abs_lt] at hbx
    dsimp [b] at hbx
    exact ⟨by linarith [hbx.1],by linarith [hbx.2]⟩
  have hint (t: ℝ) : (∫ x in -R..R,B x * Qah (I * (Qag*t*x^2: ℝ))) =
      (∫ x: ℝ,B x * Qah (I * (Qag*t*x^2: ℝ))) :=
    Qeu
      ((Function.support_mul_subset_left _ _).trans hsupport)
  have hbcomp: Qak B:=b.hasCompactSupport.comp_left ofReal_zero
  have hBlim:=eR hbcomp hBsm
  simp only [hB0,QaE] at hBlim
  simp_rw [← hint] at hBlim
  have he (t x: ℝ) : t*(Qag*x^2) = Qag*t*x^2:=by ring
  simp only [he] at hdiff
  have hh:=hBlim.sub hdiff
  simp only [QaL] at hh
  convert hh using 1
  ext t
  ring
lemma dQ {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {R c C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: ∀ a,φ a 0= 0) (hcrit: ∀ a,Qad (φ a) 0= 0)
    (hsecond0: ∀ a,Qal 2 (φ a) 0= 2 * Qag)
    (hsecond: ∀ a x,x ∈ Icc (-R) R→ c≤ Qal 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc (-R) R→ |Qal 3 (φ a) x| ≤ M)
    (hAb: ∀ a x,x ∈ Icc (-R) R→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (-R) R→ ‖Qad (A a) x‖ ≤ C₁) :
    Qbz (fun t: ℝ=>fun a=>(Qan t: ℂ) *
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))))
      (fun a=>A a 0 * Qah ((Qag: ℂ) / 4 * I)) atTop:=by
  have hu:=xF hφ hA hR hc hπ hC₀ hC₁ hM₀
    hzero hcrit hsecond0 hsecond hM hAb hA'b
  have hQ:=yU hR
  have h0: (0: ℝ) ∈ Icc (-R) R:= ⟨by linarith,hR.le⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hε' : 0 < ε / (2 * (C₀ + 1)) :=by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε/2) (by positivity),
    (tendsto_def.mp hQ) _ (Qeq _ hε')] with t ht hQt
  intro a
  change dist _ _ < _ at hQt
  rw [Qcb] at hQt
  have hh:=ht a
  rw [dist_comm,Qca] at hh
  rw [dist_comm,Qcb]
  have he: (Qan t: ℂ) *
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))) -
      A a 0 * Qah ((Qag: ℂ)/4*I) =
    (Qan t: ℂ) * ((∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))) -
      A a 0 * (∫ x in -R..R,Qah (I * (Qag*t*x^2: ℝ)))) +
      A a 0 * ((Qan t: ℂ) * (∫ x in -R..R,Qah (I * (Qag*t*x^2: ℝ))) -
        Qah ((Qag: ℂ)/4*I)) :=by ring
  rw [he]
  refine (Qcy _ _).trans_lt ?_
  have hprod: ‖A a 0 * ((Qan t: ℂ) *
      (∫ x in -R..R,Qah (I * (Qag*t*x^2: ℝ))) -
        Qah ((Qag: ℂ)/4*I))‖ < ε/2:=by
    rw [Qay]
    calc
      _≤ C₀ * ‖(Qan t: ℂ) *
        (∫ x in -R..R,Qah (I * (Qag*t*x^2: ℝ))) -
          Qah ((Qag: ℂ)/4*I)‖ :=QbY (hAb a 0 h0) (QaM _)
      _ < (C₀+1) * (ε/(2*(C₀+1))) :=by
        exact (QbY (by linarith: C₀≤ C₀+1) (QaM _)).trans_lt
          (mul_lt_mul_of_pos_left hQt (by positivity))
      _= ε/2:=by field_simp
  linarith
lemma ya {α: Type*} {F: ℝ→ α→ ℂ} {f b: α→ ℂ} {k: α→ ℝ}
    (hF: Qbz F f atTop) {κ C: ℝ} (hκ: 0 < κ) (hC: 0≤ C)
    (hk: ∀ a,κ≤ k a) (hb: ∀ a, ‖b a‖ ≤ C) :
    Qbz (fun t: ℝ=>fun a=>b a * F (t*k a) a)
      (fun a=>b a * f a) atTop:=by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have he: 0 < ε/(C+1) :=by positivity
  obtain ⟨T,hT⟩ :=eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hF (ε/(C+1)) he)
  filter_upwards [eventually_ge_atTop (max 0 (T/κ))] with t ht
  intro a
  have ht0: 0≤ t:=(QaQ _ _).trans ht
  have htk: T≤ t*k a:=by
    calc
      T= (T/κ)*κ:=by field_simp
      _≤ t*κ:=QbY ((QaZ _ _).trans ht) hκ.le
      _≤ t*k a:=Qaw (hk a) ht0
  have h:=hT (t*k a) htk a
  rw [Qcb, ← QbJ,Qay]
  rw [Qcb] at h
  calc
    _≤ (C+1) * ‖f a - F (t*k a) a‖ :=
      QbY ((hb a).trans (by linarith)) (QaM _)
    _ < (C+1) * (ε/(C+1)) :=mul_lt_mul_of_pos_left h (by positivity)
    _= ε:=by field_simp
lemma aS {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    {k: α→ ℝ} (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {R c κ C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hκ: 0 < κ) (hk: ∀ a,κ≤ k a)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hzero: ∀ a,φ a 0= 0) (hcrit: ∀ a,Qad (φ a) 0= 0)
    (hsecond0: ∀ a,Qal 2 (φ a) 0= 2 * Qag * k a)
    (hsecond: ∀ a x,x ∈ Icc (-R) R→ c*k a≤ Qal 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc (-R) R→ |Qal 3 (φ a) x| ≤ M*k a)
    (hAb: ∀ a x,x ∈ Icc (-R) R→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (-R) R→ ‖Qad (A a) x‖ ≤ C₁) :
    Qbz (fun t: ℝ=>fun a=>(Qan t: ℂ) *
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))))
      (fun a=>(Qan (k a) : ℂ)⁻¹ * (A a 0 * Qah ((Qag: ℂ) / 4 * I))) atTop:=by
  have hkpos (a: α) : 0 < k a:=hκ.trans_le (hk a)
  let ψ: α→ ℝ→ ℝ:=fun a x=>(k a)⁻¹ * φ a x
  have hψ (a: α) : Qab ℝ 3 (ψ a) :=contDiff_const.mul (hφ a)
  have hψ0 (a: α) : ψ a 0= 0:=by simp [ψ,hzero]
  have hψcrit (a: α) : Qad (ψ a) 0= 0:=by
    simp only [ψ,deriv_const_mul_field,hcrit,mul_zero]
  have hψsecond0 (a: α) : Qal 2 (ψ a) 0= 2 * Qag:=by
    simp only [ψ,QdR,hsecond0]
    field_simp [(hkpos a).ne']
  have hψsecond (a: α) (x: ℝ) (hx: x ∈ Icc (-R) R) : c≤ Qal 2 (ψ a) x:=by
    dsimp only [ψ]
    rw [QdR,inv_mul_eq_div]
    exact (le_div_iff₀ (hkpos a)).mpr (hsecond a x hx)
  have hψM (a: α) (x: ℝ) (hx: x ∈ Icc (-R) R) : |Qal 3 (ψ a) x| ≤ M:=by
    dsimp only [ψ]
    rw [QdR,inv_mul_eq_div,Qbm,QaB (hkpos a)]
    exact (QbX (hkpos a)).mpr (hM a x hx)
  have hu:=dQ hψ hA hR hc hπ hC₀ hC₁ hM₀
    hψ0 hψcrit hψsecond0 hψsecond hψM hAb hA'b
  have hb (a: α) : ‖(Qan (k a) : ℂ)⁻¹‖ ≤ (Qan κ)⁻¹:=by
    rw [norm_inv,norm_real,Qar,QaA (QcR _)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hκ) (Real.sqrt_le_sqrt (hk a))
  have hv:=ya hu hκ (by positivity: 0≤ (Qan κ)⁻¹) hk hb
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hv ε hε,eventually_ge_atTop (0: ℝ)] with t ht ht0
  intro a
  have he (x: ℝ) : (t*k a) * ψ a x= t * φ a x:=by
    dsimp [ψ]
    field_simp [(hkpos a).ne']
  have hs: (Qan (k a) : ℂ)⁻¹ * (Qan (t*k a) : ℂ) = (Qan t: ℂ) :=by
    rw [Real.sqrt_mul ht0,ofReal_mul]
    field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hkpos a)).ne']
  have hh:=ht a
  simp_rw [he] at hh
  simpa only [← mul_assoc,hs] using hh
lemma cN {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    {k: α→ ℝ} (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {R c κ C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hκ: 0 < κ) (hk: ∀ a,κ≤ k a)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hcrit: ∀ a,Qad (φ a) 0= 0)
    (hsecond0: ∀ a,Qal 2 (φ a) 0= 2 * Qag * k a)
    (hsecond: ∀ a x,x ∈ Icc (-R) R→ c*k a≤ Qal 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc (-R) R→ |Qal 3 (φ a) x| ≤ M*k a)
    (hAb: ∀ a x,x ∈ Icc (-R) R→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (-R) R→ ‖Qad (A a) x‖ ≤ C₁) :
    Qbz (fun t: ℝ=>fun a=>(Qan t: ℂ) *
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))) -
      Qah (I * (t * φ a 0: ℝ)) * ((Qan (k a) : ℂ)⁻¹ *
        (A a 0 * Qah ((Qag: ℂ) / 4 * I))))
      (fun _=>0) atTop:=by
  let ψ: α→ ℝ→ ℝ:=fun a x=>φ a x - φ a 0
  have hψ (a: α) : Qab ℝ 3 (ψ a) :=(hφ a).sub QaW
  have hψD (a: α) : Qad (ψ a) 0= 0:=by
    dsimp only [ψ]; rw [deriv_sub_const,hcrit]
  have hψDD (a: α) (n: ℕ) (hn: 0 < n) (x: ℝ) :
      Qal n (ψ a) x= Qal n (φ a) x:=by
    simpa only [ψ,QbM,QbU] using
      (iteratedDeriv_const_add (f:=φ a) (x:=x) hn (-φ a 0))
  have hu:=aS hψ hA hR hc hπ hκ hk hC₀ hC₁ hM₀
    (fun a=>Qcu _) hψD (by simpa only [hψDD _ 2 (by norm_num)] using hsecond0)
    (by simpa only [hψDD _ 2 (by norm_num)] using hsecond)
    (by simpa only [hψDD _ 3 (by norm_num)] using hM) hAb hA'b
  have hi (a: α) (t: ℝ) :
      (∫ x in -R..R,A a x * Qah (I * (t * φ a x: ℝ))) =
      Qah (I * (t * φ a 0: ℝ)) *
        (∫ x in -R..R,A a x * Qah (I * (t * ψ a x: ℝ))) :=by
    rw [← Qcg]
    apply QdQ
    intro x _
    dsimp only
    rw [show Qah (I * (t * φ a 0: ℝ)) *
      (A a x * Qah (I * (t * ψ a x: ℝ))) = A a x *
        (Qah (I * (t * φ a 0: ℝ)) * Qah (I * (t * ψ a x: ℝ))) by ring,
      ← QdO]
    congr 2
    dsimp [ψ]
    push_cast
    ring
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with t ht
  intro a
  rw [dist_comm,Qca,hi]
  have he: (Qan t: ℂ) * (Qah (I * (t * φ a 0: ℝ)) *
        (∫ x in -R..R,A a x * Qah (I * (t * ψ a x: ℝ)))) -
      Qah (I * (t * φ a 0: ℝ)) * ((Qan (k a) : ℂ)⁻¹ *
        (A a 0 * Qah ((Qag: ℂ)/4*I))) =
      Qah (I * (t * φ a 0: ℝ)) * ((Qan t: ℂ) *
        (∫ x in -R..R,A a x * Qah (I * (t * ψ a x: ℝ))) -
        (Qan (k a) : ℂ)⁻¹ * (A a 0 * Qah ((Qag: ℂ)/4*I))) :=by ring
  rw [he,Qay,QaT I,QdA,QaX]
  simpa only [Qcb,norm_sub_rev] using ht a
lemma bG {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {l u: α→ ℝ} {r C₀ C₁ D: ℝ} (hr: 0 < r) (hC₀: 0≤ C₀) (hC₁: 0≤ C₁)
    (hlu: ∀ a,l a≤ u a) (hD: ∀ a,u a - l a≤ D)
    (hsecond: ∀ a x,x ∈ Icc (l a) (u a) → 0≤ Qal 2 (φ a) x)
    (hsep: ∀ a x,x ∈ Icc (l a) (u a) → r≤ |Qad (φ a) x|)
    (hAb: ∀ a x,x ∈ Icc (l a) (u a) → ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc (l a) (u a) → ‖Qad (A a) x‖ ≤ C₁) :
    Qbz (fun t: ℝ=>fun a=>(Qan t: ℂ) *
      (∫ x in l a..u a,A a x * Qah (I * (t * φ a x: ℝ))))
      (fun _=>0) atTop:=by
  have hbound (a: α) {t: ℝ} (ht: 0 < t) :
      ‖(Qan t: ℂ) * (∫ x in l a..u a,A a x * Qah (I * (t * φ a x: ℝ)))‖ ≤
        ((4*C₀+D*C₁)/r) / Qan t:=by
    have hq: Qab ℝ 2 (Qad (φ a)) :=by
      simpa using ((hφ a).of_le (by norm_num: (2: Qae ℕ∞)+1≤ 3)).deriv'
    have hh:=zI (hlu a) ht.ne' hr hC₀ hC₁
      (φ:=φ a) (q:=Qad (φ a)) (q' :=Qad (Qad (φ a))) (A:=A a) (A' :=Qad (A a))
      (fun x _=>((hφ a).differentiable (by norm_num) x).hasDerivAt)
      (fun x _=>(hq.differentiable (by norm_num) x).hasDerivAt)
      (fun x _=>((hA a).differentiable (by norm_num) x).hasDerivAt)
      (hq.continuous_deriv (by norm_num)).continuousOn
      ((hA a).continuous_deriv (by norm_num)).continuousOn
      (by simpa only [QcQ,Qdg,QdS] using hsecond a)
      (hsep a) (hAb a) (hA'b a)
    rw [Qay,norm_real,Qar,QaA (QcR t)]
    calc
      _≤ Qan t * ((4*C₀+(u a-l a)*C₁)/(|t| * r)) :=
        Qaw hh (QcR t)
      _≤ Qan t * ((4*C₀+D*C₁)/(t*r)) :=by
        rw [QaB ht]
        gcongr
        exact hD a
      _= _:=by
        have hs:=Qdi ht.le
        have hs0:=(Real.sqrt_pos.mpr ht).ne'
        field_simp
        rw [hs]
        ring
  have hlim:=Real.tendsto_sqrt_atTop.const_div_atTop ((4*C₀+D*C₁)/r)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (Qdh hε),eventually_gt_atTop (0: ℝ)] with t ht ht0
  intro a
  rw [dist_zero_left]
  exact (hbound a ht0).trans_lt ht
lemma bT {q: ℝ→ ℝ} {l u v c: ℝ}
    (hq: QcP ℝ q) (hv: v ∈ Icc l u) (hqv: q v= 0)
    (hc: ∀ x ∈ Icc l u,c≤ Qad q x) :
    ∀ x ∈ Icc l u,c * |x-v| ≤ |q x| :=by
  intro x hx
  have h:=(Qcl l u).mul_sub_le_image_sub_of_le_deriv
    hq.continuous.continuousOn hq.differentiableOn
    (fun x hx=>hc x (QbZ hx))
  rcases le_total v x with hp | hn
  · have hh:=h v hv x hx hp
    rw [hqv,QaL] at hh
    rw [QaA (sub_nonneg.mpr hp)]
    exact hh.trans (Qbx _)
  · have hh:=h x hx v hv hn
    rw [hqv,Qcz, ← neg_sub x v,mul_neg] at hh
    rw [QcI (sub_nonpos.mpr hn)]
    simpa only [mul_neg] using hh.trans (neg_le_abs _)
lemma vM {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    {k v: α→ ℝ} (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {l u R c κ C₀ C₁ M: ℝ} (hR: 0 < R) (hc: 0 < c) (hπ: c≤ 2 * Qag)
    (hκ: 0 < κ) (hk: ∀ a,κ≤ k a)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hv: ∀ a,l+R≤ v a∧ v a≤ u-R)
    (hcrit: ∀ a,Qad (φ a) (v a) = 0)
    (hsecond0: ∀ a,Qal 2 (φ a) (v a) = 2 * Qag * k a)
    (hsecond: ∀ a x,x ∈ Icc l u→ c*k a≤ Qal 2 (φ a) x)
    (hM: ∀ a x,x ∈ Icc l u→ |Qal 3 (φ a) x| ≤ M*k a)
    (hAb: ∀ a x,x ∈ Icc l u→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc l u→ ‖Qad (A a) x‖ ≤ C₁) :
    Qbz (fun t: ℝ=>fun a=>(Qan t: ℂ) *
      (∫ x in l..u,A a x * Qah (I * (t * φ a x: ℝ))) -
      Qah (I * (t * φ a (v a) : ℝ)) * ((Qan (k a) : ℂ)⁻¹ *
        (A a (v a) * Qah ((Qag: ℂ) / 4 * I))))
      (fun _=>0) atTop:=by
  let ψ: α→ ℝ→ ℝ:=fun a x=>φ a (x+v a)
  let B: α→ ℝ→ ℂ:=fun a x=>A a (x+v a)
  have hψ (a: α) : Qab ℝ 3 (ψ a) :=(hφ a).comp (contDiff_id.add QaW)
  have hB (a: α) : Qab ℝ 2 (B a) :=(hA a).comp (contDiff_id.add QaW)
  have hi (a: α) (x: ℝ) (hx: x ∈ Icc (-R) R) : x+v a ∈ Icc l u:=by
    constructor <;> have:=hv a <;> rcases hx with ⟨hx₁,hx₂⟩ <;> linarith
  have hcenter:=cN hψ hB hR hc hπ hκ hk hC₀ hC₁ hM₀
    (by intro a; simpa only [ψ,deriv_comp_add_const,QaY] using hcrit a)
    (by intro a; simpa only [ψ,Qev,QaY] using hsecond0 a)
    (by intro a x hx; simpa only [ψ,Qev] using hsecond a (x+v a) (hi a x hx))
    (by intro a x hx; simpa only [ψ,Qev] using hM a (x+v a) (hi a x hx))
    (by intro a x hx; exact hAb a (x+v a) (hi a x hx))
    (by intro a x hx; simpa only [B,deriv_comp_add_const] using hA'b a (x+v a) (hi a x hx))
  have htt (a: α) (t: ℝ) : (∫ x in -R..R,B a x * Qah (I * (t * ψ a x: ℝ))) =
      ∫ x in v a-R..v a+R,A a x * Qah (I * (t * φ a x: ℝ)) :=by
    simpa only [B,ψ,neg_add_eq_sub,QbU R (v a)] using
      intervalIntegral.integral_comp_add_right (a:= -R) (b:=R)
        (fun x=>A a x * Qah (I * (t * φ a x: ℝ))) (v a)
  simp_rw [htt] at hcenter
  have hpos (a: α) (x: ℝ) (hx: x ∈ Icc l u) : 0≤ Qal 2 (φ a) x:=
    (Qbo hc (hκ.trans_le (hk a))).le.trans (hsecond a x hx)
  have hco (a: α) (x: ℝ) (hx: x ∈ Icc l u) : c*κ*|x-v a| ≤ |Qad (φ a) x| :=by
    apply bT
      (((hφ a).deriv' : Qab ℝ 2 (Qad (φ a))).differentiable (by norm_num))
      (c:=c*κ) (v:=v a) (by constructor <;> have:=hv a <;> linarith) (hcrit a) _ x hx
    intro y hy
    have:=(Qaw (hk a) hc.le).trans (hsecond a y hy)
    simpa only [QcQ,Qdg,QdS] using this
  have hleftsub (a: α) : Icc l (v a-R) ⊆ Icc l u:=
    Icc_subset_Icc Qbf (by have:=hv a; linarith)
  have hrightsub (a: α) : Icc (v a+R) u ⊆ Icc l u:=
    Icc_subset_Icc (by have:=hv a; linarith) Qbf
  have hleft:=bG hφ hA (Qbo (Qbo hc hκ) hR) hC₀ hC₁
    (l:=fun _=>l) (u:=fun a=>v a-R) (D:=u-l)
    (by intro a; have:=hv a; linarith) (by intro a; have:=hv a; linarith)
    (fun a x hx=>hpos a x (hleftsub a hx))
    (by intro a x hx
        apply le_trans _ (hco a x (hleftsub a hx))
        apply Qaw _ (Qbo hc hκ).le
        rw [QcI (by rcases hx with ⟨h₁,h₂⟩; linarith)]
        rcases hx with ⟨h₁,h₂⟩; linarith)
    (fun a x hx=>hAb a x (hleftsub a hx)) (fun a x hx=>hA'b a x (hleftsub a hx))
  have hright:=bG hφ hA (Qbo (Qbo hc hκ) hR) hC₀ hC₁
    (l:=fun a=>v a+R) (u:=fun _=>u) (D:=u-l)
    (by intro a; have:=hv a; linarith) (by intro a; have:=hv a; linarith)
    (fun a x hx=>hpos a x (hrightsub a hx))
    (by intro a x hx
        apply le_trans _ (hco a x (hrightsub a hx))
        apply Qaw _ (Qbo hc hκ).le
        rw [QaA (by rcases hx with ⟨h₁,h₂⟩; linarith)]
        rcases hx with ⟨h₁,h₂⟩; linarith)
    (fun a x hx=>hAb a x (hrightsub a hx)) (fun a x hx=>hA'b a x (hrightsub a hx))
  convert (hleft.add hcenter).add hright using 1
  · ext t a
    dsimp only [Pi.add_apply,B,ψ,QaY]
    have hF: Qac (fun x=>A a x * Qah (I * (t * φ a x: ℝ))) :=by fun_prop
    have hs:=Qdx
      (hF.intervalIntegrable (μ:=volume) (a:=l) (b:=v a-R))
      (hF.intervalIntegrable (μ:=volume) (a:=v a-R) (b:=v a+R))
    have hs' :=Qdx
      (hF.intervalIntegrable (μ:=volume) (a:=l) (b:=v a+R))
      (hF.intervalIntegrable (μ:=volume) (a:=v a+R) (b:=u))
    rw [← hs', ← hs]
    ring_nf
  · ext a; simp
lemma mL {α: Type*} {φ: α→ ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    {v: α→ ℝ} (hφ: ∀ a,Qab ℝ 3 (φ a)) (hA: ∀ a,Qab ℝ 2 (A a))
    {l u R d D C₀ C₁ M: ℝ} (hR: 0 < R) (hd: 0 < d) (hdD: d≤ D)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hv: ∀ a,l+R≤ v a∧ v a≤ u-R)
    (hcrit: ∀ a,Qad (φ a) (v a) = 0)
    (hsecond: ∀ a x,x ∈ Icc l u→ d≤ Qal 2 (φ a) x)
    (hupper: ∀ a x,x ∈ Icc l u→ Qal 2 (φ a) x≤ D)
    (hM: ∀ a x,x ∈ Icc l u→ |Qal 3 (φ a) x| ≤ M)
    (hAb: ∀ a x,x ∈ Icc l u→ ‖A a x‖ ≤ C₀)
    (hA'b: ∀ a x,x ∈ Icc l u→ ‖Qad (A a) x‖ ≤ C₁) :
    Qbz (fun t: ℝ=>fun a=>(Qan t: ℂ) *
      (∫ x in l..u,A a x * Qah (I * (t * φ a x: ℝ))) -
      Qah (I * (t * φ a (v a) : ℝ)) *
        ((Qan (Qal 2 (φ a) (v a) / (2*Qag)) : ℂ)⁻¹ *
          (A a (v a) * Qah ((Qag: ℂ) / 4 * I))))
      (fun _=>0) atTop:=by
  have hπ: 0 < 2*Qag:=by positivity
  have hD: 0 < D:=hd.trans_le hdD
  have hv' (a: α) : v a ∈ Icc l u:=by
    constructor <;> have:=hv a <;> linarith
  let k: α→ ℝ:=fun a=>Qal 2 (φ a) (v a)/(2*Qag)
  have hk (a: α) : d/(2*Qag) ≤ k a:=
    Qdc (hsecond a (v a) (hv' a)) hπ.le
  have hk' (a: α) : k a≤ D/(2*Qag) :=
    Qdc (hupper a (v a) (hv' a)) hπ.le
  refine vM hφ hA hR (c:=d*(2*Qag)/D)
    (QbA (Qbo hd hπ) hD) ?_ (QbA hd hπ) hk hC₀ hC₁
    (M:=M/(d/(2*Qag))) (Qdf hM₀ (QbA hd hπ).le) hv hcrit ?_ ?_ ?_ hAb hA'b
  · exact (QbX hD).mpr (by nlinarith)
  · intro a
    field_simp
  · intro a x hx
    calc
      d*(2*Qag)/D*k a≤ d*(2*Qag)/D*(D/(2*Qag)) :=
        Qaw (hk' a) (by positivity)
      _= d:=by field_simp
      _≤ _:=hsecond a x hx
  · intro a x hx
    apply (hM a x hx).trans
    calc
      M= (M/(d/(2*Qag)))*(d/(2*Qag)) :=by field_simp
      _≤ _:=Qaw (hk a) (by positivity)
lemma dN {Φ: ℝ→ ℝ} (hΦ: QcP ℝ Φ) (s x: ℝ) :
    Qad (fun x=> Φ x-s*x) x= Qad Φ x-s:=by
  rw [deriv_fun_sub (f:= Φ) (g:=fun x=>s*x) (hΦ x) (by fun_prop)]
  simp
lemma pF {Φ: ℝ→ ℝ} {n: ℕ}
    (hΦ: Qab ℝ n Φ) (hn: 2≤ n) (s x: ℝ) :
    Qal n (fun x=> Φ x-s*x) x= Qal n Φ x:=by
  rw [iteratedDeriv_fun_sub (f:= Φ) (g:=fun x=>s*x) hΦ.contDiffAt (by fun_prop)]
  have hl: Qal n (fun x: ℝ=>s*x) x= 0:=by
    calc
      _= s * Qal n (id: ℝ→ ℝ) x:=QdR s id
      _= 0:=by simp [iteratedDeriv_id,show n ≠ 0 by omega,show n ≠ 1 by omega]
  rw [hl,QaL]
def jD (Φ: ℝ→ ℝ) (A: ℝ→ ℂ) (l u s t: ℝ) : ℂ:=
  if s ∈ Icc (Qad Φ l) (Qad Φ u) then
    let v:=Qdj (Qad Φ) (Icc l u) s
    Qah (I * (t*(Φ v-s*v) : ℝ)) *
      ((Qan (Qal 2 Φ v/(2*Qag)) : ℂ)⁻¹ *
        (A v * Qah ((Qag: ℂ)/4*I)))
  else 0
lemma nL {Φ: ℝ→ ℝ} (hΦ: Qab ℝ 2 Φ)
    {a b: ℝ} (hab: a≤ b) {s: ℝ} (hs: s ∈ Icc (Qad Φ a) (Qad Φ b)) :
    Qdj (Qad Φ) (Icc a b) s ∈ Icc a b∧
      Qad Φ (Qdj (Qad Φ) (Icc a b) s) = s:=by
  have hh:=intermediate_value_Icc hab (hΦ.continuous_deriv (by norm_num)).continuousOn hs
  exact Function.invFunOn_pos hh
lemma lH {A: ℝ→ ℂ} {a b: ℝ}
    (hA: QaO A ⊆ Ioc a b) (Φ: ℝ→ ℝ) (t: ℝ) :
    (∫ x in a..b,A x * Qah (I * (t*Φ x: ℝ))) =
      ∫ x,A x * Qah (I * (t*Φ x: ℝ)) :=by
  apply Qeu
  intro x hx
  apply hA
  exact (mul_ne_zero_iff.mp hx).1
lemma eP {α: Type*} {Φ: ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hΦ: Qab ℝ 3 Φ) (hA: ∀ a,Qab ℝ 2 (A a))
    {a b R d C₀ C₁: ℝ} (hab: a≤ b) (hR: 0 < R) (hd: 0 < d)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁)
    (hsecond: ∀ x ∈ Icc (a-2*R) (b+2*R),d≤ Qal 2 Φ x)
    (hAb: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖Qad (A z) x‖ ≤ C₁)
    (hsupp: ∀ z,QaO (A z) ⊆ Ioc a b) :
    Qbz (fun t: ℝ=>fun p: α ×
      {s: ℝ // s ∉ Icc (Qad Φ (a-R)) (Qad Φ (b+R))} =>
      (Qan t: ℂ) * (∫ x,A p.1 x * Qah (I * (t*(Φ x-p.2.val*x) : ℝ))))
        (fun _=>0) atTop:=by
  let β:=α × {s: ℝ // s ∉ Icc (Qad Φ (a-R)) (Qad Φ (b+R))}
  let φ: β→ ℝ→ ℝ:=fun p x=> Φ x-p.2.val*x
  let B: β→ ℝ→ ℂ:=fun p=>A p.1
  have hφ (p: β) : Qab ℝ 3 (φ p) :=hΦ.sub (contDiff_const.mul Qbn)
  have hB (p: β) : Qab ℝ 2 (B p) :=hA p.1
  have hi: Icc a b ⊆ Icc (a-2*R) (b+2*R) :=by
    apply Icc_subset_Icc <;> linarith
  have hq: QcP ℝ (Qad Φ) :=
    (hΦ.deriv' : Qab ℝ 2 (Qad Φ)).differentiable (by norm_num)
  have hmv:=(Qcl (a-2*R) (b+2*R)).mul_sub_le_image_sub_of_le_deriv
    hq.continuous.continuousOn hq.differentiableOn
    (fun x hx=>show d≤ Qad (Qad Φ) x from by
      simpa only [QcQ,Qdg,QdS] using
        hsecond x (QbZ hx))
  have hlo: a-R ∈ Icc (a-2*R) (b+2*R) :=by constructor <;> linarith
  have hhi: b+R ∈ Icc (a-2*R) (b+2*R) :=by constructor <;> linarith
  have hsep (p: β) (x: ℝ) (hx: x ∈ Icc a b) : d*R≤ |Qad (φ p) x| :=by
    rw [dN (hΦ.differentiable (by norm_num))]
    have hp:=p.2.property
    simp only [mem_Icc,not_and_or,not_le] at hp
    rcases hp with hp | hp
    · have hm:=hmv (a-R) hlo x (hi hx) (by rcases hx with ⟨h₁,h₂⟩; linarith)
      have hd' : d*R≤ Qad Φ x-p.2.val:=by
        have hxx: R≤ x-(a-R) :=by rcases hx with ⟨h₁,h₂⟩; linarith
        have:=Qaw hxx hd.le
        linarith
      exact hd'.trans (Qbx _)
    · have hm:=hmv x (hi hx) (b+R) hhi (by rcases hx with ⟨h₁,h₂⟩; linarith)
      have hd' : d*R≤ -(Qad Φ x-p.2.val) :=by
        have hxx: R≤ b+R-x:=by rcases hx with ⟨h₁,h₂⟩; linarith
        have:=Qaw hxx hd.le
        linarith
      exact hd'.trans (neg_le_abs _)
  have hu:=bG hφ hB (Qbo hd hR) hC₀ hC₁
    (l:=fun _=>a) (u:=fun _=>b) (D:=b-a)
    (fun _=>hab) (fun _=>Qbf)
    (by intro p x hx
        rw [pF (hΦ.of_le (by norm_num)) (by norm_num)]
        exact hd.le.trans (hsecond x (hi hx))) hsep
    (fun p x hx=>hAb p.1 x (hi hx)) (fun p x hx=>hA'b p.1 x (hi hx))
  convert hu using 1
  ext t p
  rw [lH (hsupp p.1)]
lemma cT {α: Type*} {Φ: ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hΦ: Qab ℝ 3 Φ) (hA: ∀ a,Qab ℝ 2 (A a))
    {a b R d D C₀ C₁ M: ℝ} (hab: a≤ b) (hR: 0 < R) (hd: 0 < d) (hdD: d≤ D)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hsecond: ∀ x ∈ Icc (a-2*R) (b+2*R),d≤ Qal 2 Φ x)
    (hupper: ∀ x ∈ Icc (a-2*R) (b+2*R),Qal 2 Φ x≤ D)
    (hM: ∀ x ∈ Icc (a-2*R) (b+2*R), |Qal 3 Φ x| ≤ M)
    (hAb: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖Qad (A z) x‖ ≤ C₁)
    (hsupp: ∀ z,QaO (A z) ⊆ Ioc a b) :
    Qbz (fun t: ℝ=>fun p: α ×
      {s: ℝ // s ∈ Icc (Qad Φ (a-R)) (Qad Φ (b+R))} =>
      (Qan t: ℂ) * (∫ x,A p.1 x * Qah (I * (t*(Φ x-p.2.val*x) : ℝ))) -
        jD Φ (A p.1) (a-R) (b+R) p.2.val t)
        (fun _=>0) atTop:=by
  let β:=α × {s: ℝ // s ∈ Icc (Qad Φ (a-R)) (Qad Φ (b+R))}
  let φ: β→ ℝ→ ℝ:=fun p x=> Φ x-p.2.val*x
  let B: β→ ℝ→ ℂ:=fun p=>A p.1
  let v: β→ ℝ:=fun p=>Qdj (Qad Φ) (Icc (a-R) (b+R)) p.2.val
  have hv (p: β) : v p ∈ Icc (a-R) (b+R) ∧ Qad Φ (v p) = p.2.val:=
    nL (hΦ.of_le (by norm_num)) (by linarith) p.2.property
  have hφ (p: β) : Qab ℝ 3 (φ p) :=hΦ.sub (contDiff_const.mul Qbn)
  have hB (p: β) : Qab ℝ 2 (B p) :=hA p.1
  have h2 (p: β) (x: ℝ) : Qal 2 (φ p) x= Qal 2 Φ x:=
    pF (hΦ.of_le (by norm_num)) (by norm_num) p.2.val x
  have h3 (p: β) (x: ℝ) : Qal 3 (φ p) x= Qal 3 Φ x:=
    pF hΦ (by norm_num) p.2.val x
  have hu:=mL hφ hB hR hd hdD hC₀ hC₁ hM₀
    (l:=a-2*R) (u:=b+2*R) (v:=v)
    (by intro p; constructor <;> have:=(hv p).1 <;> rcases this with ⟨h₁,h₂⟩ <;> linarith)
    (by intro p; rw [dN (hΦ.differentiable (by norm_num)), (hv p).2,Qcu])
    (by intro p x hx; rw [h2]; exact hsecond x hx)
    (by intro p x hx; rw [h2]; exact hupper x hx)
    (by intro p x hx; rw [h3]; exact hM x hx)
    (fun p x hx=>hAb p.1 x hx) (fun p x hx=>hA'b p.1 x hx)
  have hs (p: β) : QaO (B p) ⊆ Ioc (a-2*R) (b+2*R) :=by
    intro x hx
    have hh:=hsupp p.1 hx
    constructor <;> rcases hh with ⟨h₁,h₂⟩ <;> linarith
  simp_rw [lH (hs _),h2] at hu
  convert hu using 1
  ext t p
  simp only [jD,if_pos p.2.property]
  rfl
lemma wM {α: Type*} {Φ: ℝ→ ℝ} {A: α→ ℝ→ ℂ}
    (hΦ: Qab ℝ 3 Φ) (hA: ∀ a,Qab ℝ 2 (A a))
    {a b R d D C₀ C₁ M: ℝ} (hab: a≤ b) (hR: 0 < R) (hd: 0 < d) (hdD: d≤ D)
    (hC₀: 0≤ C₀) (hC₁: 0≤ C₁) (hM₀: 0≤ M)
    (hsecond: ∀ x ∈ Icc (a-2*R) (b+2*R),d≤ Qal 2 Φ x)
    (hupper: ∀ x ∈ Icc (a-2*R) (b+2*R),Qal 2 Φ x≤ D)
    (hM: ∀ x ∈ Icc (a-2*R) (b+2*R), |Qal 3 Φ x| ≤ M)
    (hAb: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b: ∀ z x,x ∈ Icc (a-2*R) (b+2*R) → ‖Qad (A z) x‖ ≤ C₁)
    (hsupp: ∀ z,QaO (A z) ⊆ Ioc a b) :
    Qbz (fun t: ℝ=>fun p: α × ℝ=>
      (Qan t: ℂ) * (∫ x,A p.1 x * Qah (I * (t*(Φ x-p.2*x) : ℝ))) -
        jD Φ (A p.1) (a-R) (b+R) p.2 t)
        (fun _=>0) atTop:=by
  have hin:=cT hΦ hA hab hR hd hdD hC₀ hC₁ hM₀
    hsecond hupper hM hAb hA'b hsupp
  have hout:=eP hΦ hA hab hR hd hC₀ hC₁ hsecond hAb hA'b hsupp
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hin ε hε,
    Metric.tendstoUniformly_iff.mp hout ε hε] with t ht₁ ht₂
  intro p
  by_cases hp: p.2 ∈ Icc (Qad Φ (a-R)) (Qad Φ (b+R))
  · exact ht₁ (p.1, ⟨p.2,hp⟩)
  · simpa only [jD,if_neg hp,QaL] using ht₂ (p.1, ⟨p.2,hp⟩)
lemma wW {Φ: ℝ→ ℝ} {A: ℝ→ ℂ} {l u s t: ℝ}
    (hs: s ∈ Icc (Qad Φ l) (Qad Φ u)) :
    ‖jD Φ A l u s t‖ =
      (Qan (Qal 2 Φ (Qdj (Qad Φ) (Icc l u) s) /
        (2*Qag)))⁻¹ * ‖A (Qdj (Qad Φ) (Icc l u) s)‖ :=by
  simp only [jD,if_pos hs,Qay,norm_inv]
  simp [Complex.norm_exp,mul_re,Qar,QaA (QcR _)]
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
lemma uI {Ω: Type*} [Qcv Ω]
    [FirstCountableTopology Ω] [LocallyCompactSpace Ω]
    {f: Ω→ Qaa→ ℂ} (hf: Qac f.uncurry) (j: ℤ) :
    Qac (fun a=>Qax (f a) j) :=by
  have hh: Qac (fun p: Ω × Qaa=>Qaj (-j) p.2*f p.1 p.2) :=
    ((Qaj (-j)).continuous.comp QaU).mul hf
  simpa only [Qax,QaC,setIntegral_univ] using
    (QcS (μ:=Qaf)
      (f:=fun a θ=>Qaj (-j) θ*f a θ) hh QbP)
def wB (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (a θ: Qaa) : ℂ:=
  A (θ,a)*Qaj m (H θ)
def iA (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (j: ℤ) (a: Qaa) : ℂ:=
  Qax (wB m H A a) j
def tB (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ)
    (χ: ℤ→ Qaa→ ℝ) (ψ: Qaa→ ℝ) (x: aA) : ℂ:=
  ∑ j ∈ S, (ψ x.2.1:ℂ)*(χ j x.2.1:ℂ)*iA m H A j x.2.1*
    Qaj m x.2.2*Qaj j x.1
lemma nC {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A) :
    Qac (wB m H A).uncurry:=by
  exact (hA.comp Qcm).mul ((Qaj m).continuous.comp (hH.comp QaU))
lemma iB {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A) (j: ℤ) :
    Qac (iA m H A j) :=
  uI (nC hH hA) j
lemma vV (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (x: aA) :
    oA m A ((rA H).symm x) =
      wB m H A x.2.1 x.1*Qaj m x.2.2:=by
  change A (x.1,x.2.1)*Qaj m (x.2.2-(-H x.1)) =
    (A (x.1,x.2.1)*Qaj m (H x.1))*Qaj m x.2.2
  simp only [sub_neg_eq_add,QcF,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  ring
lemma dT (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ)
    (χ: ℤ→ Qaa→ ℝ) (ψ: Qaa→ ℝ) (x: aA) :
    ‖(ψ x.2.1:ℂ)*oA m A ((rA H).symm x)-
      tB m H A S χ ψ x‖^2=
    ψ x.2.1^2*‖wB m H A x.2.1 x.1-
      ∑ j ∈ S, (χ j x.2.1:ℂ)*iA m H A j x.2.1*Qaj j x.1‖^2:=by
  rw [vV]
  have he: (ψ x.2.1:ℂ)*
      (wB m H A x.2.1 x.1*Qaj m x.2.2)-
      tB m H A S χ ψ x=
      (ψ x.2.1:ℂ)*Qaj m x.2.2*(wB m H A x.2.1 x.1-
        ∑ j ∈ S, (χ j x.2.1:ℂ)*iA m H A j x.2.1*Qaj j x.1) :=by
    unfold tB
    rw [QbJ,Qdt]
    congr 1
    · ring
    · apply Qbt rfl
      intro j _; ring
  rw [he,Qay,Qay,show ‖Qaj m x.2.2‖ = 1 from QbB _,QaE,
    QbL,QbK,Qar,sq_abs]
lemma sN {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A)
    (S: Finset ℤ) (χ: ℤ→ Qaa→ ℝ) (hχ: ∀ j,Qac (χ j))
    (ψ: Qaa→ ℝ) (hψ: Qac ψ) :
    (∫ x: aA,
      ‖(ψ x.2.1:ℂ)*oA m A ((rA H).symm x)-
        tB m H A S χ ψ x‖^2 ∂bA) =
    ∫ a: Qaa,ψ a^2*(∫ θ: Qaa,
      ‖wB m H A a θ-
        ∑ j ∈ S, (χ j a:ℂ)*iA m H A j a*Qaj j θ‖^2
          ∂Qaf) ∂Qaf:=by
  let E: Qaa→ Qaa→ ℝ:=fun a θ=>ψ a^2*
    ‖wB m H A a θ-
      ∑ j ∈ S, (χ j a:ℂ)*iA m H A j a*Qaj j θ‖^2
  have hE: Qac E.uncurry:=by
    apply ((hψ.comp Qaz).pow 2).mul
    apply Continuous.pow
    apply Continuous.norm
    apply (nC hH hA).sub
    apply Qbw
    intro j _hj
    exact (((Complex.continuous_ofReal.comp (hχ j)).comp Qaz).mul
      ((iB hH hA j).comp Qaz)).mul
      ((Qaj j).continuous.comp QaU)
  simp_rw [dT]
  change (∫ x: aA,E x.2.1 x.1 ∂bA) = _
  have hit: Integrable (fun x: aA=>E x.2.1 x.1) bA:=
    (hE.comp (continuous_snd.fst.prodMk Qaz)).integrable_of_hasCompactSupport
      (Qao _)
  rw [integral_prod _ hit]
  have hinner (θ: Qaa) :
      (∫ p: Qaa × Qaa,E p.1 θ ∂nA) =
        ∫ a: Qaa,E a θ ∂Qaf:=by
    rw [integral_prod]
    · simp
    · exact (hE.comp (continuous_fst.prodMk Qbi)).integrable_of_hasCompactSupport
        (Qao _)
  simp_rw [hinner]
  rw [integral_integral_swap]
  · congr 1; funext a
    exact integral_const_mul _ _
  · exact (hE.comp Qcm).integrable_of_hasCompactSupport
      (Qao _)
end PkT
namespace PkT
lemma mO {m j: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} {a: Qaa} {o: ℝ}
    {H₀: ℝ→ ℝ} {A₀: ℝ→ ℂ}
    (hH: ∀ x: ℝ,H (x: Qaa) = (H₀ x: Qaa))
    (hA: ∀ x ∈ Ioc o (o+1),A ((x: Qaa),a) = A₀ x)
    (hAs: QaO A₀ ⊆ Ioc o (o+1)) :
    iA m H A j a=
      ∫ x: ℝ,A₀ x*Qah (QcT*((2*Qag*((m:ℝ)*H₀ x-j*x)):ℝ)) :=by
  unfold iA
  rw [fourierCoeff_eq_intervalIntegral _ _ o]
  simp only [one_div,inv_one,Qbp]
  have he (x: ℝ) (hx: x ∈ Ioc o (o+1)) :
      Qaj (-j) (x: Qaa) • wB m H A a (x: Qaa) =
        A₀ x*Qah (QcT*((2*Qag*((m:ℝ)*H₀ x-j*x)):ℝ)) :=by
    simp only [wB,hA x hx,hH x,QaC,QdT]
    simp only [QcG,div_one,Qcn]
    rw [show Qah (2*Qag*QcT*(-(j:ℂ))*(x:ℂ))*
        (A₀ x*Qah (2*Qag*QcT*(m:ℂ)*(H₀ x:ℂ))) =
        A₀ x*(Qah (2*Qag*QcT*(-(j:ℂ))*(x:ℂ))*
          Qah (2*Qag*QcT*(m:ℂ)*(H₀ x:ℂ))) by ring,
      ← QdO]
    congr 2
    push_cast
    ring
  calc
    _= ∫ x in o..o+1,A₀ x*Qah (QcT*((2*Qag*((m:ℝ)*H₀ x-j*x)):ℝ)) :=by
      rw [intervalIntegral.integral_of_le (by linarith: o≤ o+1),
        intervalIntegral.integral_of_le (by linarith: o≤ o+1)]
      exact setIntegral_congr_fun QcU he
    _= _:=Qeu (by
      intro x hx
      exact hAs (mul_ne_zero_iff.mp hx).1)
end PkT
namespace PkT
open Function
def kA (I: Set ℝ) (J g D q: ℝ→ ℝ) (y: ℝ) : ℝ:=
  (J '' I).indicator (fun y=>q (g y)/|D (g y)|) y
lemma tN {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hg: ∀ x ∈ I,g (J x) = x) {x: ℝ} (hx: x ∈ I) :
    kA I J g D q (J x) = q x/|D x| :=by
  simp only [kA,indicator_of_mem (mem_image_of_mem J hx),hg x hx]
def cA (I: Set ℝ) (J: ℝ→ ℝ) (A: ℝ→ ℂ) : ℝ→ ℝ:=
  kA I J (invFunOn J I) (Qad J) (fun u=> ‖A u‖^2)
lemma uN {Φ J: ℝ→ ℝ} {A: ℝ→ ℂ} {l u: ℝ}
    (hΦ: Qab ℝ 2 Φ) (hJ: Qac J) (hlu: l≤ u)
    (hfirst: ∀ x,Qad Φ x= 2*Qag*J x)
    (hsecond: ∀ x,Qal 2 Φ x= 2*Qag*Qad J x)
    (hpos: ∀ x ∈ Icc l u,0 < Qad J x) (s t: ℝ) :
    ‖jD Φ A l u (2*Qag*s) t‖^2= cA (Icc l u) J A s:=by
  have hk: 0 < 2*Qag:=by positivity
  have hmono: StrictMonoOn J (Icc l u) :=QdC (Qcl _ _)
    hJ.continuousOn (fun x hx=>hpos x (QbZ hx))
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
    have hw:=nL hΦ hlu hsΦ
    have hinv: invFunOn (Qad Φ) (Icc l u) (2*Qag*s) = v:=by
      apply hmono.injOn hw.1 hv
      rw [hfirst] at hw
      exact (mul_left_cancel₀ hk.ne' hw.2).trans hvJ.symm
    have hp:=hpos v hv
    have hb: Qal 2 Φ v/(2*Qag) = Qad J v:=by
      rw [hsecond]
      field_simp
    rw [wW hsΦ,hinv,hb,QbL,inv_pow,Qdi hp.le]
    simp only [cA,kA,indicator_of_mem hs,QaB hp,v]
    ring
  · have hsΦ:=mt hsiff.mp hs
    simp only [jD,if_neg hsΦ,norm_zero,zero_pow (by norm_num: 2 ≠ 0),
      cA,kA,indicator_of_notMem hs]
lemma wV {P V: ℝ→ ℝ} {m: ℝ}
    (hP: QcP ℝ P) (hV: QcP ℝ V) (hPV: Qad P= V) :
    (∀ x,Qad (fun x=>2*Qag*m*P x) x= 2*Qag*(m*V x)) ∧
    (∀ x,Qal 2 (fun x=>2*Qag*m*P x) x=
      2*Qag*Qad (fun x=>m*V x) x) :=by
  have hd: Qad (fun x=>2*Qag*m*P x) = fun x=>2*Qag*m*V x:=by
    funext x
    rw [Qdk (2*Qag*m) (hP x),hPV]
  refine ⟨fun x=>by rw [hd]; ring,?_⟩
  intro x
  simp only [QcQ,QdS,hd]
  rw [Qdk (2*Qag*m) (hV x),Qdk m (hV x)]
  ring
lemma oG {f: Qaa→ ℂ} (hf: Qac f) :
    QaH (fun j: ℤ=> ‖Qax f j‖^2) :=by
  let F: C(Qaa,ℂ) := ⟨f,hf⟩
  have hh:=(hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 Qaf ℂ F)).summable
  simpa only [fourierCoeff_toLp,F,ContinuousMap.coe_mk] using hh
lemma xM {f: Qaa→ Qaa→ ℂ}
    (hf: Qac f.uncurry) :
    QaH (fun j: ℤ=> ∫ a: Qaa, ‖Qax (f a) j‖^2
      ∂Qaf) :=by
  have hfi (a: Qaa) : Qac (f a) :=hf.comp (continuous_const.prodMk QaI)
  have hj (j: ℤ) : Integrable (fun a=> ‖Qax (f a) j‖^2) Qaf:=
    ((uI hf j).norm.pow 2).integrable_of_hasCompactSupport
      (Qao _)
  have hec: Qac (fun a: Qaa=> ∫ θ: Qaa, ‖f a θ‖^2
      ∂Qaf) :=by
    simpa only [setIntegral_univ] using
      (QcS (μ:=Qaf)
        (f:=fun a θ=> ‖f a θ‖^2) (by exact hf.norm.pow 2) QbP)
  have hei:=hec.integrable_of_hasCompactSupport (μ:=Qaf) (Qao _)
  apply summable_of_sum_le (c:= ∫ a: Qaa,
    (∫ θ: Qaa, ‖f a θ‖^2 ∂Qaf) ∂Qaf)
  · intro j
    exact integral_nonneg (fun _=>Qaq _)
  · intro S
    rw [← integral_finsetSum _ (fun j _=>hj j)]
    apply integral_mono (integrable_finsetSum S (fun j _=>hj j)) hei
    intro a
    dsimp only
    rw [← mG (hfi a)]
    exact (oG (hfi a)).sum_le_tsum S (fun _ _=>Qaq _)
lemma bK {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A) :
    QaH (fun j: ℤ=> ∫ a: Qaa, ‖iA m H A j a‖^2
      ∂Qaf) :=by
  exact xM (nC hH hA)
lemma mD {J: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hIo: Qat I) (hinj: InjOn J I) {x d: ℝ} (hx: x ∈ I)
    (hd: Qbq J d x) (hd0: d ≠ 0) :
    Qco ℝ ((⊤:ℕ∞):Qae ℕ∞) (invFunOn J I) (J x) :=by
  let e:=hJ.contDiffAt.toOpenPartialHomeomorph J (hd.hasFDerivAt_equiv hd0) (by simp)
  have he: (e: ℝ→ ℝ) = J:=rfl
  have hxs: x ∈ e.source:=hJ.contDiffAt.mem_toOpenPartialHomeomorph_source
    (hd.hasFDerivAt_equiv hd0) (by simp)
  have hyt: J x ∈ e.target:=by simpa only [he] using e.map_source hxs
  have hix: e.symm (J x) = x:=by simpa only [he] using e.left_inv hxs
  have hi: Qco ℝ ((⊤:ℕ∞):Qae ℕ∞) e.symm (J x) :=by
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
lemma nB {J: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hIo: Qat I) (hd: ∀ x ∈ I,Qad J x ≠ 0) : Qat (J '' I) :=by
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
def oC {Ω: Type*} (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × Ω→ ℝ)
    (p: ℝ × Ω) : ℝ:=by
  classical
  exact if p.1 ∈ J '' I then F (invFunOn J I p.1,p.2)/|Qad J (invFunOn J I p.1)| else 0
lemma nJ {Ω: Type*} [Qcv Ω]
    {I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × Ω→ ℝ} :
    support (oC I J F) ⊆ (fun p: ℝ × Ω=>(J p.1,p.2)) '' Qam F:=by
  rintro ⟨s,a⟩ hh
  have hs: s ∈ J '' I:=by
    by_contra hn
    exact hh (by simp [oC,hn])
  have hp:=invFunOn_pos hs
  refine ⟨(invFunOn J I s,a),Qau F ?_,?_⟩
  · intro hz
    exact hh (by simp [oC,hs,hz])
  · simp only [hp.2]
lemma fP {Ω: Type*} [Qcv Ω] [T2Space Ω]
    {I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × Ω→ ℝ}
    (hJ: Qac J) (hc: Qak F) : Qak (oC I J F) :=by
  apply QcA (hc.image (by fun_prop: Qac (fun p: ℝ × Ω=>(J p.1,p.2))))
  intro p hp
  by_contra hn
  exact hp (nJ hn)
lemma rM {Ω: Type*} [Qcv Ω] [T2Space Ω]
    {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × Ω→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qac F) (hc: Qak F) (hs: Qam F ⊆ I ×ˢ univ) :
    Qac (oC I J F) :=by
  classical
  let g:=invFunOn J I
  let M:=(fun p: ℝ × Ω=>(J p.1,p.2)) '' Qam F
  have hM: QaN M:=hc.image (by fun_prop)
  have hzero {p: ℝ × Ω} (hp: p ∉ M) : oC I J F p= 0:=
    notMem_support.mp (fun hn=>hp (nJ hn))
  have hD: Qac (Qad J) :=hJ.continuous_deriv (by simp)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp: p ∈ M
  · rcases hp with ⟨⟨x,a⟩,hx,rfl⟩
    have hxI: x ∈ I:=(hs hx).1
    have hy: J x ∈ J '' I:=mem_image_of_mem J hxI
    have hgi:=(mD hJ hIo hinj hxI
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hxI)).continuousAt
    have hge: g (J x) = x:=by
      exact hinj (invFunOn_pos hy).1 hxI (invFunOn_pos hy).2
    have hgi' : QdD (fun p: ℝ × Ω=>g p.1) (J x,a) :=
      hgi.comp_of_eq continuousAt_fst rfl
    have hin: QdD (fun p: ℝ × Ω=>(g p.1,p.2)) (J x,a) :=
      hgi'.prodMk continuousAt_snd
    have hDen: QdD (fun p: ℝ × Ω=> |Qad J (g p.1)|) (J x,a) :=
      (hD.continuousAt.comp hgi').abs
    have hquot: QdD (fun p: ℝ × Ω=>F (g p.1,p.2) / |Qad J (g p.1)|) (J x,a) :=by
      apply (hF.continuousAt.comp hin).div hDen
      simpa only [hge] using abs_ne_zero.mpr (hd x hxI)
    apply hquot.congr_of_eventuallyEq
    have hnear: ∀ᶠ p: ℝ × Ω in 𝓝 (J x,a),p.1 ∈ J '' I:=
      continuous_fst.continuousAt.eventually ((nB hJ hIo hd).mem_nhds hy)
    filter_upwards [hnear] with p hp
    simp only [oC,if_pos hp,g]
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact hzero hq
lemma vK {Ω: Type*} {C I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × Ω→ ℝ}
    (hIC: I ⊆ C) (hinj: InjOn J C) (hs: support F ⊆ I ×ˢ univ) :
    oC C J F= oC I J F:=by
  classical
  funext p
  have him: J '' I ⊆ J '' C:=image_mono hIC
  by_cases hp: p.1 ∈ J '' C
  · have hc:=invFunOn_pos hp
    by_cases hpi: p.1 ∈ J '' I
    · have hi:=invFunOn_pos hpi
      have hinv: invFunOn J C p.1= invFunOn J I p.1:=
        hinj hc.1 (hIC hi.1) (hc.2.trans hi.2.symm)
      simp [oC,hp,hpi,hinv]
    · have hz: F (invFunOn J C p.1,p.2) = 0:=by
        by_contra hn
        exact hpi ⟨_, (hs hn).1,hc.2⟩
      simp [oC,hp,hpi,hz]
  · have hpi: p.1 ∉ J '' I:=fun h=>hp (him h)
    simp [oC,hp,hpi]
lemma fT (C: Set ℝ) (J: ℝ→ ℝ)
    (A: Qaa→ ℝ→ ℂ) :
    (fun p: ℝ × Qaa=>cA C J (A p.2) p.1) =
      oC C J (fun p: ℝ × Qaa=> ‖A p.2 p.1‖^2) :=by
  classical
  funext p
  by_cases hp: p.1 ∈ J '' C <;> simp [cA,kA,oC,hp]
lemma dM {J: ℝ→ ℝ}
    {A: Qaa→ ℝ→ ℂ} {l u R: ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hA: Qac A.uncurry) (hs: ∀ a,support (A a) ⊆ Icc l u)
    (hR: 0 < R) (hd: ∀ x ∈ Icc (l-R) (u+R),0 < Qad J x) :
    Qac (fun p: ℝ × Qaa=>cA (Icc (l-R) (u+R)) J (A p.2) p.1) ∧
    Qak (fun p: ℝ × Qaa=>cA (Icc (l-R) (u+R)) J (A p.2) p.1) :=by
  let F: ℝ × Qaa→ ℝ:=fun p=> ‖A p.2 p.1‖^2
  have hF: Qac F:=(hA.comp (continuous_snd.prodMk Qaz)).norm.pow 2
  have hFs: support F ⊆ Icc l u ×ˢ (univ: Set Qaa) :=by
    intro p hp
    refine ⟨hs p.2 ?_,mem_univ _⟩
    by_contra hn
    have hz: A p.2 p.1= 0:=notMem_support.mp hn
    exact hp (by simp [F,hz])
  have hFt: Qam F ⊆ Icc l u ×ˢ (univ: Set Qaa) :=
    Qcp hFs (isClosed_Icc.prod isClosed_univ)
  have hc: Qak F:=
    (isCompact_Icc.prod QbP).of_isClosed_subset (Qcc F) hFt
  let C:=Icc (l-R) (u+R)
  let I:=Ioo (l-R) (u+R)
  have hIC: I ⊆ C:=Ioo_subset_Icc_self
  have hinj: InjOn J C:=(QdC (Qcl _ _)
    hJ.continuous.continuousOn (fun x hx=>hd x (QbZ hx))).injOn
  have hsub: Icc l u ⊆ I:=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hFtI: Qam F ⊆ I ×ˢ (univ: Set Qaa) :=
    fun p hp=> ⟨hsub (hFt hp).1,mem_univ _⟩
  have he:=vK hIC hinj (subset_trans subset_closure hFtI)
  rw [fT]
  change Qac (oC C J F) ∧ Qak (oC C J F)
  refine ⟨?_,fP hJ.continuous hc⟩
  rw [he]
  exact rM hJ Qbg (hinj.mono hIC)
    (fun x hx=>(hd x (hIC hx)).ne') hF hc hFtI
open scoped NNReal
lemma iI {W: ℝ→ Qaa→ ℝ} (hc: Qak W.uncurry)
    {n: ℕ} (hn: 0 < n) (e: ℝ) :
    ∃ S: Finset ℤ, ∀ j ∉ S, ∀ a,W ((j:ℝ)/n-e) a= 0:=by
  obtain ⟨R,hR⟩ :=(hc.image Qaz).isBounded.subset_closedBall (0: ℝ)
  obtain ⟨K,hK⟩ :=QdE (R+|e|)
  refine ⟨Qcw (-(K*n:ℤ)) (K*n),?_⟩
  intro j hj a
  by_contra hz
  have hh:=hR ⟨((j:ℝ)/n-e,a),Qau _ hz,rfl⟩
  rw [QcV,Qca,Qar] at hh
  have hjn: (K:ℝ) < |(j:ℝ)/n| :=by
    have hk: (K*n:ℤ) < |j| :=by
      simpa only [QcL,← Qby,not_le] using hj
    have hk' : (K:ℝ)*n < |(j:ℝ)| :=by exact_mod_cast hk
    rw [Qbm,QaB (show (0:ℝ) < n by exact_mod_cast hn)]
    exact (lt_div_iff₀ (by exact_mod_cast hn)).mpr hk'
  have ht:=Qde ((j:ℝ)/n-e) e
  rw [Qda] at ht
  linarith
lemma eN {W: ℝ→ Qaa→ ℝ}
    (hc: Qak W.uncurry) {n: ℕ} (hn: 0 < n) (e: ℝ) :
    QaH (fun j: ℤ=> ∫ a: Qaa, |W ((j:ℝ)/n-e) a|
      ∂Qaf) :=by
  obtain ⟨S,hS⟩ :=iI hc hn e
  apply summable_of_ne_finset_zero (s:=S)
  intro j hj
  simp only [hS j hj,Qck,integral_zero]
lemma pG {c: ℤ→ Qaa→ ℂ}
    {W: ℝ→ Qaa→ ℝ} (hW: Qac W.uncurry)
    (hc: Qak W.uncurry) (hcc: ∀ j,Qac (c j))
    (hcs: QaH (fun j: ℤ=> ∫ a: Qaa, ‖c j a‖^2 ∂Qaf))
    {n: ℕ} (hn: 0 < n) (e: ℝ) :
    QaH (fun j: ℤ=> ∫ a: Qaa,
      |‖c j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e) a| ∂Qaf) :=by
  have hp (j: ℤ) : Qac (fun a=>W ((j:ℝ)/n-e) a) :=
    hW.comp (continuous_const.prodMk QaI)
  have he (j: ℤ) : Integrable (fun a=> |‖c j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e) a|)
      Qaf:=
    (((hcc j).norm.pow 2).sub (continuous_const.mul (hp j))).abs.integrable_of_hasCompactSupport
      (Qao _)
  have hi (j: ℤ) : Integrable (fun a=> ‖c j a‖^2+(n:ℝ)⁻¹*|W ((j:ℝ)/n-e) a|)
      Qaf:=
    (((hcc j).norm.pow 2).add (continuous_const.mul (hp j).abs)).integrable_of_hasCompactSupport
      (Qao _)
  apply Qej (fun j=>integral_nonneg (fun a=>QaF _))
    (f:=fun j=>(∫ a: Qaa, ‖c j a‖^2 ∂Qaf)+
      (n:ℝ)⁻¹*(∫ a: Qaa, |W ((j:ℝ)/n-e) a| ∂Qaf))
  · intro j
    rw [← integral_const_mul,← integral_add]
    · exact integral_mono (he j) (hi j) (fun a=>by
        calc
          _≤ |‖c j a‖^2|+|(n:ℝ)⁻¹*W ((j:ℝ)/n-e) a| :=abs_sub _ _
          _= _:=by rw [QaA (Qaq _),QaS,QaA (inv_nonneg.mpr (QbC n))])
    · exact ((hcc j).norm.pow 2).integrable_of_hasCompactSupport (Qao _)
    · exact (continuous_const.mul (hp j).abs).integrable_of_hasCompactSupport (Qao _)
  · exact hcs.add ((eN hc hn e).mul_left _)
end PkT
namespace PkT
open Function
open scoped ComplexConjugate
lemma bJ (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (j: ℤ) (a: Qaa) :
    iA (-m) H (fun x=>conj (A x)) j a=
      conj (iA m H A (-j) a) :=by
  unfold iA Qax wB
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [QaC,Qbs,QbS,Qdu]
lemma gT (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (j: ℤ) (a: Qaa) :
    ‖iA (-m) H (fun x=>conj (A x)) j a‖ =
      ‖iA m H A (-j) a‖ :=by
  rw [bJ,Complex.norm_conj]
lemma dZ (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (W: ℝ→ Qaa→ ℝ) (n: ℕ) :
    (∑' j: ℤ, ∫ a: Qaa,
      |‖iA (-m) H (fun x=>conj (A x)) j a‖^2-
        (n:ℝ)⁻¹*W (-(j:ℝ)/n) a| ∂Qaf) =
    (∑' j: ℤ, ∫ a: Qaa,
      |‖iA m H A j a‖^2-
        (n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂Qaf) :=by
  simp_rw [gT]
  simpa only [Qcn] using
    tsum_comp_neg (fun j: ℤ=> ∫ a: Qaa,
      |‖iA m H A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|
        ∂Qaf)
lemma zU {I: Set ℝ} {J: ℝ→ ℝ}
    (hinj: InjOn J I) (A: ℝ→ ℂ) (s: ℝ) :
    cA I (fun x=> -J x) (fun x=>conj (A x)) s=
      cA I J A (-s) :=by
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
    simp only [cA,kA,indicator_of_mem hm,
      indicator_of_mem (show -s ∈ J '' I from ⟨x,hx,hxs⟩),h₁,h₂,
      Complex.norm_conj]
    change ‖A x‖^2/|Qad (-J) x| = ‖A x‖^2/|Qad J x|
    rw [deriv.neg,abs_neg]
  · have hm: s ∉ (fun x=> -J x) '' I:=by
      rintro ⟨x,hx,he⟩
      exact hs ⟨x,hx,by linarith⟩
    simp only [cA,kA,indicator_of_notMem hm,indicator_of_notMem hs]
open Function
lemma abs_sub_eq_min (x y: ℝ) : |x-y| = x+y-2*min x y:=by
  rcases le_total x y with h|h <;> simp [h,QcI,QaA] <;> ring
lemma hasSum_floor_cells {h: ℤ→ ℝ} {n: ℝ} (hn: 0 < n)
    (hi: Integrable (fun s: ℝ=>n*h ⌊n*s⌋)) : HasSum h (∫ s,n*h ⌊n*s⌋) :=by
  have hi' : Integrable (fun s: ℝ=>h ⌊s⌋) :=by
    have:=(hi.comp_mul_left' (inv_ne_zero hn.ne')).div_const n
    refine this.congr (.of_forall fun s=> ?_)
    simp only [QdF hn.ne']; field_simp
  have hc (j: ℤ) : (∫ s in Ico (j:ℝ) (j+1),h ⌊s⌋) = h j:=by
    rw [setIntegral_congr_fun measurableSet_Ico (g:=fun _=>h j)
      (fun s hs=>by simp only [Int.floor_eq_iff.mpr hs]),setIntegral_const]
    simp
  have hs:=hasSum_integral_iUnion (fun j: ℤ=>measurableSet_Ico) (pairwise_disjoint_Ico_intCast ℝ)
    hi'.integrableOn
  simp only [hc,iUnion_Ico_intCast,Measure.restrict_univ] at hs
  have he: (∫ s,n*h ⌊n*s⌋) = ∫ x: ℝ,h ⌊x⌋ :=by
    rw [integral_const_mul,Measure.integral_comp_mul_left (fun s: ℝ=>h ⌊s⌋) n,
      QaB (inv_pos.mpr hn),QaC,QdF hn.ne']
  rw [he]; exact hs
lemma cell_tendsto (s: ℝ) : Tendsto (fun n: ℕ=>(⌊(n:ℝ)*s⌋ : ℝ)/n) atTop (𝓝 s) :=by
  apply QeP (g:=fun n: ℕ=>s - 1/(n:ℝ)) (h:=fun _=>s)
  · simpa using (QdG (x:=s)).sub (tendsto_const_nhds.div_atTop
      (Qeo (R:= ℝ)) : Tendsto (fun n: ℕ=>1/(n:ℝ)) atTop (𝓝 0))
  · exact QdG
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp: 0 < (n:ℝ) :=by exact_mod_cast hn
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [Qew ((n:ℝ)*s)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [QbX (show 0 < (n:ℝ) by exact_mod_cast hn),QaT]; exact Int.floor_le _
lemma floor_scheffe {p: ℕ→ ℤ→ ℝ} {w: ℝ→ ℝ} {B S₀ S₁: ℝ}
    (hp0: ∀ n j,0≤ p n j) (hps: ∀ n,QaH (p n))
    (hpM: ∀ n, ∑' j,p n j= ∫ s,w s)
    (hw: Qac w) (hw0: ∀ s,0≤ w s) (hB: ∀ s,w s≤ B)
    (hS: ∀ s,w s ≠ 0→ s ∈ Icc S₀ S₁)
    (hpt: ∀ s,0 < w s→ Tendsto (fun n: ℕ=>(n:ℝ)*p n ⌊(n:ℝ)*s⌋) atTop (𝓝 (w s))) :
    Tendsto (fun n: ℕ=> ∑' j, |p n j-(n:ℝ)⁻¹*w (j/n)|) atTop (𝓝 0) ∧
    ∀ n: ℕ,0 < n→ QaH (fun j=> |p n j-(n:ℝ)⁻¹*w (j/n)|) ∧ ∑' j, |p n j-(n:ℝ)⁻¹*w (j/n)| ≤
      2*∫ s, (Icc S₀ (S₁+1)).indicator (fun _=>B) s:=by
  let bnd: ℝ→ ℝ:=(Icc S₀ (S₁+1)).indicator (fun _=>B)
  have hbi: Integrable bnd:=(integrableOn_const (by simp)).integrable_indicator QcN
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
    · rw [h]; exact Qex (fun _ _=>(hw0 s).trans (hB s)) s
    · have hs:=hS s h
      rw [show bnd s= B from indicator_of_mem (show s ∈ Icc S₀ (S₁+1) from ⟨hs.1,by linarith [hs.2]⟩) _]; exact hB s
  have hGb (n: ℕ) (hn: 0 < n) (s: ℝ) : G n s≤ bnd s:=by
    by_cases h: G n s= 0
    · rw [h]; exact Qex (fun _ _=>(hw0 0).trans (hB 0)) s
    · have hs:=hS _ h
      have hp: 0 < (n:ℝ) :=by exact_mod_cast hn
      have h1: (⌊(n:ℝ)*s⌋:ℝ)/n≤ s:=by
        rw [QbX hp,QaT]; exact Int.floor_le _
      have h2: s < (⌊(n:ℝ)*s⌋:ℝ)/n + 1:=by
        have h3: s < ((⌊(n:ℝ)*s⌋:ℝ)+1)/n:=by
          rw [lt_div_iff₀ hp,QaT]; exact Qew _
        have h4: ((⌊(n:ℝ)*s⌋:ℝ)+1)/n≤ (⌊(n:ℝ)*s⌋:ℝ)/n + 1:=by
          rw [add_div]; gcongr; rw [div_le_one hp]; exact_mod_cast hn
        linarith
      rw [show bnd s= B from indicator_of_mem (show s ∈ Icc S₀ (S₁+1) from ⟨by linarith [hs.1],by linarith [hs.2]⟩) _]
      exact hB _
  have hH0 (n: ℕ) (s: ℝ) : 0≤ Hm n s:=
    le_min (QbN (QbC _) (hp0 _ _)) (hw0 _)
  have hHG (n: ℕ) (s: ℝ) : Hm n s≤ G n s:=QbD _ _
  have hGi (n: ℕ) (hn: 0 < n) : Integrable (G n) :=
    hbi.mono' (hGm n).aestronglyMeasurable (.of_forall fun s=>by
      rw [Qar,QaA (hw0 _)]; exact hGb n hn s)
  have hHi (n: ℕ) (hn: 0 < n) : Integrable (Hm n) :=
    hbi.mono' ((hpm n).min (hGm n)).aestronglyMeasurable (.of_forall fun s=>by
      rw [Qar,QaA (hH0 n s)]; exact (hHG n s).trans (hGb n hn s))
  have hwi: Integrable w:=hbi.mono' hw.aestronglyMeasurable (.of_forall fun s=>by
      rw [Qar,QaA (hw0 _)]; exact hwb s)
  have hsum (n: ℕ) (hn: 0 < n) : HasSum (fun j=> |p n j-(n:ℝ)⁻¹*w (j/n)|)
      ((∫ s,w s)+(∫ s,G n s)-2*∫ s,Hm n s) :=by
    have hp: 0 < (n:ℝ) :=by exact_mod_cast hn
    have hq:=hasSum_floor_cells (h:=fun j: ℤ=>(n:ℝ)⁻¹*w (j/n)) hp
      (by simpa only [QdF hp.ne'] using hGi n hn)
    have hm:=hasSum_floor_cells (h:=fun j: ℤ=>min (p n j) ((n:ℝ)⁻¹*w (j/n))) hp
      (by simpa only [mul_min_of_nonneg _ _ hp.le,QdF hp.ne'] using hHi n hn)
    simp only [mul_min_of_nonneg _ _ hp.le,QdF hp.ne'] at hq hm
    have:=((hps n).hasSum.add hq).sub (hm.mul_left 2)
    rw [hpM n] at this
    simpa only [abs_sub_eq_min] using this
  have hlimG: Tendsto (fun n=> ∫ s,G n s) atTop (𝓝 (∫ s,w s)) :=
    tendsto_integral_filter_of_dominated_convergence bnd (.of_forall fun n=>(hGm n).aestronglyMeasurable)
      (by filter_upwards [eventually_gt_atTop 0] with n hn
          exact .of_forall fun s=>by
            rw [Qar,QaA (hw0 _)]; exact hGb n hn s) hbi
      (.of_forall fun s=>(hw.tendsto s).comp (cell_tendsto s))
  have hlimH: Tendsto (fun n=> ∫ s,Hm n s) atTop (𝓝 (∫ s,w s)) :=by
    refine tendsto_integral_filter_of_dominated_convergence bnd
      (.of_forall fun n=>((hpm n).min (hGm n)).aestronglyMeasurable)
      (by filter_upwards [eventually_gt_atTop 0] with n hn
          exact .of_forall fun s=>by
            rw [Qar,QaA (hH0 n s)]; exact (hHG n s).trans (hGb n hn s)) hbi
      (.of_forall fun s=> ?_)
    have hG:=(hw.tendsto s).comp (cell_tendsto s)
    rcases (hw0 s).lt_or_eq with h | h
    · simpa using (hpt s h).min hG
    · rw [← h] at hG ⊢
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le QdG hG (hH0 ·  s) (hHG · s)
  refine ⟨?_,fun n hn=> ?_⟩
  · have hl:=(QdG (x:= ∫ s,w s)).add hlimG |>.sub (hlimH.const_mul 2)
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
    (hW: QdD W s) (hL: ∀ n, ‖L n‖^2= W (q n)) :
    Tendsto (fun n=> ‖C n‖^2) atTop (𝓝 (W s)) :=by
  have hw: Tendsto (fun n=> ‖L n‖^2) atTop (𝓝 (W s)) :=by
    simpa only [hL,QbI] using hW.tendsto.comp hq
  have hl:=hw.sqrt
  simp only [Real.sqrt_sq (QaM _)] at hl
  have he: Tendsto (fun n=> ‖C n‖-‖L n‖) atTop (𝓝 0) :=by
    apply squeeze_zero_norm' _ (by simpa using h.norm)
    exact .of_forall fun n=>abs_norm_sub_norm_le _ _
  have hc:=he.add hl
  simp only [Qda,QaY] at hc
  simpa only [Qdi (ge_of_tendsto' hw (fun n=>Qaq _))] using hc.pow 2
lemma integral_stationaryWeight {I: Set ℝ} {J: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hI: Qbb I) (hJI: Qbb (J '' I))
    (hJ: ∀ x ∈ I,QbE J (Qad J x) I x) (hinj: InjOn J I)
    (hd: ∀ x ∈ I,Qad J x ≠ 0) (hs: support A ⊆ I) :
    (∫ y,cA I J A y) = ∫ x, ‖A x‖^2:=by
  unfold cA kA
  rw [integral_indicator hJI,integral_image_eq_integral_abs_deriv_smul hI hJ hinj]
  rw [setIntegral_congr_fun hI (g:=fun x=> ‖A x‖^2) (fun x hx=>by
    simp only [QaC,hinj.leftInvOn_invFunOn hx]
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
    (hsupp: ∀ a,QaO (A₀ a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hP: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) P)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (hPV: Qad P= V)
    (hd: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (hHc: ∀ n,Qac (H n)) (hAcont: Qac A) (hδt: Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n: ℕ=> ∑' j: ℤ, ∫ a: Qaa,
      |‖iA m (H n) A j a‖^2-
        (n:ℝ)⁻¹*cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
          (A₀ a) ((j:ℝ)/n)| ∂Qaf)
      atTop (𝓝 0) :=by
  let Φ: ℝ→ ℝ:=fun x=>2*Qag*(m:ℝ)*P x
  let J: ℝ→ ℝ:=fun x=>(m:ℝ)*V x
  let Ib: Set ℝ:=Icc (l-R) (u+R)
  let W: ℝ→ Qaa→ ℝ:=fun s a=>cA Ib J (A₀ a) s
  let K: Set ℝ:=Icc (l-2*R) (u+2*R)
  have hK: QaN K:=isCompact_Icc
  have hKne: K.Nonempty:=nonempty_Icc.mpr (by linarith)
  have hΦ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Φ:=contDiff_const.mul hP
  have hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J:=contDiff_const.mul hV
  have hVd:=hV.differentiable (by simp)
  have he:=wV (m:=(m:ℝ)) (hP.differentiable (by simp)) hVd hPV
  have hIK: Ib ⊆ K:=Icc_subset_Icc (by linarith) (by linarith)
  have hJ' (x: ℝ) (hx: x ∈ K) : 0 < Qad J x:=by
    simp only [J,Qdk _ (hVd x)]
    exact Qbo (by exact_mod_cast hm) (hd x hx)
  have hpos (x: ℝ) (hx: x ∈ K) : 0 < Qal 2 Φ x:=by
    rw [he.2 x]; exact Qbo (by positivity) (hJ' x hx)
  have hinj: InjOn J Ib:=(QdC (Qcl _ _) hJ.continuous.continuousOn
    (fun x hx=>hJ' x (hIK (QbZ hx)))).injOn
  have hW:=dM hJ hAc
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hR (fun x hx=>hJ' x (hIK hx))
  obtain ⟨B₀,hB₀⟩ :=hW.1.bddAbove_range_of_hasCompactSupport hW.2
  let B:=max B₀ 0
  have hB (s: ℝ) (a: Qaa) : W s a≤ B:=(hB₀ ⟨(s,a),rfl⟩).trans (QaQ _ _)
  obtain ⟨S₀,hS₀⟩ :=(hW.2.image Qaz).bddBelow
  obtain ⟨S₁,hS₁⟩ :=(hW.2.image Qaz).bddAbove
  have hS (a: Qaa) (s: ℝ) (h: W s a ≠ 0) : s ∈ Icc S₀ S₁:=by
    have hm: s ∈ Qci '' Qam (fun p: ℝ × Qaa=>W p.1 p.2) :=
      ⟨(s,a),Qau _ h,rfl⟩
    exact ⟨hS₀ hm,hS₁ hm⟩
  have hW0 (s: ℝ) (a: Qaa) : 0≤ W s a:=by
    exact Qex (fun _ _=>Qdf (Qaq _) (QaF _)) s
  have hWc (a: Qaa) : Qac (fun s=>W s a) :=
    hW.1.comp (continuous_id.prodMk Qbi)
  obtain ⟨x₀,hx₀,hmin⟩ :=hK.exists_isMinOn hKne
    (hΦ.continuous_iteratedDeriv 2 (by exact WithTop.coe_le_coe.mpr Qbv)).continuousOn
  obtain ⟨D,hD⟩ :=hK.exists_bound_of_continuousOn
    (hΦ.continuous_iteratedDeriv 2 (by exact WithTop.coe_le_coe.mpr Qbv)).continuousOn
  obtain ⟨M,hM⟩ :=hK.exists_bound_of_continuousOn
    (hΦ.continuous_iteratedDeriv 3 (by exact WithTop.coe_le_coe.mpr Qbv)).continuousOn
  obtain ⟨C₀,hC₀⟩ :=(isCompact_univ.prod hK).exists_bound_of_continuousOn hAc.continuousOn
  obtain ⟨C₁,hC₁⟩ :=(isCompact_univ.prod hK).exists_bound_of_continuousOn hAd.continuousOn
  have hst:=wM (α:=Qaa)
    (hΦ.of_le (by exact WithTop.coe_le_coe.mpr Qbv)) hA₀ hlu hR (hpos x₀ hx₀)
    (d:=Qal 2 Φ x₀) (D:=max 0 D) (C₀:=max 0 C₀) (C₁:=max 0 C₁) (M:=max 0 M)
    ((Qbx _).trans ((hD x₀ hx₀).trans (QaZ _ _)))
    (QaQ _ _) (QaQ _ _) (QaQ _ _)
    (fun x hx=>hmin hx)
    (fun x hx=>(Qbx _).trans ((hD x hx).trans (QaZ _ _)))
    (fun x hx=>(hM x hx).trans (QaZ _ _))
    (fun a x hx=>(hC₀ (a,x) ⟨mem_univ _,hx⟩).trans (QaZ _ _))
    (fun a x hx=>(hC₁ (a,x) ⟨mem_univ _,hx⟩).trans (QaZ _ _)) hsupp
  have hcoef (n: ℕ) (hn: n ≠ 0) (j: ℤ) (a: Qaa) :
      iA m (H n) A j a= ∫ x,A₀ a x * Qah (I *
        ((n:ℝ)*(Φ x-(2*Qag*((j:ℝ)/n-(m:ℝ)*δ n))*x) : ℝ)) :=by
    rw [mO (H₀:=fun x=>(n:ℝ)*(P x+δ n*x)) (hH n) (hA a)
      ((hsupp a).trans (Ioc_subset_Ioc hlo huo))]
    have hn' : (n:ℝ) ≠ 0:=by exact_mod_cast hn
    congr 1; funext x
    rw [show 2*Qag*((m:ℝ)*((n:ℝ)*(P x+δ n*x))-j*x) =
      (n:ℝ)*(Φ x-(2*Qag*((j:ℝ)/n-(m:ℝ)*δ n))*x) by simp only [Φ]; field_simp; ring]
  have hlead (n: ℕ) (j: ℤ) (a: Qaa) :
      ‖jD Φ (A₀ a) (l-R) (u+R) (2*Qag*((j:ℝ)/n-(m:ℝ)*δ n)) n‖^2=
        W ((j:ℝ)/n-(m:ℝ)*δ n) a:=
    uN (hΦ.of_le (by exact WithTop.coe_le_coe.mpr Qbv))
      hJ.continuous (by linarith) he.1 he.2 (fun x hx=>hJ' x (hIK hx)) _ _
  have hpt (a: Qaa) (s: ℝ) : Tendsto (fun n: ℕ=>
      (n:ℝ)*‖iA m (H n) A ⌊(n:ℝ)*s⌋ a‖^2) atTop (𝓝 (W s a)) :=by
    let q: ℕ→ ℝ:=fun n=>(⌊(n:ℝ)*s⌋:ℝ)/n-(m:ℝ)*δ n
    have hq: Tendsto q atTop (𝓝 s) :=by
      simpa using (cell_tendsto s).sub (hδt.const_mul (m:ℝ))
    have hlim: Tendsto (fun n: ℕ=>(Qan n: ℂ)*(∫ x,A₀ a x * Qah (I *
        ((n:ℝ)*(Φ x-(2*Qag*q n)*x) : ℝ))) -
        jD Φ (A₀ a) (l-R) (u+R) (2*Qag*q n) n) atTop (𝓝 0) :=by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Qeo (R:= ℝ)).eventually
        (Metric.tendstoUniformly_iff.mp hst ε hε)] with n hn
      rw [dist_comm]; exact hn (a,2*Qag*q n)
    have hmm:=moving_mass hlim hq ((hWc a).continuousAt)
      (fun n=>by simpa [q] using hlead n ⌊(n:ℝ)*s⌋ a)
    apply hmm.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hcoef n hn.ne',Qay,QbL,QbK,Qar,
      sq_abs,Qdi (QbC _)]
  have hmass (n: ℕ) (a: Qaa) :
      HasSum (fun j: ℤ=> ‖iA m (H n) A j a‖^2) (∫ s,W s a) :=by
    have hc: Qac (wB m (H n) A a) :=
      (nC (hHc n) hAcont).comp (continuous_const.prodMk QaI)
    have hs: HasSum (fun j: ℤ=> ‖iA m (H n) A j a‖^2)
        (∫ θ, ‖wB m (H n) A a θ‖^2 ∂Qaf) :=by
      have h:=(oG hc).hasSum
      rw [mG hc] at h
      exact h
    convert hs using 1
    rw [integral_stationaryWeight QcN
      (measurableSet_Icc.image_of_continuousOn_injOn hJ.continuous.continuousOn hinj)
      (fun x _=>((hJ.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt) hinj
      (fun x hx=>(hJ' x (hIK hx)).ne')
      ((hsupp a).trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))))]
    rw [show (Qaf: Measure Qaa) = volume by
      rw [QcO]; simp, ← UnitAddCircle.integral_preimage o]
    rw [setIntegral_congr_fun QcU (g:=fun x=> ‖A₀ a x‖^2) (fun x hx=>by
      simp [wB,hA a x hx,QbB])]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=> ?_)).symm
    have: A₀ a x= 0:=by
      by_contra h; exact hx (Ioc_subset_Ioc hlo huo (hsupp a h))
    simp [this]
  have hsch (a: Qaa) :=floor_scheffe (p:=fun n j=> ‖iA m (H n) A j a‖^2)
    (w:=fun s=>W s a) (B:=B) (S₀:=S₀) (S₁:=S₁)
    (fun _ _=>Qaq _) (fun n=>(hmass n a).summable) (fun n=>(hmass n a).tsum_eq)
    (hWc a) (fun s=>hW0 s a) (fun s=>hB s a) (hS a) (fun s _=>hpt a s)
  let Kb: ℝ:=2*∫ s, (Icc S₀ (S₁+1)).indicator (fun _=>B) s
  let g: ℕ→ ℤ→ Qaa→ ℝ:=fun n j a=>
    |‖iA m (H n) A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|
  have hgc (n: ℕ) (j: ℤ) : Qac (g n j) :=
    (((iB (hHc n) hAcont j).norm.pow 2).sub
      (continuous_const.mul (hW.1.comp (continuous_const.prodMk QaI)))).abs
  have hEm (n: ℕ) : AEStronglyMeasurable (fun a=> ∑' j,g n j a) Qaf:=
    (Measurable.tsum (fun j=>(hgc n j).measurable)).aestronglyMeasurable
  have hEb (n: ℕ) (hn: 0 < n) (a: Qaa) : ‖∑' j,g n j a‖ ≤ Kb:=by
    rw [Qar,QaA (tsum_nonneg (fun j=>QaF _))]
    exact ((hsch a).2 n hn).2
  have hswap: ∀ᶠ n: ℕ in atTop, (∑' j: ℤ, ∫ a,g n j a ∂Qaf) =
      ∫ a, ∑' j,g n j a ∂Qaf:=by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (hasSum_integral_of_dominated_convergence (g n) (fun j=>(hgc n j).aestronglyMeasurable)
      (fun j=> .of_forall fun a=>le_of_eq (Real.norm_of_nonneg (QaF _)))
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
lemma oL
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {P V: ℝ→ ℝ} {m: ℤ} {δ: ℕ→ ℝ} {H: ℕ→ Qaa→ Qaa}
    {o l u R: ℝ}
    (hm: m ≠ 0)
    (hH: ∀ n (x: ℝ),H n (x: Qaa) = ((n:ℝ)*(P x+δ n*x) : Qaa))
    (hA: ∀ a x,x ∈ Ioc o (o+1) → A ((x: Qaa),a) = A₀ a x)
    (hA₀: ∀ a,Qab ℝ 2 (A₀ a)) (hAc: Qac A₀.uncurry)
    (hAd: Qac (fun p: Qaa × ℝ=>Qad (A₀ p.1) p.2))
    (hsupp: ∀ a,QaO (A₀ a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hP: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) P)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (hPV: Qad P= V)
    (hd: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (hHc: ∀ n,Qac (H n)) (hAcont: Qac A) (hδt: Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n: ℕ=> ∑' j: ℤ, ∫ a: Qaa,
      |‖iA m (H n) A j a‖^2-
        (n:ℝ)⁻¹*cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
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
      apply QdC (Qcl _ _)
        ((contDiff_const.mul hV).continuous.continuousOn)
      intro x hx
      rw [Qdk _ (hV.differentiable (by simp) x)]
      exact Qbo (by exact_mod_cast hm') (hd x (by
        have hx' :=QbZ hx
        constructor <;> linarith [hx'.1,hx'.2]))
    have href (a: Qaa) (s: ℝ) :
        cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s=
        cA (Icc (l-R) (u+R)) (fun x=>(-m:ℝ)*V x)
          (fun x=>conj (A₀ a x)) (-s) :=by
      simpa only [neg_mul,Qbs,Qey] using
        zU hJ (fun x=>conj (A₀ a x)) s
    have he (n: ℕ) :
        (∑' j: ℤ, ∫ a: Qaa,
          |‖iA m (H n) A j a‖^2-
            (n:ℝ)⁻¹*cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
              (A₀ a) ((j:ℝ)/n)| ∂Qaf) =
        (∑' j: ℤ, ∫ a: Qaa,
          |‖iA (-m) (H n) (fun x=>conj (A x)) j a‖^2-
            (n:ℝ)⁻¹*cA (Icc (l-R) (u+R)) (fun x=>(-m:ℝ)*V x)
              (fun x=>conj (A₀ a x)) ((j:ℝ)/n)| ∂Qaf) :=by
      simp_rw [href]
      simpa only [Qbs,Qey,Qcn,neg_div] using
        dZ (-m) (H n) (fun x=>conj (A x))
          (fun s a=>cA (Icc (l-R) (u+R)) (fun x=>(-m:ℝ)*V x)
            (fun x=>conj (A₀ a x)) s) n
    simpa only [he,Qcn] using hs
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
def pA (o: ℝ) (q: Qaa→ ℝ) : ℝ→ ℝ:=
  (Ioc o (o+1)).indicator (fun x=>q (x: Qaa))
lemma vJ (o: ℝ) (q: Qaa→ ℝ) :
    (∫ x,pA o q x) = ∫ a,q a ∂Qaf:=by
  rw [pA,integral_indicator QcU]
  have h:=QdM 1 o q
  simpa [QcO] using h
lemma vB {q: Qaa→ ℝ}
    (hq: Integrable q Qaf) (o: ℝ) :
    Integrable (pA o q) :=by
  have hmp: MeasurePreserving (fun x: ℝ=>(x: Qaa))
      (volume.restrict (Ioc o (o+1))) Qaf:=by
    simpa [QcO] using AddCircle.measurePreserving_mk 1 o
  have hi: IntegrableOn (fun x: ℝ=>q (x: Qaa)) (Ioc o (o+1)) :=
    (hmp.integrable_comp hq.aestronglyMeasurable).2 hq
  exact hi.integrable_indicator QcU
lemma eQ {Y: Type*} [Qas Y]
    {q: Qaa→ ℝ} (hq: Integrable q Qaf)
    {T: Qaa→ Y} (hT: Qai T) (o: ℝ) :
    ((volume: Measure ℝ).withDensityᵥ (pA o q)).map
      (fun x: ℝ=>T (x: Qaa)) =
    (AddCircle.haarAddCircle.withDensityᵥ q).map T:=by
  have hTm: Qai (fun x: ℝ=>T (x: Qaa)) :=hT.comp QbF
  ext s hs
  rw [VectorMeasure.map_apply _ hTm hs,VectorMeasure.map_apply _ hT hs,
    withDensityᵥ_apply (vB hq o) (hTm hs),
    withDensityᵥ_apply hq (hT hs)]
  rw [← integral_indicator (hTm hs),← integral_indicator (hT hs)]
  rw [← vJ o ((T ⁻¹' s).indicator q)]
  congr 1
  funext x
  by_cases hx: x ∈ Ioc o (o+1) <;> by_cases hxs: T (x: Qaa) ∈ s <;>
    simp [pA,hx,hxs]
lemma dD {q: Qaa→ ℝ} {q₀: ℝ→ ℝ} {o: ℝ}
    (he: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hs: QaO q₀ ⊆ Ioc o (o+1)) : pA o q= q₀:=by
  funext x
  by_cases hx: x ∈ Ioc o (o+1)
  · simp [pA,hx,he x hx]
  · have hzero: q₀ x= 0:=by by_contra hn; exact hx (hs hn)
    simp [pA,hx,hzero]
lemma eE {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hI: Qbb I) (himage: Qbb (J '' I))
    (hJ: ∀ x ∈ I,QbE J (D x) I x) (hinj: InjOn J I)
    (hg: ∀ x ∈ I,g (J x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    (hq: IntegrableOn q I) : Integrable (kA I J g D q) :=by
  have he: IntegrableOn (kA I J g D q) (J '' I) :=by
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hI hJ hinj]
    apply hq.congr (ae_restrict_of_forall_mem hI (fun x hx=> ?_))
    rw [QaC,tN hg hx]
    field_simp [abs_ne_zero.mpr (hD x hx)]
  have hs: (J '' I).indicator (kA I J g D q) = kA I J g D q:=by
    funext y
    by_cases hy: y ∈ J '' I
    · exact indicator_of_mem hy _
    · simp [hy,kA]
  simpa only [hs] using he.integrable_indicator himage
lemma dU {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hI: Qbb I) (himage: Qbb (J '' I)) (hJm: Qai J)
    (hJ: ∀ x ∈ I,QbE J (D x) I x) (hinj: InjOn J I)
    (hg: ∀ x ∈ I,g (J x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    (hq: Integrable q) (hqs: QaO q ⊆ I) :
    ((volume: Measure ℝ).withDensityᵥ q).map J=
      (volume: Measure ℝ).withDensityᵥ (kA I J g D q) :=by
  have hK:=eE hI himage hJ hinj hg hD hq.integrableOn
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
  have hright: (∫ y,s.indicator (kA I J g D q) y) =
      ∫ y in J '' I,s.indicator (kA I J g D q) y:=by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_cases hys: y ∈ s <;> simp [hys,kA,hy]
  rw [hleft,hright,integral_image_eq_integral_abs_deriv_smul hI hJ hinj]
  apply setIntegral_congr_fun hI
  intro x hx
  dsimp only
  rw [QaC]
  by_cases hxs: J x ∈ s
  · rw [indicator_of_mem (show x ∈ J ⁻¹' s from hxs),indicator_of_mem hxs,tN hg hx]
    field_simp [abs_ne_zero.mpr (hD x hx)]
  · rw [indicator_of_notMem (show x ∉ J ⁻¹' s from hxs),indicator_of_notMem hxs,mul_zero]
lemma eU {X Y: Type*} [Qas X] [Qas Y]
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
lemma fH {q: Qaa→ ℝ} {q₀ J₀ g D: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: QaO q₀ ⊆ Ioc o (o+1)) (hqs: QaO q₀ ⊆ I)
    (hj: Qai J) (hj₀: Qai J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hI: Qbb I) (himage: Qbb (J₀ '' I))
    (hJ: ∀ x ∈ I,QbE J₀ (D x) I x) (hinj: InjOn J₀ I)
    (hg: ∀ x ∈ I,g (J₀ x) = x) (hD: ∀ x ∈ I,D x ≠ 0) :
    (AddCircle.haarAddCircle.withDensityᵥ q).map J=
      (volume: Measure ℝ).withDensityᵥ (kA I J₀ g D q₀) :=by
  have hlift:=dD hq₀ hq₀s
  have hi: Integrable q₀:=by rw [← hlift]; exact vB hq o
  rw [← eQ hq hj o,hlift]
  rw [eU (T₁:=fun x: ℝ=>J (x: Qaa)) hi (hj.comp QbF) hj₀
    (fun x hx=>hJe x (hqs hx))]
  exact dU hI himage hj₀ hJ hinj hg hD hi hqs
lemma iT {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {f: X→ ℝ} {g: Y→ ℝ} {T: X→ Y}
    (hf: Integrable f μ) (hg: Integrable g ν) (hT: Qai T)
    (hmap: (μ.withDensityᵥ f).map T= ν.withDensityᵥ g) :
    (∫ y, |g y| ∂ν) ≤ ∫ x, |f x| ∂μ:=by
  have hv:=MeasureTheory.VectorMeasure.variation_map_le (μ:=μ.withDensityᵥ f) (φ:=T)
  rw [hmap,Measure.variation_withDensityᵥ hg,Measure.variation_withDensityᵥ hf] at hv
  have hh:=hv univ
  rw [Measure.map_apply hT MeasurableSet.univ] at hh
  simp only [preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
  have he (z: ℝ) : ‖z‖ₑ= Qap |z| :=Real.enorm_eq_ofReal_abs z
  simp_rw [he] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal hg.abs (Qbk (fun _=>QaF _)),
    ← ofReal_integral_eq_lintegral_ofReal hf.abs (Qbk (fun _=>QaF _))] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _=>QaF _))).mp hh
lemma wK {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {f₁ f₂: X→ ℝ} {g₁ g₂: Y→ ℝ} {T: X→ Y}
    (hf₁: Integrable f₁ μ) (hf₂: Integrable f₂ μ)
    (hg₁: Integrable g₁ ν) (hg₂: Integrable g₂ ν) (hT: Qai T)
    (h₁: (μ.withDensityᵥ f₁).map T= ν.withDensityᵥ g₁)
    (h₂: (μ.withDensityᵥ f₂).map T= ν.withDensityᵥ g₂) :
    (∫ y, |g₁ y-g₂ y| ∂ν) ≤ ∫ x, |f₁ x-f₂ x| ∂μ:=by
  apply iT (hf₁.sub hf₂) (hg₁.sub hg₂) hT
  rw [withDensityᵥ_sub hf₁ hf₂,withDensityᵥ_sub hg₁ hg₂]
  have he:=map_sub (MeasureTheory.VectorMeasure.mapGm T) (μ.withDensityᵥ f₁) (μ.withDensityᵥ f₂)
  change (μ.withDensityᵥ f₁-μ.withDensityᵥ f₂).map T=
    (μ.withDensityᵥ f₁).map T-(μ.withDensityᵥ f₂).map T at he
  rw [he,h₁,h₂]
lemma fQ {q: ℝ→ ℝ} (hq: Integrable q)
    {n: ℝ} (hn: 0 < n) (j: ℝ) :
    ((volume: Measure ℝ).withDensityᵥ (fun y=>n⁻¹*q y)).map (fun y=>(j+y)/n) =
      (volume: Measure ℝ).withDensityᵥ (fun t=>q (n*t-j)) :=by
  have hmap: Qai (fun y: ℝ=>(j+y)/n) :=by fun_prop
  have hq' : Integrable (fun t=>q (n*t-j)) :=by
    simpa only [QbM] using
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
  simp only [QaC,QaB (inv_pos.mpr hn)]
lemma yM {X: Type*} [Qas X]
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
      integral_const_mul,QaC]
  have heq: (volume: Measure ℝ).withDensityᵥ (fun y=>n⁻¹*q y) =
      n⁻¹ • (volume: Measure ℝ).withDensityᵥ q:=by
    ext s hs
    rw [withDensityᵥ_apply (hq.const_mul _) hs,smul_apply,withDensityᵥ_apply hq hs,
      integral_const_mul,QaC]
  rw [he,VectorMeasure.map_smul,hpush,← heq]
  exact fQ hq hn j
def sB (I: Set ℝ) (J g D q: ℝ→ ℝ) (s y: ℝ) : ℝ:=
  |s|⁻¹*kA I J g D q (y/s)
lemma lX {I: Set ℝ} (J g D q: ℝ→ ℝ) {s: ℝ} (hs: s ≠ 0) (y: ℝ) :
    kA I (fun x=>s*J x) (fun y=>g (y/s)) (fun x=>s*D x) q y=
      sB I J g D q s y:=by
  classical
  have he: y ∈ (fun x=>s*J x) '' I ↔ y/s ∈ J '' I:=by
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,by rw [← hxy]; field_simp⟩
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,by change s*J x= y; rw [hxy]; field_simp⟩
  by_cases hy: y/s ∈ J '' I
  · simp only [kA,sB,indicator_of_mem hy,
      indicator_of_mem (he.mpr hy),QaS]
    ring
  · simp only [kA,sB,indicator_of_notMem hy,
      indicator_of_notMem (fun h=>hy (he.mp h)),mul_zero]
lemma vI {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hq: Integrable (kA I J g D q)) {s: ℝ} (hs: s ≠ 0) :
    Integrable (sB I J g D q s) :=
  ((integrable_comp_div_iff _ hs).2 hq).const_mul _
lemma xV {q: Qaa→ ℝ} {q₀ J₀ g D: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: QaO q₀ ⊆ Ioc o (o+1)) (hqs: QaO q₀ ⊆ I)
    (hj: Qai J) (hj₀: Qai J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hI: Qbb I) (himage: Qbb (J₀ '' I))
    (hJ: ∀ x ∈ I,QbE J₀ (D x) I x) (hinj: InjOn J₀ I)
    (hg: ∀ x ∈ I,g (J₀ x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    {s n: ℝ} (hs: s ≠ 0) (hn: 0 < n) (j: ℝ) :
    (AddCircle.haarAddCircle.withDensityᵥ (fun a=>n⁻¹*q a)).map
        (fun a=>(j+s*J a)/n) =
      (volume: Measure ℝ).withDensityᵥ
        (fun t=>sB I J₀ g D q₀ s (n*t-j)) :=by
  have hqi: Integrable q₀:=by
    rw [← dD hq₀ hq₀s]
    exact vB hq o
  have hK:=eE hI himage hJ hinj hg hD hqi.integrableOn
  have hsim: Qbb ((fun x=>s*J₀ x) '' I) :=by
    have he: (fun x=>s*J₀ x) '' I= (fun y: ℝ=>s*y) '' (J₀ '' I) :=by
      rw [image_image]
    rw [he]
    exact (Homeomorph.mulLeft₀ s hs).measurableEmbedding.measurableSet_image.mpr himage
  have hp:=fH (g:=fun y=>g (y/s)) hq hq₀ hq₀s hqs
    (measurable_const.mul hj) (measurable_const.mul hj₀)
    (fun x hx=>congrArg (fun y=>s*y) (hJe x hx)) hI hsim
    (fun x hx=>(hJ x hx).const_mul s)
    (fun x hx y hy he=>hinj hx hy (mul_left_cancel₀ hs he))
    (fun x hx=>show g (s*J₀ x/s) = x by simpa [hs] using hg x hx)
    (fun x hx=>Qcx hs (hD x hx))
  have he: kA I (fun x=>s*J₀ x) (fun y=>g (y/s)) (fun x=>s*D x) q₀=
      sB I J₀ g D q₀ s:=funext (lX _ _ _ _ hs)
  change (AddCircle.haarAddCircle.withDensityᵥ q).map (fun a=>s*J a) =
    (volume: Measure ℝ).withDensityᵥ
      (kA I (fun x=>s*J₀ x) (fun y=>g (y/s)) (fun x=>s*D x) q₀) at hp
  rw [he] at hp
  exact yM hq (vI hK hs)
    (measurable_const.mul hj) hp hn j
lemma jT {Y ι: Type*} [Qas Y] {ν: Measure Y}
    (S: Finset ι) {f: ι→ Y→ ℝ} (hf: ∀ i ∈ S,Integrable (f i) ν) :
    (∫ y, |∑ i ∈ S,f i y| ∂ν) ≤ ∑ i ∈ S, ∫ y, |f i y| ∂ν:=by
  calc
    _≤ ∫ y, ∑ i ∈ S, |f i y| ∂ν:=by
      apply integral_mono_of_nonneg
      · exact Qbk (fun _=>QaF _)
      · exact integrable_finsetSum _ (fun i hi=>(hf i hi).abs)
      · exact Qbk (fun y=>Qez _ _)
    _= _:=integral_finsetSum _ (fun i hi=>(hf i hi).abs)
lemma mX {q w χ ψ: ℝ} (hq: 0≤ q)
    (hχ: 0≤ χ∧ χ≤ 1) (hχw: w ≠ 0→ χ= 1)
    (hψ: 0≤ ψ∧ ψ≤ 1) :
    |ψ^2*χ^2*q-ψ^2*w| ≤ |q-w| :=by
  have hχ2: χ^2≤ 1:=by nlinarith [hχ.1,hχ.2]
  have hψ2: ψ^2≤ 1:=by nlinarith [hψ.1,hψ.2]
  have hh: |χ^2*q-w| ≤ |q-w| :=by
    by_cases hw: w= 0
    · rw [hw,QaL,QaL,QaA hq,QaA (QbN (Qaq _) hq)]
      exact QdU hq hχ2
    · simp [hχw hw]
  calc
    _= ψ^2*|χ^2*q-w| :=by rw [mul_assoc,← QbJ,QaS,QaA (Qaq _)]
    _≤ |χ^2*q-w| :=QdU (QaF _) hψ2
    _≤ _:=hh
def mA (I: Set ℝ) (J g D q₀: ℝ→ ℝ) (n j t: ℝ) : ℝ:=
  sB I J g D (fun a=>n*q₀ a) (j/n) (n*t-j)
lemma yD {I: Set ℝ} {J g D q₀: ℝ→ ℝ}
    (hI: Qbb I) (himage: Qbb (J '' I))
    (hJ: ∀ x ∈ I,QbE J (D x) I x) (hinj: InjOn J I)
    (hg: ∀ x ∈ I,g (J x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    (hq: Integrable q₀) {n j: ℝ} (hn: 0 < n) (hj: j ≠ 0) :
    Integrable (mA I J g D q₀ n j) :=by
  have hi:=vI
    (eE hI himage hJ hinj hg hD (hq.const_mul n).integrableOn)
    (div_ne_zero hj hn.ne')
  change Integrable (fun t=>sB I J g D (fun a=>n*q₀ a) (j/n) (n*t-j))
  simpa only [QbM] using
    (integrable_comp_mul_left_iff (fun x=>
      sB I J g D (fun a=>n*q₀ a) (j/n) (x+ -j)) hn.ne').2
      (hi.comp_add_right (-j))
lemma nO {q: Qaa→ ℝ} {q₀ J₀ g D: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: QaO q₀ ⊆ Ioc o (o+1)) (hqs: QaO q₀ ⊆ I)
    (hj: Qai J) (hj₀: Qai J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hI: Qbb I) (himage: Qbb (J₀ '' I))
    (hJ: ∀ x ∈ I,QbE J₀ (D x) I x) (hinj: InjOn J₀ I)
    (hg: ∀ x ∈ I,g (J₀ x) = x) (hD: ∀ x ∈ I,D x ≠ 0)
    {n j: ℝ} (hn: 0 < n) (hjn: j ≠ 0) :
    (AddCircle.haarAddCircle.withDensityᵥ q).map
        (fun a=>(j+(j/n)*J a)/n) =
      (volume: Measure ℝ).withDensityᵥ (mA I J₀ g D q₀ n j) :=by
  have hsupp (L: Set ℝ) (hh: QaO q₀ ⊆ L) :
      QaO (fun a=>n*q₀ a) ⊆ L:=by
    intro x hx
    apply hh
    intro hz
    exact hx (by simp only [hz,mul_zero])
  have hp:=xV (q:=fun a=>n*q a) (q₀:=fun a=>n*q₀ a)
    (s:=j/n) (hq.const_mul n) (fun x hx=>congrArg (fun y=>n*y) (hq₀ x hx))
    (hsupp _ hq₀s) (hsupp _ hqs) hj hj₀ hJe hI himage hJ hinj hg hD
    (div_ne_zero hjn hn.ne') hn j
  change _= (volume: Measure ℝ).withDensityᵥ
    (fun t=>sB I J₀ g D (fun a=>n*q₀ a) (j/n) (n*t-j))
  simpa only [← mul_assoc,inv_mul_cancel₀ hn.ne',QaX] using hp
end PkT
noncomputable section
open Set Function Filter
open scoped Topology NNReal
namespace PkT
def bC (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × ℝ→ ℝ) (p: ℝ × ℝ) : ℝ:=by
  classical
  exact if p.1 ∈ J '' I then F (invFunOn J I p.1,p.2) / |Qad J (invFunOn J I p.1)| else 0
lemma oJ {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ} :
    support (bC I J F) ⊆ (fun p: ℝ × ℝ=>(J p.1,p.2)) '' Qam F:=by
  rintro ⟨s,a⟩ hh
  have hs: s ∈ J '' I:=by
    by_contra hn
    exact hh (by simp [bC,hn])
  have hp:=invFunOn_pos hs
  refine ⟨(invFunOn J I s,a),Qau F ?_,?_⟩
  · intro hz
    exact hh (by simp [bC,hs,hz])
  · simp only [hp.2]
lemma gP {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qac J) (hc: Qak F) : Qak (bC I J F) :=by
  apply QcA (hc.image (by fun_prop: Qac (fun p: ℝ × ℝ=>(J p.1,p.2))))
  intro p hp
  by_contra hn
  exact hp (oJ hn)
lemma iK {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hc: Qak F)
    (hs: Qam F ⊆ I ×ˢ univ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (bC I J F) :=by
  classical
  let g:=invFunOn J I
  let M:=(fun p: ℝ × ℝ=>(J p.1,p.2)) '' Qam F
  have hM: QaN M:=hc.image (by fun_prop)
  have hzero {p: ℝ × ℝ} (hp: p ∉ M) : bC I J F p= 0:=
    notMem_support.mp (fun hn=>hp (oJ hn))
  have hD: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Qad J) :=by
    exact hJ.deriv'
  rw [Qdy]
  intro p
  by_cases hp: p ∈ M
  · rcases hp with ⟨⟨x,a⟩,hx,rfl⟩
    have hxI: x ∈ I:=(hs hx).1
    have hy: J x ∈ J '' I:=mem_image_of_mem J hxI
    have hgi:=mD hJ hIo hinj hxI
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hxI)
    have hge: g (J x) = x:=by
      exact hinj (invFunOn_pos hy).1 hxI (invFunOn_pos hy).2
    have hin: Qco ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=>(g p.1,p.2)) (J x,a) :=
      (hgi.comp (J x,a) QdV).prodMk contDiffAt_snd
    have hDen: Qco ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=> |Qad J (g p.1)|) (J x,a) :=by
      have hh: Qco ℝ ((⊤:ℕ∞):Qae ℕ∞)
          (fun p: ℝ × ℝ=>Qad J (g p.1)) (J x,a) :=
        hD.contDiffAt.comp (J x,a) (hgi.comp (J x,a) QdV)
      exact (contDiffAt_abs (by simpa only [hge] using hd x hxI)).comp (J x,a) hh
    have hquot: Qco ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=>F (g p.1,p.2) / |Qad J (g p.1)|) (J x,a) :=by
      apply (hF.contDiffAt.comp _ hin).div hDen
      simpa only [hge] using abs_ne_zero.mpr (hd x hxI)
    apply hquot.congr_of_eventuallyEq
    have hnear: ∀ᶠ p: ℝ × ℝ in 𝓝 (J x,a),p.1 ∈ J '' I:=
      continuous_fst.continuousAt.eventually ((nB hJ hIo hd).mem_nhds hy)
    filter_upwards [hnear] with p hp
    simp only [bC,if_pos hp,g]
  · apply (Qdl (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact hzero hq
lemma uQ {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qac J) (hc: Qak F) :
    ∃ A D: ℝ,0≤ A∧ 0≤ D∧
      (∀ s a,A < |s| → bC I J F (s,a) = 0) ∧
      (∀ s a,D < |a| → bC I J F (s,a) = 0) :=by
  have hC:=gP (I:=I) hJ hc
  obtain ⟨R,hR⟩ :=hC.isBounded.subset_closedBall (0: ℝ × ℝ)
  refine ⟨max R 0,max R 0,QaZ _ _,QaZ _ _,?_,?_⟩
  · intro s a hs
    by_contra hn
    have hh:=hR (Qau _ hn)
    rw [QcV,Qca,Prod.norm_def] at hh
    have hab: |s| ≤ R:=by simpa only [Qar] using (QaQ ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hab.trans (QaQ _ _))) hs
  · intro s a hs
    by_contra hn
    have hh:=hR (Qau _ hn)
    rw [QcV,Qca,Prod.norm_def] at hh
    have hab: |a| ≤ R:=by simpa only [Qar] using (QaZ ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hab.trans (QaQ _ _))) hs
def oB (F: ℝ × ℝ→ ℝ) (L β s y: ℝ) : ℝ:=
  (|s| * L)⁻¹ * F (s,(y/s-β)/L)
lemma nD {F: ℝ × ℝ→ ℝ} {L β A s y: ℝ}
    (hF: ∀ s a,A < |s| → F (s,a) = 0) (hs: A < |s|) :
    oB F L β s y= 0:=by simp [oB,hF _ _ hs]
lemma tE {F: ℝ × ℝ→ ℝ} {L β A D s y: ℝ}
    (hL: 0 < L) (_hA: 0≤ A) (hD: 0≤ D)
    (hFs: ∀ s a,A < |s| → F (s,a) = 0)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0)
    (hy: A*(L*D+|β|) < |y|) : oB F L β s y= 0:=by
  by_cases hs: s= 0
  · simp [oB,hs]
  by_cases hsA: A < |s|
  · exact nD hFs hsA
  have hsA' : |s| ≤ A:=Qdm hsA
  have hh: D < |(y/s-β)/L| :=by
    by_contra hn
    have hn' :=Qdm hn
    rw [Qbm,QaB hL,QbX hL] at hn'
    have hb:=Qde (y/s-β) β
    rw [Qda] at hb
    have hx: |y/s| ≤ L*D+|β| :=by linarith
    rw [Qbm,QbX (abs_pos.mpr hs)] at hx
    have hright: (L*D+|β|)*|s| ≤ (L*D+|β|)*A:=
      Qaw hsA' (by positivity)
    nlinarith
  simp [oB,hFa _ _ hh]
lemma iP {F: ℝ × ℝ→ ℝ} {L β A D: ℝ}
    (hL: 0 < L) (hA: 0≤ A) (hD: 0≤ D)
    (hFs: ∀ s a,A < |s| → F (s,a) = 0)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) :
    Qak (QbR (oB F L β)) :=by
  apply QcA
    ((isCompact_Icc (a:= -A) (b:=A)).prod
      (isCompact_Icc (a:= -(A*(L*D+|β|))) (b:=A*(L*D+|β|))))
  rintro ⟨s,y⟩ hp
  simp only [mem_prod,mem_Icc,← Qby,not_and_or,not_le] at hp
  rcases hp with hs | hy
  · exact nD hFs hs
  · exact tE hL hA hD hFs hFa hy
lemma zH {F: ℝ × ℝ→ ℝ} {L β ε: ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hε: 0 < ε)
    (hz: ∀ s a, |s| < ε→ F (s,a) = 0) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (QbR (oB F L β)) :=by
  rw [Qdy]
  rintro ⟨s,y⟩
  by_cases hs: s= 0
  · have he: ∀ᶠ p: ℝ × ℝ in 𝓝 (s,y), |p.1| < ε:=by
      have hc: Qac (fun p: ℝ × ℝ=> |p.1|) :=by fun_prop
      apply hc.continuousAt.eventually (Qdh ?_)
      simpa [hs] using hε
    apply (Qdl (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with p hp
    simp [QbR,oB,hz _ _ hp]
  · have ha: Qco ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=> |p.1|) (s,y) :=by
      exact (contDiffAt_abs hs).comp (s,y) QdV
    have hin: Qco ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun p: ℝ × ℝ=>(p.1,(p.2/p.1-β)/L)) (s,y) :=by
      exact contDiffAt_fst.prodMk (((contDiffAt_snd.div QdV hs).sub Qdl).div_const L)
    by_cases hL: L= 0
    · have he: QbR (oB F L β) = fun _=>(0:ℝ) :=by
        funext p; simp [QbR,oB,hL]
      rw [he]
      exact Qdl
    · exact ((ha.mul Qdl).inv (Qcx (abs_ne_zero.mpr hs) hL)).mul
        (hF.contDiffAt.comp (s,y) hin)
lemma pL {F: ℝ × ℝ→ ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hc: Qak F) : ∃ C: ℝ≥0,Qcd C F:=by
  obtain ⟨C,hC⟩ :=(hc.fderiv (𝕜:= ℝ)).exists_bound_of_continuous
    (hF.continuous_fderiv (by simp))
  refine ⟨⟨max C 0,QaZ _ _⟩, ?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by simp))
  intro p
  exact (hC p).trans (QaQ _ _)
lemma oO {K: ℝ→ ℝ→ ℝ}
    (hK: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (QbR K))
    (hc: Qak (QbR K)) :
    ∃ C: ℝ≥0, ∀ y,Qcd C (fun s=>K s y) :=by
  obtain ⟨C,hC⟩ :=pL hK hc
  refine ⟨C,fun y=> ?_⟩
  have hp: Qcd 1 (fun s: ℝ=>(s,y)) :=by
    simpa using (LipschitzWith.id.prodMk (LipschitzWith.const y))
  simpa only [QaE,QbI,QbR] using hC.comp hp
end PkT
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace PkT
private def fF (x: ℝ) (M: ℕ) : Finset ℤ:=
  Qcw (⌊x⌋-(M:ℤ)-1) (⌊x⌋+(M:ℤ)+1)
private lemma qL {x: ℝ} {M: ℕ} {j: ℤ}
    (hj: |x-j| ≤ M) : j ∈ fF x M:=by
  have hf:=Int.floor_le x
  have hf' :=Qew x
  have ha:=abs_le.mp hj
  simp only [fF,QcL]
  constructor
  · have: (⌊x⌋:ℝ)-(M:ℝ)-1≤ j:=by linarith
    exact_mod_cast this
  · have: (j:ℝ) ≤ (⌊x⌋:ℝ)+(M:ℝ)+1:=by linarith
    exact_mod_cast this
private lemma eZ (x: ℝ) (M: ℕ) :
    (fF x M).card= 2*M+3:=by
  rw [fF,Int.card_Icc]
  have he: ⌊x⌋+(M:ℤ)+1+1-(⌊x⌋-(M:ℤ)-1) = ((2*M+3:ℕ):ℤ) :=by push_cast; ring
  rw [he,Int.toNat_natCast]
end PkT
namespace PkT
def jB (K: ℝ→ ℝ→ ℝ) (P: ℕ) (h: ℤ) (n: ℕ) (t: ℝ) : ℝ:=
  ∑' k: ℤ,K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P)
def sA (K: ℝ→ ℝ→ ℝ) (P: ℕ) (h: ℤ) (n: ℕ) (t: ℝ) : ℝ:=
  ∑' k: ℤ,K t ((n:ℝ)*t-h-k*P)
lemma uZ {P M n: ℕ} {h k: ℤ} {t: ℝ}
    (hP: 0 < P) (hy: |(n:ℝ)*t-h-k*P| ≤ M) :
    k ∈ fF (((n:ℝ)*t-h)/P) M:=by
  have hP' : (0:ℝ) < P:=by exact_mod_cast hP
  have hP1: (1:ℝ) ≤ P:=by exact_mod_cast hP
  apply qL
  rw [show ((n:ℝ)*t-h)/P-k= ((n:ℝ)*t-h-k*P)/P by field_simp,
    Qbm,QaB hP']
  apply (QbX hP').mpr
  exact hy.trans (by nlinarith [QbC (α:= ℝ) M])
lemma kT {K: ℝ→ ℝ→ ℝ} {C: ℝ≥0} {P M n: ℕ} {h: ℤ}
    (hK: ∀ y,Qcd C (fun s=>K s y))
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0)
    (hP: 0 < P) (hn: 0 < n) (t: ℝ) :
    |jB K P h n t-sA K P h n t| ≤
      (2*(M:ℝ)+3)*C*M/n:=by
  classical
  have hn' : (0:ℝ) < n:=by exact_mod_cast hn
  let S:=fF (((n:ℝ)*t-h)/P) M
  have hc (k: ℤ) (hk: k ∉ S) : (M:ℝ) < |(n:ℝ)*t-h-k*P| :=by
    by_contra hh
    exact hk (uZ hP (not_lt.mp hh))
  have hs: jB K P h n t=
      ∑ k ∈ S,K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) :=
    QdH (fun k hk=>hKy _ _ (hc k hk))
  have hf: sA K P h n t=
      ∑ k ∈ S,K t ((n:ℝ)*t-h-k*P) :=
    QdH (fun k hk=>hKy _ _ (hc k hk))
  rw [hs,hf,← Qdn]
  calc
    _≤ ∑ k ∈ S, |K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P)-
      K t ((n:ℝ)*t-h-k*P)| :=Qez _ _
    _≤ ∑ _k ∈ S, (C:ℝ)*M/n:=by
      apply QdI
      intro k _hk
      by_cases hk: |(n:ℝ)*t-h-k*P| ≤ M
      · have hd: |((h:ℝ)+(k:ℝ)*P)/(n:ℝ)-t| ≤ (M:ℝ)/n:=by
          rw [show ((h:ℝ)+(k:ℝ)*P)/(n:ℝ)-t= -((n:ℝ)*t-h-k*P)/n by field_simp; ring,
            Qbm,abs_neg,QaB hn']
          exact Qdc hk hn'.le
        calc
          _≤ (C:ℝ)*|((h:ℝ)+(k:ℝ)*P)/n-t| :=by
            simpa only [Real.dist_eq] using (hK ((n:ℝ)*t-h-k*P)).dist_le_mul (((h:ℝ)+(k:ℝ)*P)/n) t
          _≤ (C:ℝ)*((M:ℝ)/n) :=Qaw hd C.coe_nonneg
          _= _:=by ring
      · rw [hKy _ _ (Qcq hk),hKy _ _ (Qcq hk),Qcu,Qck]
        positivity
    _= _:=by rw [QdW,nsmul_eq_mul,eZ]; push_cast; ring
lemma kF {K: ℝ→ ℝ→ ℝ} {A t: ℝ}
    (hKs: ∀ s y,A < |s| → K s y= 0) (ht: A < |t|) (P n: ℕ) (h: ℤ) :
    sA K P h n t= 0:=by
  unfold sA
  simp only [hKs _ _ ht,tsum_zero]
lemma cJ {K: ℝ→ ℝ→ ℝ} {A t: ℝ} {M n: ℕ}
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0)
    (hn: 0 < n) (ht: A+M < |t|) (P: ℕ) (h: ℤ) :
    jB K P h n t= 0:=by
  have hn' : (0:ℝ) < n:=by exact_mod_cast hn
  have hn1: (1:ℝ) ≤ n:=by exact_mod_cast hn
  unfold jB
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
      _≤ _:=by simpa only [Qbm,QaB hn'] using (Qde (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) (((n:ℝ)*t-h-k*P)/(n:ℝ)))
  have hdiv: |(n:ℝ)*t-h-k*P|/(n:ℝ) ≤ (M:ℝ) :=by
    apply (QbX hn').mpr
    exact hk.trans (by nlinarith)
  linarith [not_lt.mp hs]
end PkT
namespace PkT
private lemma xT {P: ℕ} (hP: 0 < P) (h k: ℤ) :
    |(k:ℝ)| ≤ |(h:ℝ)+k*P|+|(h:ℝ)| :=by
  have hP1: (1:ℝ) ≤ P:=by exact_mod_cast hP
  calc
    _≤ |(k:ℝ)| * P:=by nlinarith [QaF (k:ℝ)]
    _= |(h:ℝ)+k*P-h| :=by rw [show (h:ℝ)+k*P-h= k*P by ring,QaS,QaA (show (0:ℝ) ≤ P from QbC P)]
    _≤ _:=abs_sub _ _
lemma pO {K: ℝ→ ℝ→ ℝ} {A: ℝ} {n P: ℕ} (h: ℤ)
    (hK: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0) (hn: 0 < n) (hP: 0 < P) :
    Qac (jB K P h n) :=by
  classical
  have hn' : (0:ℝ) < n:=by exact_mod_cast hn
  obtain ⟨B,hB⟩ :=QcK ((n:ℝ)*A+|(h:ℝ)|)
  let S:=fF 0 B
  have he (t: ℝ) : jB K P h n t=
      ∑ k ∈ S,K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) :=by
    apply QdH
    intro k hk
    apply hKs
    by_contra hh
    have ha: |(h:ℝ)+k*P| ≤ (n:ℝ)*A:=by
      have hh' : |(h:ℝ)+k*P|/(n:ℝ) ≤ A:=by simpa only [Qbm,QaB hn'] using not_lt.mp hh
      have:=(QbX hn').mp hh'
      nlinarith
    have hk' : |(k:ℝ)| < B:=Qbc (xT hP h k) (by linarith)
    exact hk (qL (by simpa only [Qcz,abs_neg] using hk'.le))
  rw [show jB K P h n= fun t=>
      ∑ k ∈ S,K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) from funext he]
  apply Qbw
  intro k _
  exact hK.comp (show Qac (fun t: ℝ=>(((h:ℝ)+(k:ℝ)*P)/(n:ℝ), (n:ℝ)*t-h-k*P)) by fun_prop)
lemma dJ {K: ℝ→ ℝ→ ℝ} {A: ℝ} {M n P: ℕ} (h: ℤ)
    (hK: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0) (hP: 0 < P) :
    Qac (sA K P h n) :=by
  classical
  obtain ⟨B,hB⟩ :=QcK ((n:ℝ)*A+M+|(h:ℝ)|)
  let S:=fF 0 B
  have he (t: ℝ) : sA K P h n t=
      ∑ k ∈ S,K t ((n:ℝ)*t-h-k*P) :=by
    apply QdH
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
          rw [QaS,QaA (QbC n)]
          exact Qbr (Qaw (not_lt.mp hs) (QbC n)) (not_lt.mp hh)
    have hk' : |(k:ℝ)| < B:=Qbc (xT hP h k) (by linarith)
    exact hk (qL (by simpa only [Qcz,abs_neg] using hk'.le))
  rw [show sA K P h n= fun t=> ∑ k ∈ S,K t ((n:ℝ)*t-h-k*P) from funext he]
  apply Qbw
  intro k _
  exact hK.comp (show Qac (fun t: ℝ=>(t, (n:ℝ)*t-h-k*P)) by fun_prop)
lemma gL {K: ℝ→ ℝ→ ℝ} {A: ℝ} {M n P: ℕ} (h: ℤ)
    (hK: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0) (hn: 0 < n) (hP: 0 < P) :
    Integrable (fun t=> |jB K P h n t-sA K P h n t|) :=by
  apply ((pO h hK hKs hn hP).sub
    (dJ h hK hKs hKy hP)).abs.integrable_of_hasCompactSupport
  apply QcA (K:=Icc (-(A+M)) (A+M)) isCompact_Icc
  intro t ht
  have hab: A+M < |t| :=Qcq (by simpa only [Qby,mem_Icc,not_and_or] using ht)
  have htA: A < |t| :=Qbc (le_add_of_nonneg_right (QbC M)) hab
  change |jB K P h n t-sA K P h n t| = 0
  rw [cJ hKs hKy hn hab,kF hKs htA,Qcu,Qck]
lemma eM {K: ℝ→ ℝ→ ℝ} {C: ℝ≥0} {A: ℝ} {M n P: ℕ} (h: ℤ)
    (hA: 0≤ A) (hK: ∀ y,Qcd C (fun s=>K s y))
    (hCont: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0)
    (hn: 0 < n) (hP: 0 < P) :
    (∫ t, |jB K P h n t-sA K P h n t|) ≤
      (2*(A+M))*((2*(M:ℝ)+3)*C*M/n) :=by
  let B:=A+M
  have hB: 0≤ B:=by dsimp [B]; positivity
  have hi:=gL h hCont hKs hKy hn hP
  have hs: QaO (fun t=> |jB K P h n t-sA K P h n t|) ⊆ Icc (-B) B:=by
    intro t ht
    by_contra hh
    have hab: B < |t| :=Qcq (by simpa only [Qby,mem_Icc,not_and_or] using hh)
    have htA: A < |t| :=Qbc (by dsimp [B]; exact le_add_of_nonneg_right (QbC M)) hab
    exact ht (by dsimp only; rw [cJ hKs hKy hn hab,
      kF hKs htA,Qcu,Qck])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (-B) B)
    (f:=fun t=> |jB K P h n t-sA K P h n t|) (fun x hx=>by
      by_contra he
      exact hx (hs he))]
  calc
    _≤ ∫ _ in Icc (-B) B, (2*(M:ℝ)+3)*C*M/n:=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) QcN
        (fun t _=>kT hK hKy hP hn t)
    _= _:=by
      rw [setIntegral_const,QeA (by linarith: -B≤ B)]
      simp only [QaC]
      dsimp [B]
      ring
lemma zM {K: ℝ→ ℝ→ ℝ} {C: ℝ≥0} {A: ℝ} {M P: ℕ} (h: ℤ)
    (hA: 0≤ A) (hK: ∀ y,Qcd C (fun s=>K s y))
    (hCont: Qac (fun p: ℝ × ℝ=>K p.1 p.2))
    (hKs: ∀ s y,A < |s| → K s y= 0)
    (hKy: ∀ s y, (M:ℝ) < |y| → K s y= 0) (hP: 0 < P) :
    Tendsto (fun n: ℕ=> ∫ t, |jB K P h n t-sA K P h n t|) atTop (𝓝 0) :=by
  apply squeeze_zero' (Eventually.of_forall (fun _=>integral_nonneg (fun _=>QaF _)))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact eM h hA hK hCont hKs hKy hn hP
  · simpa only [mul_zero] using (tendsto_const_nhds.mul
      (tendsto_const_div_atTop_nhds_zero_nat ((2*(M:ℝ)+3)*C*M)))
end PkT
namespace PkT
lemma fU {F: ℝ × ℝ→ ℝ} {L β A D ε: ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hL: 0 < L) (hA: 0≤ A) (hD: 0≤ D) (hε: 0 < ε)
    (hz: ∀ s a, |s| < ε→ F (s,a) = 0)
    (hFs: ∀ s a,A < |s| → F (s,a) = 0)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0)
    {P: ℕ} (hP: 0 < P) (h: ℤ) :
    Tendsto (fun n: ℕ=> ∫ t,
      |jB (oB F L β) P h n t -
        sA (oB F L β) P h n t|) atTop (𝓝 0) :=by
  have hSm:=zH (L:=L) (β:=β) hF hε hz
  have hCp:=iP (β:=β) hL hA hD hFs hFa
  obtain ⟨C,hC⟩ :=oO hSm hCp
  obtain ⟨M,hM⟩ :=QdE (A*(L*D+|β|))
  apply zM h hA hC hSm.continuous
    (fun s y hs=>nD hFs hs) (M:=M) _ hP
  intro s y hy
  exact tE hL hA hD hFs hFa (Qbc hM hy)
def xB (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × ℝ→ ℝ) : ℝ→ ℝ→ ℝ:=
  oB (fun p=>bC I J F (p.2,p.1)) 1 0
lemma qG (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × ℝ→ ℝ) (s y: ℝ) :
    xB I J F s y= |s|⁻¹*bC I J F (y/s,s) :=by
  simp [xB,oB]
lemma vN {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hc: Qak F)
    (hs: Qam F ⊆ I ×ˢ univ) {ε: ℝ} (hε: 0 < ε)
    (hz: ∀ a s, |s| < ε→ F (a,s) = 0) {P: ℕ} (hP: 0 < P) (h: ℤ) :
    Tendsto (fun n: ℕ=> ∫ t,
      |jB (xB I J F) P h n t-
        sA (xB I J F) P h n t|) atTop (𝓝 0) :=by
  have hSm:=iK hJ hIo hinj hd hF hc hs
  obtain ⟨D,A,hD,hA,hx,ha⟩ :=uQ (I:=I) hJ.continuous hc
  apply fU (hSm.comp (contDiff_snd.prodMk Qbh)) (by norm_num) hA hD hε _
    (fun s a hs=>ha a s hs) (fun s a hs=>hx a s hs) hP h
  intro s a hs
  change bC I J F (a,s) = 0
  simp [bC,hz _ _ hs]
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma jP (I: Set ℝ) (J: ℝ→ ℝ)
    (F: ℝ × ℝ→ ℝ) {n: ℝ} (hn: n ≠ 0) (j t: ℝ) :
    mA I J (invFunOn J I) (Qad J)
      (fun a=>n⁻¹*F (a,j/n)) n j t=
      xB I J F (j/n) (n*t-j) :=by
  classical
  rw [qG]
  unfold mA sB kA bC
  by_cases hy: (n*t-j)/(j/n) ∈ J '' I
  · simp only [hy, ↓reduceIte,if_true,indicator_of_mem, ← mul_assoc,mul_inv_cancel₀ hn,QaX]
  · simp [hy]
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma fM
    (I: Set ℝ) (J: ℝ→ ℝ) (F: ℝ × ℝ→ ℝ)
    {n: ℕ} (hn: 0 < n) (P: ℕ) (h: ℤ) (S: Finset ℤ)
    (hS: ∀ k ∉ S, ∀ a,F (a,((h+k*(P:ℤ):ℤ):ℝ)/n) = 0) (t: ℝ) :
    (∑ k ∈ S,mA I J (invFunOn J I) (Qad J)
      (fun a=>(n:ℝ)⁻¹*F (a,((h+k*(P:ℤ):ℤ):ℝ)/n)) n ((h+k*(P:ℤ):ℤ):ℝ) t) =
      jB (xB I J F) P h n t:=by
  have hn' : (n:ℝ) ≠ 0:=by exact_mod_cast hn.ne'
  simp_rw [jP I J F hn']
  unfold jB
  have he (k: ℤ) : (n:ℝ)*t-((h+k*(P:ℤ):ℤ):ℝ) = (n:ℝ)*t-h-k*P:=by push_cast; ring
  simp_rw [he,Int.cast_add,Int.cast_mul,QcW]
  symm
  apply QdH
  intro k hk
  rw [qG]
  have hz (a: ℝ) : F (a,((h:ℝ)+k*P)/n) = 0:=by
    simpa only [Int.cast_add,Int.cast_mul,QcW] using hS k hk a
  simp [bC,hz]
lemma nX {X: Type*} [Qas X] {μ: Measure X}
    {f g h: X→ ℝ} (hfg: Integrable (fun x=> |f x-g x|) μ)
    (hgh: Integrable (fun x=> |g x-h x|) μ) :
    (∫ x, |f x-h x| ∂μ) ≤ (∫ x, |f x-g x| ∂μ)+(∫ x, |g x-h x| ∂μ) :=by
  calc
    _≤ ∫ x, |f x-g x|+|g x-h x| ∂μ:=integral_mono_of_nonneg
      (Eventually.of_forall (fun _=>QaF _)) (hfg.add hgh)
      (Eventually.of_forall (fun x=>by
        calc
          |f x-h x| = |(f x-g x)+(g x-h x)| :=by congr 1; ring
          _≤ _:=Qde _ _))
    _= _:=integral_add hfg hgh
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma fZ {E: ℤ→ ℝ} (hE: QaH E) (hE0: ∀ j,0≤ E j)
    {P: ℕ} (hP: 0 < P) (h: ℤ) (S: Finset ℤ) :
    (∑ k ∈ S,E (h+k*(P:ℤ))) ≤ ∑' j: ℤ,E j:=by
  have hinj: Injective (fun k: ℤ=>h+k*(P:ℤ)) :=by
    intro k l he
    exact mul_right_cancel₀ (show (P:ℤ) ≠ 0 by exact_mod_cast hP.ne')
      (add_left_cancel he)
  rw [← Finset.sum_image (fun k _ l _ he=>hinj he)]
  exact Summable.sum_le_tsum _ (fun j _=>hE0 j) hE
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma uE {Ω: Type*} {C I: Set ℝ}
    {J: ℝ→ ℝ} {A: Ω→ ℝ→ ℂ}
    (hIC: I ⊆ C) (hi: InjOn J C) (hs: ∀ a,support (A a) ⊆ I) :
    (fun p: ℝ × Ω=>cA C J (A p.2) p.1) =
      oC I J (fun p: ℝ × Ω=> ‖A p.2 p.1‖^2) :=by
  have he (C: Set ℝ) :
      (fun p: ℝ × Ω=>cA C J (A p.2) p.1) =
      oC C J (fun p: ℝ × Ω=> ‖A p.2 p.1‖^2) :=by
    funext p
    simp only [cA,kA,oC]
    split_ifs with h <;> simp [h]
  rw [he]
  apply vK hIC hi
  intro p hp
  refine ⟨hs p.2 ?_,mem_univ _⟩
  intro hz
  apply hp
  simp [hz]
lemma rD {J: ℝ→ ℝ}
    {A: Qaa→ ℝ→ ℂ} {l u R: ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hA: Qac A.uncurry) (hs: ∀ a,support (A a) ⊆ Icc l u)
    (hR: 0 < R) (hi: InjOn J (Icc (l-R) (u+R)))
    (hd: ∀ x ∈ Ioo (l-R) (u+R),Qad J x ≠ 0) :
    Qac (fun p: ℝ × Qaa=>cA (Icc (l-R) (u+R)) J (A p.2) p.1) ∧
    Qak (fun p: ℝ × Qaa=>cA (Icc (l-R) (u+R)) J (A p.2) p.1) :=by
  let F: ℝ × Qaa→ ℝ:=fun p=> ‖A p.2 p.1‖^2
  have hF: Qac F:=(hA.comp (continuous_snd.prodMk Qaz)).norm.pow 2
  have hFs: support F ⊆ Icc l u ×ˢ (univ: Set Qaa) :=by
    intro p hp
    refine ⟨hs p.2 ?_,mem_univ _⟩
    intro hz
    exact hp (by simp [F,show A p.2 p.1= 0 from hz])
  have hFt: Qam F ⊆ Icc l u ×ˢ (univ: Set Qaa) :=
    Qcp hFs (isClosed_Icc.prod isClosed_univ)
  have hc: Qak F:=
    (isCompact_Icc.prod QbP).of_isClosed_subset (Qcc F) hFt
  have hsub: Icc l u ⊆ Ioo (l-R) (u+R) :=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [uE Ioo_subset_Icc_self hi (fun a=>(hs a).trans hsub)]
  exact ⟨rM hJ Qbg (hi.mono Ioo_subset_Icc_self) hd hF hc
    (fun p hp=> ⟨hsub (hFt hp).1,mem_univ _⟩),fP hJ.continuous hc⟩
lemma fR {C I: Set ℝ} {J: ℝ→ ℝ} {B: ℝ × ℝ→ ℂ}
    (hIC: I ⊆ C) (hi: InjOn J C)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hB: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) B) (hc: Qak B)
    (hs: Qam B ⊆ I ×ˢ univ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>cA C J (fun x=>B (x,p.2)) p.1) ∧
    Qak (fun p: ℝ × ℝ=>cA C J (fun x=>B (x,p.2)) p.1) :=by
  let F: ℝ × ℝ→ ℝ:=fun p=> ‖B p‖^2
  have hFt: Qam F ⊆ Qam B:=by
    apply closure_mono
    intro p hp hz
    exact hp (by simp [F,show B p= 0 from hz])
  have hFc: Qak F:=hc.of_isClosed_subset (Qcc F) hFt
  have hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F:=hB.norm_sq (𝕜:= ℂ)
  have hA (a: ℝ) : support (fun x=>B (x,a)) ⊆ I:=by
    intro x hx
    exact (hs (Qau B hx)).1
  have he:=uE (A:=fun a x=>B (x,a)) hIC hi hA
  rw [he]
  change Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (bC I J F) ∧
    Qak (bC I J F)
  exact ⟨iK hJ hIo (hi.mono hIC) hd hF hFc (hFt.trans hs),
    gP hJ.continuous hFc⟩
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma qO {χ: ℝ→ Qaa→ ℝ}
    (hc: Qak χ.uncurry) (hz: ∀ a,χ 0 a= 0)
    {n P: ℕ} (hn: 0 < n) (hP: 0 < P) (h: ℤ) :
    ∃ S: Finset ℤ, (∀ k ∈ S,h+k*(P:ℤ) ≠ 0) ∧
      ∀ k ∉ S, ∀ a,χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a= 0:=by
  classical
  obtain ⟨T,hT⟩ :=iI hc hn 0
  have hinj: Injective (fun k: ℤ=>h+k*(P:ℤ)) :=by
    intro k l he
    exact mul_right_cancel₀ (show (P:ℤ) ≠ 0 by exact_mod_cast hP.ne') (add_left_cancel he)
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
noncomputable def yA (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (c: ℕ→ ℤ→ Qaa→ ℂ) (n: ℕ) (j: ℤ) (a: Qaa) : ℝ:=
  ψ a^2*χ ((j:ℝ)/n) a^2*‖c n j a‖^2
lemma lF {ψ: Qaa→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {c: ℕ→ ℤ→ Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry) (hc: ∀ n j,Qac (c n j))
    (n: ℕ) (j: ℤ) :
    Integrable (yA ψ χ c n j) Qaf:=by
  apply Continuous.integrable_of_hasCompactSupport _ (Qao _)
  exact ((hψ.pow 2).mul ((hχ.comp (continuous_const.prodMk QaI)).pow 2)).mul
    ((hc n j).norm.pow 2)
lemma lT {ψ: Qaa→ ℝ}
    {χ W: ℝ→ Qaa→ ℝ} {c: ℕ→ ℤ→ Qaa→ ℂ}
    (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1) (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (hχW: ∀ s a,W s a ≠ 0→ χ s a= 1)
    (hW: Qac W.uncurry) (hc: ∀ n j,Qac (c n j))
    (n: ℕ) (j: ℤ) :
    (∫ a, |yA ψ χ c n j a-ψ a^2*((n:ℝ)⁻¹*W ((j:ℝ)/n) a)|
      ∂Qaf) ≤
    ∫ a, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂Qaf:=by
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>QaF _))
  · exact ((((hc n j).norm.pow 2).sub (continuous_const.mul
      (hW.comp (continuous_const.prodMk QaI)))).abs).integrable_of_hasCompactSupport
      (Qao _)
  · filter_upwards [] with a
    exact mX (Qaq _) (hχ _ a)
      (fun hh=>hχW _ a (fun hw=>hh (by rw [hw,mul_zero]))) (hψ a)
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma aC {V: ℝ→ ℝ} {m: ℤ} {l u R: ℝ}
    (hm: m ≠ 0) (hR: 0 < R)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hd: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x) :
    InjOn (fun x=>(m:ℝ)*V x) (Icc (l-R) (u+R)) ∧
      ∀ x ∈ Ioo (l-R) (u+R),Qad (fun x=>(m:ℝ)*V x) x ≠ 0:=by
  have hsub: Icc (l-R) (u+R) ⊆ Icc (l-2*R) (u+2*R) :=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hi: InjOn V (Icc (l-R) (u+R)) :=
    (QdC (Qcl _ _) hV.continuous.continuousOn
      (fun x hx=>hd x (hsub (QbZ hx)))).injOn
  have hm' : (m:ℝ) ≠ 0:=by exact_mod_cast hm
  refine ⟨?_,?_⟩
  · intro x hx y hy he
    exact hi hx hy (mul_left_cancel₀ hm' he)
  · intro x hx
    rw [Qdk _ (hV.differentiable (by simp) x)]
    exact Qcx hm' (hd x (hsub (Ioo_subset_Icc_self hx))).ne'
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma kP (C: Set ℝ) (J: ℝ→ ℝ) (A: ℝ→ ℂ) (c: ℂ) (s: ℝ) :
    cA C J (fun x=>c*A x) s= ‖c‖^2*cA C J A s:=by
  classical
  unfold cA kA
  simp only [QeB]
  split_ifs <;> simp [QbL,mul_div_assoc]
noncomputable def eB (C: Set ℝ) (J: ℝ→ ℝ)
    (A: ℝ × ℝ→ ℂ) (ψ: ℝ→ ℝ) (p: ℝ × ℝ) : ℝ:=
  ψ p.1^2*cA C J (fun x=>A (x,p.1)) p.2
lemma yV {C: Set ℝ} {J: ℝ→ ℝ}
    {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ} :
    eB C J A ψ= fun p: ℝ × ℝ=>
      cA C J (fun x=>(ψ p.1: ℂ)*A (x,p.1)) p.2:=by
  funext p
  rw [kP]
  simp [eB,QbK,Qar,sq_abs]
lemma aV {K: Set ℝ} {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ}
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) A)
    (hKA: ∀ p,A p ≠ 0→ p.1 ∈ K) (hK: QaN K)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ) (hcψ: Qak ψ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>(ψ p.2: ℂ)*A p) ∧
      Qak (fun p: ℝ × ℝ=>(ψ p.2: ℂ)*A p) ∧
      Qam (fun p: ℝ × ℝ=>(ψ p.2: ℂ)*A p) ⊆ K ×ˢ Qam ψ:=by
  let B: ℝ × ℝ→ ℂ:=fun p=>(ψ p.2: ℂ)*A p
  have hB: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) B:=
    (Complex.ofRealCLM.contDiff.comp (hψ.comp Qcj)).mul hA
  have hsB: Qam B ⊆ K ×ˢ Qam ψ:=by
    apply Qcp _ (hK.isClosed.prod (Qcc ψ))
    intro p hp
    have ha: A p ≠ 0:=fun hz=>hp (by simp [B,hz])
    have hψn: ψ p.2 ≠ 0:=fun hz=>hp (by simp [B,hz])
    exact ⟨hKA p ha,Qau ψ hψn⟩
  have hcB: Qak B:=
    (hK.prod hcψ).of_isClosed_subset (Qcc B) hsB
  exact ⟨hB,hcB,hsB⟩
lemma gR {C I K: Set ℝ} {J: ℝ→ ℝ}
    {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ}
    (hIC: I ⊆ C) (hi: InjOn J C)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) A)
    (hKA: ∀ p,A p ≠ 0→ p.1 ∈ K) (hK: QaN K) (hKI: K ⊆ I)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ) (hcψ: Qak ψ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (eB C J A ψ) ∧
      Qak (eB C J A ψ) :=by
  let B: ℝ × ℝ→ ℂ:=fun p=>(ψ p.2: ℂ)*A p
  obtain ⟨hB,hcB,hsB⟩ :=aV hA hKA hK hψ hcψ
  have hsBI: Qam B ⊆ I ×ˢ univ:=fun p hp=> ⟨hKI (hsB hp).1,mem_univ _⟩
  have h:=fR (C:=C) (I:=I) (J:=J) (B:=B)
    hIC hi hJ hIo hd hB hcB hsBI
  let G: ℝ × ℝ→ ℝ:=fun p=>cA C J (fun x=>B (x,p.2)) p.1
  have hswap: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Qcr: ℝ × ℝ→ ℝ × ℝ) :=
    contDiff_snd.prodMk Qbh
  have hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (G ∘ Qcr) :=h.1.comp hswap
  have hc: Qak (G ∘ Qcr) :=
    h.2.comp_homeomorph (QdX ℝ ℝ)
  have he: eB C J A ψ= G ∘ Qcr:=yV
  rw [he]
  exact ⟨hs,hc⟩
lemma bI {C K: Set ℝ} {J: ℝ→ ℝ} {A: ℝ→ ℂ}
    (hA: support A ⊆ K) : support (cA C J A) ⊆ J '' K:=by
  classical
  intro s hs
  have hsC: s ∈ J '' C:=by
    by_contra hn
    exact hs (by simp [cA,kA,hn])
  have hp:=invFunOn_pos hsC
  refine ⟨invFunOn J C s,hA ?_,hp.2⟩
  intro hz
  exact hs (by simp [cA,kA,hsC,show A (invFunOn J C s) = 0 from hz])
lemma cG {C K: Set ℝ} {J: ℝ→ ℝ}
    {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ}
    (hJ: Qac J) (hK: QaN K) (hKA: ∀ p,A p ≠ 0→ p.1 ∈ K) :
    Qam (eB C J A ψ) ⊆ Qam ψ ×ˢ (J '' K) :=by
  apply Qcp _ ((Qcc ψ).prod (hK.image hJ).isClosed)
  intro p hp
  have hψn: ψ p.1 ≠ 0:=fun hz=>hp (by simp [eB,hz])
  have hWn: cA C J (fun x=>A (x,p.1)) p.2 ≠ 0:=
    fun hz=>hp (by simp [eB,hz])
  exact ⟨Qau ψ hψn,
    bI (fun x hx=>hKA (x,p.1) hx) hWn⟩
lemma gM {C K: Set ℝ} {J: ℝ→ ℝ}
    {A: ℝ × ℝ→ ℂ} {ψ: ℝ→ ℝ}
    (hJ: Qac J) (hK: QaN K) (hKA: ∀ p,A p ≠ 0→ p.1 ∈ K)
    (h0: 0 ∉ J '' K) :
    ∃ ε > 0, ∀ a s, |s| < ε→ eB C J A ψ (a,s) = 0:=by
  obtain ⟨ε,hε,hball⟩ :=Metric.mem_nhds_iff.mp ((hK.image hJ).isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨ε,hε,?_⟩
  intro a s hs
  by_contra hh
  have hh' :=cG hJ hK hKA (Qau _ hh)
  exact hball (by simpa [Metric.mem_ball,Real.dist_eq] using hs) hh'.2
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma wN {χ: ℝ→ Qaa→ ℝ}
    (hc: Qak χ.uncurry) (hz: ∀ a,χ 0 a= 0)
    {P: ℕ} (hP: 0 < P) (h: ℤ) :
    ∃ S: ℕ→ Finset ℤ,
      (∀ n,0 < n→ ∀ k ∈ S n,h+k*(P:ℤ) ≠ 0) ∧
      ∀ n,0 < n→ ∀ k ∉ S n, ∀ a,χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a= 0:=by
  classical
  have hs (n: ℕ) : ∃ S: Finset ℤ,
      (0 < n→ ∀ k ∈ S,h+k*(P:ℤ) ≠ 0) ∧
      (0 < n→ ∀ k ∉ S, ∀ a,χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a= 0) :=by
    by_cases hn: 0 < n
    · obtain ⟨S,hS,hT⟩ :=qO hc hz hn hP h
      exact ⟨S,fun _=>hS,fun _=>hT⟩
    · exact ⟨∅,fun hh=>(hn hh).elim,fun hh=>(hn hh).elim⟩
  choose S hN hT using hs
  exact ⟨S,hN,hT⟩
lemma rG
    {V: ℝ→ ℝ} {m: ℤ} {l u R: ℝ} {A₀: Qaa→ ℝ→ ℂ} {ψ₀: ℝ→ ℝ}
    (hm: m ≠ 0) (hR: 0 < R)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hdV: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (hAr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1))
    (hsupp: ∀ a,support (A₀ a) ⊆ Icc l u)
    (hψ₀: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hcψ₀: Qak ψ₀)
    (h0: 0 ∉ (fun x=>(m:ℝ)*V x) '' Icc l u) :
    let F:=eB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1) ψ₀
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F∧ Qak F∧
      ∃ ε > 0, ∀ a s, |s| < ε→ F (a,s) = 0:=by
  dsimp only
  have hb:=aC hm hR hV hdV
  have hKI: Icc l u ⊆ Ioo (l-R) (u+R) :=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hKA: ∀ p: ℝ × ℝ,A₀ (p.2: Qaa) p.1 ≠ 0→ p.1 ∈ Icc l u:=
    fun p hp=>hsupp _ hp
  have h:=gR Ioo_subset_Icc_self hb.1 (contDiff_const.mul hV)
    Qbg hb.2 hAr hKA isCompact_Icc hKI hψ₀ hcψ₀
  exact ⟨h.1,h.2,gM
    (continuous_const.mul hV.continuous) isCompact_Icc hKA h0⟩
end PkT
noncomputable section
open MeasureTheory Set Function
open scoped Topology ENNReal
namespace PkT
def gD (q: ℝ→ ℝ) (x: ℝ) : ℝ:= ∑' k: ℤ,q (x+k)
def dA (q: ℝ→ ℝ) : Qaa→ ℝ:=
  AddCircle.liftIoc 1 0 (gD q)
lemma xK {q: ℝ→ ℝ} (hq: Qai q) :
    Qai (gD q) :=by
  exact Measurable.tsum (fun k=>hq.comp (measurable_id.add_const (k:ℝ)))
lemma dG {q: ℝ→ ℝ} (hq: Qai q) :
    Qai (dA q) :=by
  exact ((xK hq).comp measurable_subtype_coe).comp
    (QdY 1 0).measurable
lemma gF {q: ℝ→ ℝ} {x: ℝ} (hx: x ∈ Ioc 0 1) :
    dA q (x: Qaa) = gD q x:=by
  exact AddCircle.liftIoc_coe_apply (by simpa using hx)
private def lP: ℤ ≃ AddSubgroup.zmultiples (1:ℝ) :=
  Equiv.ofInjective (fun n: ℤ=>n • (1:ℝ)) (zsmul_left_strictMono (by norm_num: 0 < (1:ℝ))).injective
lemma bV (q: ℝ→ ℝ) (hq: Integrable q) :
    (∫ x,q x) = ∑' k: ℤ, ∫ x in Ioc (0:ℝ) 1,q (x+k) :=by
  have h:=(isAddFundamentalDomain_Ioc (by norm_num: (0:ℝ)<1) 0).integral_eq_tsum'' q hq
  rw [← lP.tsum_eq] at h
  have he (k: ℤ) (x: ℝ) : lP k +ᵥ x= x+(k:ℝ) :=by
    change (k • (1:ℝ))+x= x+(k:ℝ)
    simp [QbU]
  simpa only [he,QaY] using h
lemma yK (q: ℝ→ ℝ≥0∞) :
    (∫⁻ x,q x) = ∑' k: ℤ, ∫⁻ x in Ioc (0:ℝ) 1,q (x+k) :=by
  have h:=(isAddFundamentalDomain_Ioc (by norm_num: (0:ℝ)<1) 0).lintegral_eq_tsum'' q
  rw [← lP.tsum_eq] at h
  have he (k: ℤ) (x: ℝ) : lP k +ᵥ x= x+(k:ℝ) :=by
    change (k • (1:ℝ))+x= x+(k:ℝ)
    simp [QbU]
  simpa only [he,QaY] using h
lemma bS {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    IntegrableOn (gD q) (Ioc 0 1) :=by
  refine ⟨(xK hm).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ x in Ioc (0:ℝ) 1, ‖gD q x‖ₑ) ≤
        ∫⁻ x in Ioc (0:ℝ) 1, ∑' k: ℤ, ‖q (x+k)‖ₑ:=
      lintegral_mono (fun x=>enorm_tsum_le_tsum_enorm)
    _= ∑' k: ℤ, ∫⁻ x in Ioc (0:ℝ) 1, ‖q (x+k)‖ₑ:=
      lintegral_tsum (fun k=>(hm.comp (measurable_id.add_const (k:ℝ))).enorm.aemeasurable)
    _= ∫⁻ x, ‖q x‖ₑ:=(yK (fun x=> ‖q x‖ₑ)).symm
    _ < ∞ :=hq.hasFiniteIntegral
lemma zV {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    (∫ x in Ioc (0:ℝ) 1,gD q x) = ∫ x,q x:=by
  change (∫ x in Ioc (0:ℝ) 1, ∑' k: ℤ,q (x+k)) = ∫ x,q x
  rw [integral_tsum]
  · exact (bV q hq).symm
  · exact fun k=>(hm.comp (measurable_id.add_const (k:ℝ))).aestronglyMeasurable
  · rw [← yK (fun x=> ‖q x‖ₑ)]
    exact hq.hasFiniteIntegral.ne
lemma wA {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    Integrable (dA q) Qaf:=by
  have hp: MeasurePreserving (fun x: ℝ=>(x:Qaa))
      (volume.restrict (Ioc (0:ℝ) 1)) Qaf:=by
    simpa [QcO] using AddCircle.measurePreserving_mk 1 0
  apply (hp.integrable_comp (dG hm).aestronglyMeasurable).1
  exact (bS hm hq).congr
    (ae_restrict_of_forall_mem QcU (fun x hx=>(gF hx).symm))
lemma mT {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    (∫ a,dA q a ∂Qaf) = ∫ x,q x:=by
  have he:=QdM 1 0 (dA q)
  simp only [QaY,QcO,ENNReal.ofReal_one,
    Qbp] at he
  rw [← he]
  exact (setIntegral_congr_fun QcU (fun x hx=>gF hx)).trans
    (zV hm hq)
lemma cV (x: ℝ) (k: ℤ) : ((x+k: ℝ):Qaa) = (x:Qaa) :=by
  have h: ((k:ℝ):Qaa) = 0:=
    (QdJ 1).2 ⟨k,by simp⟩
  rw [QbV,h,QbW]
lemma cS (q: ℝ→ ℝ) (s: Set Qaa) :
    dA (((fun x: ℝ=>(x:Qaa)) ⁻¹' s).indicator q) =
      s.indicator (dA q) :=by
  classical
  funext a
  let x: ℝ:=(Qdo 1 0 a).1
  have hx: x ∈ Ioc (0:ℝ) 1:=by simpa using (Qdo 1 0 a).2
  have ha: (x:Qaa) = a:=(Qdo 1 0).symm_apply_apply a
  rw [← ha]
  by_cases hs: (x:Qaa) ∈ s
  · simp only [indicator_of_mem hs,gF hx,gD]
    apply tsum_congr
    intro k
    exact indicator_of_mem (by simpa only [mem_preimage,cV] using hs) q
  · simp only [indicator_of_notMem hs,gF hx,gD]
    have hz (k: ℤ) : (((fun x: ℝ=>(x:Qaa)) ⁻¹' s).indicator q) (x+k) = 0:=
      indicator_of_notMem (by simpa only [mem_preimage,cV] using hs) q
    simp only [hz,tsum_zero]
lemma jC {q: ℝ→ ℝ} (hm: Qai q) (hq: Integrable q) :
    ((volume: Measure ℝ).withDensityᵥ q).map (fun x: ℝ=>(x:Qaa)) =
      AddCircle.haarAddCircle.withDensityᵥ (dA q) :=by
  ext s hs
  rw [VectorMeasure.map_apply _ QbF hs,
    withDensityᵥ_apply hq (QbF hs),
    withDensityᵥ_apply (wA hm hq) hs,
    ← integral_indicator (QbF hs),← integral_indicator hs]
  rw [← cS]
  exact (mT (hm.indicator (QbF hs))
    (hq.indicator (QbF hs))).symm
lemma cI {q r: ℝ→ ℝ}
    (hqm: Qai q) (hqi: Integrable q) (hrm: Qai r) (hri: Integrable r) :
    (∫ a, |dA q a-dA r a| ∂Qaf) ≤
      ∫ x, |q x-r x| :=by
  exact wK hqi hri (wA hqm hqi)
    (wA hrm hri) QbF
    (jC hqm hqi) (jC hrm hri)
lemma iR {ι: Type*} {l: Filter ι} {q r: ι→ ℝ→ ℝ}
    (hqm: ∀ᶠ n in l,Qai (q n)) (hqi: ∀ᶠ n in l,Integrable (q n))
    (hrm: ∀ᶠ n in l,Qai (r n)) (hri: ∀ᶠ n in l,Integrable (r n))
    (ht: Filter.Tendsto (fun n=> ∫ x, |q n x-r n x|) l (𝓝 0)) :
    Filter.Tendsto (fun n=> ∫ a, |dA (q n) a-dA (r n) a|
      ∂Qaf) l (𝓝 0) :=by
  apply squeeze_zero' (Qbk (fun _=>integral_nonneg (fun _=>QaF _))) ?_ ht
  filter_upwards [hqm,hqi,hrm,hri] with n hqm hqi hrm hri
  exact cI hqm hqi hrm hri
lemma xW (q: ℝ→ ℝ) (x: ℝ) (j: ℤ) :
    gD q (x+j) = gD q x:=by
  have h:=(Equiv.addLeft j).tsum_eq (fun k: ℤ=>q (x+k))
  change (∑' k: ℤ,q (x+(j:ℝ)+(k:ℝ))) = ∑' k: ℤ,q (x+(k:ℝ))
  rw [← h]
  apply tsum_congr
  intro k
  congr 1
  change x+(j:ℝ)+(k:ℝ) = x+((j+k:ℤ):ℝ)
  simp only [Int.cast_add,add_assoc]
lemma gU (q: ℝ→ ℝ) (x: ℝ) :
    dA q (x:Qaa) = ∑' k: ℤ,q (x+k) :=by
  let y: ℝ:=(Qdo 1 0 (x:Qaa)).1
  have hy: y ∈ Ioc (0:ℝ) 1:=by simpa using (Qdo 1 0 (x:Qaa)).2
  have hxy: (y:Qaa) = (x:Qaa) :=
    (Qdo 1 0).symm_apply_apply (x:Qaa)
  have hz: ((y-x:ℝ):Qaa) = 0:=by rw [Qcf,hxy,Qcu]
  obtain ⟨k,hk⟩ :=(QdJ 1).1 hz
  have he: y= x+(k:ℝ) :=by simpa only [QcM,QaE] using eq_add_of_sub_eq' hk.symm
  rw [← hxy,gF hy,he,xW]
  rfl
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma mF {I: Set ℝ} {J q: ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0) (hq: Qai q) :
    Qai (kA I J (invFunOn J I) (Qad J) q) :=by
  classical
  let S:=J '' I
  let g:=S.piecewise (invFunOn J I) (fun _=>0)
  have hS: Qat S:=nB hJ hIo hd
  have hgi: QbO (invFunOn J I) S:=by
    rintro y ⟨x,hx,rfl⟩
    exact (mD hJ hIo hinj hx
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hx)).continuousAt.continuousWithinAt
  have hg: Qai g:=hgi.measurable_piecewise continuous_const.continuousOn hS.measurableSet
  have he: kA I J (invFunOn J I) (Qad J) q=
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
lemma eJ {q: Qaa→ ℝ} (hq: Qai q) (o: ℝ) :
    Qai (pA o q) :=
  (hq.comp QbF).indicator QcU
lemma qF {I: Set ℝ} {J q: ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0) (hq: Qai q) (n j: ℝ) :
    Qai (mA I J (invFunOn J I) (Qad J) q n j) :=by
  have hm:=mF hJ hIo hinj hd (hq.const_mul n)
  unfold mA sB
  exact (hm.comp ((measurable_const.mul measurable_id).sub_const j |>.div_const (j/n))).const_mul |j/n|⁻¹
lemma sG {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hc: Qak F)
    (hs: Qam F ⊆ I ×ˢ univ) {ε: ℝ} (hε: 0 < ε)
    (hz: ∀ a s, |s| < ε→ F (a,s) = 0) :
    Qac (xB I J F).uncurry∧
      ∃ A > 0, ∃ M: ℕ,
        (∀ s y,A < |s| → xB I J F s y= 0) ∧
        ∀ s y, (M:ℝ) < |y| → xB I J F s y= 0:=by
  have hSm:=iK hJ hIo hinj hd hF hc hs
  obtain ⟨D,A,hD,hA,hx,ha⟩ :=uQ (I:=I) hJ.continuous hc
  have hsmooth:=zH (L:=(1:ℝ)) (β:=(0:ℝ))
    (hSm.comp (contDiff_snd.prodMk Qbh)) hε (show
      ∀ s a, |s| < ε→ bC I J F (a,s) = 0 from fun s a hh=>by
        simp [bC,hz _ _ hh])
  obtain ⟨M,hM⟩ :=QdE (A*((1:ℝ)*D+|(0:ℝ)|))
  refine ⟨hsmooth.continuous,max A 1,lt_max_of_lt_right zero_lt_one,M,?_,?_⟩
  · intro s y hh
    exact nD (fun s a hh=>ha a s hh) (Qbc (QaQ _ _) hh)
  · intro s y hy
    exact tE (by norm_num) hA hD
      (fun s a hh=>ha a s hh) (fun s a hh=>hx a s hh) (Qbc hM hy)
lemma zD {K: ℝ→ ℝ→ ℝ} {A: ℝ} {M n P: ℕ}
    (hK: Qac K.uncurry) (_hA: 0 < A)
    (hs: ∀ s y,A < |s| → K s y= 0)
    (hy: ∀ s y, (M:ℝ) < |y| → K s y= 0)
    ( _hn: 0 < n) (hP: 0 < P) (h: ℤ) :
    Qac (sA K P h n) ∧ Integrable (sA K P h n) :=by
  have hc:=dJ (n:=n) h hK hs hy hP
  refine ⟨hc,hc.integrable_of_hasCompactSupport ?_⟩
  apply QcA (isCompact_Icc (a:= -A) (b:=A))
  intro t ht
  apply kF hs
  by_contra hh
  exact ht ⟨(abs_le.mp (Qdm hh)).1,(abs_le.mp (Qdm hh)).2⟩
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology
lemma pD {J: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {c: ℕ→ ℤ→ Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry) (hc: ∀ n j,Qac (c n j))
    (o: ℝ) {n: ℕ} (hn: 0 < n) {j: ℤ} (hj: j ≠ 0) :
    Qai (mA I J (invFunOn J I) (Qad J)
      (pA o (yA ψ χ c n j)) n j) ∧
    Integrable (mA I J (invFunOn J I) (Qad J)
      (pA o (yA ψ χ c n j)) n j) :=by
  have hq: Qac (yA ψ χ c n j) :=
    ((hψ.pow 2).mul ((hχ.comp (continuous_const.prodMk QaI)).pow 2)).mul
      ((hc n j).norm.pow 2)
  exact ⟨qF hJ hIo hinj hd
      (eJ hq.measurable o) n j,
    yD hIo.measurableSet
      (nB hJ hIo hd).measurableSet
      (fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt) hinj
      (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd
      (vB (lF hψ hχ hc n j) o)
      (by exact_mod_cast hn) (by exact_mod_cast hj)⟩
lemma fN
    {J: ℝ→ ℝ} {I: Set ℝ} {F: ℝ × ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hcF: Qak F)
    (hsF: Qam F ⊆ I ×ˢ univ) {ε: ℝ} (hε: 0 < ε)
    (hz: ∀ a s, |s| < ε→ F (a,s) = 0)
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {c: ℕ→ ℤ→ Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry) (hc: ∀ n j,Qac (c n j))
    (o: ℝ) {P: ℕ} (hP: 0 < P) (h: ℤ) (S: ℕ→ Finset ℤ)
    (hSN: ∀ n,0 < n→ ∀ k ∈ S n,h+k*(P:ℤ) ≠ 0)
    (ht: Tendsto (fun n: ℕ=> ∫ t, |(∑ k ∈ S n,
      mA I J (invFunOn J I) (Qad J)
        (pA o (yA ψ χ c n (h+k*(P:ℤ))))
        n ((h+k*(P:ℤ):ℤ):ℝ) t)-
      sA (xB I J F) P h n t|) atTop (𝓝 0)) :
    Tendsto (fun n: ℕ=> ∫ a, |dA (fun t=> ∑ k ∈ S n,
      mA I J (invFunOn J I) (Qad J)
        (pA o (yA ψ χ c n (h+k*(P:ℤ))))
        n ((h+k*(P:ℤ):ℤ):ℝ) t) a-
      dA (sA (xB I J F) P h n) a|
      ∂Qaf) atTop (𝓝 0) :=by
  obtain ⟨hK,A,hA,M,hsK,hyK⟩ :=sG hJ hIo hinj hd hF hcF hsF hε hz
  have hreg (n: ℕ) (hn: 0 < n) :=zD hK hA hsK hyK hn hP h
  apply iR (ht:=ht)
  · filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
    exact (S n).measurable_fun_sum (fun k hk=>
      (pD hJ hIo hinj hd hψ hχ hc o hn (hSN n hn k hk)).1)
  · filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
    exact integrable_finsetSum _ (fun k hk=>
      (pD hJ hIo hinj hd hψ hχ hc o hn (hSN n hn k hk)).2)
  · filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
    exact (hreg n hn).1.measurable
  · filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
    exact (hreg n hn).2
lemma pI {X Y Z E: Type*} [Qas X] [Qas Y]
    [Qas Z] [AddCommMonoid E] [Qcv E]
    (ν: VectorMeasure X E) {f: X→ Y} {g: Y→ Z} (hf: Qai f) (hg: Qai g) :
    (ν.map f).map g= ν.map (g ∘ f) :=by
  ext s hs
  rw [VectorMeasure.map_apply _ hg hs,VectorMeasure.map_apply _ hf (hg hs),
    VectorMeasure.map_apply _ (hg.comp hf) hs]
  rfl
lemma gQ {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf) (hqm: Qai q₀)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hIo: Qat I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n j: ℝ} (hn: 0 < n) (hjn: j ≠ 0) :
    (AddCircle.haarAddCircle.withDensityᵥ q).map
        (fun a=>(((j+(j/n)*J a)/n: ℝ) : Qaa)) =
      AddCircle.haarAddCircle.withDensityᵥ
        (dA (mA I J₀ (invFunOn J₀ I) (Qad J₀) q₀ n j)) :=by
  have hqi: Integrable q₀:=by
    rw [← dD hq₀ hq₀s]
    exact vB hq o
  have hD: ∀ x ∈ I,QbE J₀ (Qad J₀ x) I x:=
    fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hp:=nO hq hq₀ hq₀s hqs hj hJ.continuous.measurable hJe
    hIo.measurableSet (nB hJ hIo hd).measurableSet hD hinj
    (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hn hjn
  have h:=congrArg (fun ν: VectorMeasure ℝ ℝ=>ν.map (fun t: ℝ=>(t:Qaa))) hp
  have hf: Qai (fun a=>(j+(j/n)*J a)/n) :=
    (measurable_const.add (hj.const_mul _)).div_const n
  have hg: Qai (fun t: ℝ=>(t:Qaa)) :=QbF
  rw [pI _ hf hg] at h
  rw [jC
    (qF hJ hIo hinj hd hqm n j)
    (yD hIo.measurableSet
      (nB hJ hIo hd).measurableSet hD hinj
      (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hqi hn hjn)] at h
  exact h
end PkT
namespace PkT
open Function Set MeasureTheory Filter
open scoped Topology
lemma unfolded_diff_mass {I: Set ℝ} {J g D q w: ℝ→ ℝ} {n j: ℝ}
    (hI: Qbb I) (hJ: ∀ x ∈ I,QbE J (D x) I x)
    (hinj: InjOn J I) (hg: ∀ x ∈ I,g (J x) = x) (hd: ∀ x ∈ I,D x ≠ 0)
    (hn: 0 < n) (hj: j ≠ 0) :
    (∫ t, |mA I J g D q n j t-mA I J g D w n j t|) =
      ∫ x in I, |q x-w x| :=by
  let B:=kA I J g D (fun x=> |q x-w x|)
  have hb: (∫ y,B y) = ∫ x in I, |q x-w x| :=by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=J '' I) (f:=B)
      (fun y hy=>by simp [B,kA,hy]),integral_image_eq_integral_abs_deriv_smul hI hJ hinj]
    apply setIntegral_congr_fun hI
    intro x hx
    dsimp only
    rw [QaC,show B (J x) = _ from tN hg hx]
    field_simp [hd x hx]
  let s:=j/n
  have h (t: ℝ) : |mA I J g D q n j t-mA I J g D w n j t| =
      (|s|⁻¹*n)*B ((n*t-j)/s) :=by
    unfold mA sB B kA
    by_cases hy: (n*t-j)/s ∈ J '' I
    · simp only [s] at hy ⊢
      simp only [indicator_of_mem hy, ← QbJ, ← sub_div,QaS,abs_inv,abs_abs,
        QaB hn,Qbm]
      ring
    · simp only [s] at hy ⊢; simp [hy]
  simp_rw [h]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y=>B ((y-j)/s)),
    integral_sub_right_eq_self (fun y=>B (y/s)),Measure.integral_comp_div,hb]
  simp only [QaC,abs_inv,QaB hn]
  field_simp [s,hj,hn.ne']
lemma iM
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
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀) (hIo: Qat I)
    (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    (hj: Qai J) (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hψ₀: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hcψ₀: Qak ψ₀)
    (hsψ₀: Qam ψ₀ ⊆ Ioc o' (o'+1) ∩ I)
    (heψ: ∀ x ∈ Ioc o' (o'+1),ψ₀ x= ψ (x: Qaa))
    (hψc: Qac ψ) (hχc: Qac χ.uncurry) (hcχ: Qak χ.uncurry)
    (hzχ: ∀ a,χ 0 a= 0)
    (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1) (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (hχW: ∀ s a,cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s ≠ 0→ χ s a= 1)
    {Q: ℕ} (hQ: 0 < Q) (h: ℤ) :
    let F:=eB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
      (fun p: ℝ × ℝ=>A₀ (p.2: Qaa) p.1) ψ₀
    ∃ S: ℕ→ Finset ℤ,
      (∀ n,0 < n→ ∀ k ∈ S n,h+k*(Q:ℤ) ≠ 0) ∧
      (∀ n,0 < n→ ∀ k ∉ S n, ∀ a,χ (((h+k*(Q:ℤ):ℤ):ℝ)/n) a= 0) ∧
      Tendsto (fun n: ℕ=> ∫ a, |dA (fun t=> ∑ k ∈ S n,
        mA I J₀ (invFunOn J₀ I) (Qad J₀)
          (pA o' (yA ψ χ
            (fun n j=>iA m (H n) A j) n (h+k*(Q:ℤ))))
          n ((h+k*(Q:ℤ):ℤ):ℝ) t) a-
        dA (sA (xB I J₀ F) Q h n) a|
        ∂Qaf) atTop (𝓝 0) :=by
  let B: ℝ × ℝ→ ℂ:=fun p=>A₀ (p.2: Qaa) p.1
  let F:=eB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) B ψ₀
  change ∃ S, _
  obtain ⟨hF,hcF,ε,hε,hz⟩ :=rG hm hR hV hdV hAr
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hψ₀ hcψ₀ h0
  have hKA: ∀ p: ℝ × ℝ,B p ≠ 0→ p.1 ∈ Icc l u:=
    fun p hp=>Ioc_subset_Icc_self (hsupp _ hp)
  have hsF: Qam F ⊆ (Ioc o' (o'+1) ∩ I) ×ˢ univ:=by
    intro p hp
    exact ⟨hsψ₀ (cG (continuous_const.mul hV.continuous)
      isCompact_Icc hKA hp).1,mem_univ _⟩
  have hFlift: ∀ x ∈ Ioc o' (o'+1), ∀ s,
      F (x,s) = ψ (x: Qaa)^2*
        cA (Icc (l-R) (u+R)) (fun u=>(m:ℝ)*V u) (A₀ (x: Qaa)) s:=by
    intro x hx s
    simp only [F,eB,heψ x hx,B]
  obtain ⟨S,hSN,hST⟩ :=wN hcχ hzχ hQ h
  refine ⟨S,hSN,hST,?_⟩
  have hsI: Qam F ⊆ I ×ˢ univ:=fun p hp=> ⟨(hsF hp).1.2,mem_univ _⟩
  let c:=fun n j=>iA m (H n) A j
  have hc (n j) : Qac (c n j) :=iB (hHc n) hAcont j
  apply fN hJ hIo hinj hd hF hcF hsI hε hz hψc hχc hc o' hQ h S hSN
  let W:=fun s a=>cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s
  have hbranch:=aC hm hR hV hdV
  have hW:=rD (contDiff_const.mul hV) hAc
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hR hbranch.1 hbranch.2
  have hmass:=oL hm hH hA hA₀ hAc hAd hsupp hlo huo hlu hR
    hPr hV hPV hdV hHc hAcont hδt
  have hfreeze:=vN hJ hIo hinj hd hF hcF hsI hε hz hQ h
  apply QeP QdG
    (by simpa only [QaY] using hmass.add hfreeze)
  · exact .of_forall fun _=>integral_nonneg fun _=>QaF _
  filter_upwards [eventually_gt_atTop (0: ℕ)] with n hn
  let i:=fun k: ℤ=>h+k*(Q:ℤ)
  let q:=yA ψ χ c n
  let w:=fun j: ℤ=>fun a=>ψ a^2*((n:ℝ)⁻¹*W ((j:ℝ)/n) a)
  let E:=fun j: ℤ=> ∫ a, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂Qaf
  let U:=fun j: ℤ=>fun v: Qaa→ ℝ=>mA I J₀
    (invFunOn J₀ I) (Qad J₀) (pA o' v) n j
  have hE: QaH E:=by
    simpa [E,W,c] using pG (W:=W) hW.1 hW.2 (hc n) (bK (hHc n) hAcont) hn 0
  have hiq (j: ℤ) :=lF hψc hχc hc n j
  have hiw (j: ℤ) : Integrable (w j) Qaf:=
    ((hψc.pow 2).mul (continuous_const.mul (hW.1.comp (continuous_const.prodMk QaI)))).integrable_of_hasCompactSupport
      (Qao _)
  have hD x (_: x ∈ I) :=(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt (s:=I)
  have hiU (k) (hk: k ∈ S n) {v} (hv: Integrable v Qaf) : Integrable (U (i k) v) :=
    yD hIo.measurableSet (nB hJ hIo hd).measurableSet
      hD hinj hinj.leftInvOn_invFunOn hd (vB hv o') (by exact_mod_cast hn)
      (by exact_mod_cast hSN n hn k hk)
  have he (j: ℤ) : pA o' (w j) = fun x=>(n:ℝ)⁻¹*F (x,(j:ℝ)/n) :=by
    apply dD
    · intro x hx; rw [hFlift x hx]; dsimp [w,W]; ring
    · intro x hx; exact (hsF (Qau F (show F (x,(j:ℝ)/n) ≠ 0 from fun hz=>hx (by simp [hz])))).1.1
  have hoff (k: ℤ) (hk: k ∉ S n) (x: ℝ) : F (x,((i k:ℤ):ℝ)/n) = 0:=by
    by_contra hh
    rw [hFlift x (hsF (Qau F hh)).1.1] at hh
    have h1:=hχW _ _ (right_ne_zero_of_mul hh)
    rw [hST n hn k hk] at h1; norm_num at h1
  have hlead (t: ℝ) : (∑ k ∈ S n,U (i k) (w (i k)) t) = jB (xB I J₀ F) Q h n t:=by
    dsimp only [U]; simp_rw [he]; exact fM I J₀ F hn Q h (S n) hoff t
  have hdiff (k) (hk: k ∈ S n) :=(hiU k hk (hiq (i k))).sub (hiU k hk (hiw (i k)))
  have hmass1 (k) (hk: k ∈ S n) : (∫ t, |U (i k) (q (i k)) t-U (i k) (w (i k)) t|) ≤ E (i k) :=by
    let j:=i k
    let d:=fun a=> |q j a-w j a|
    have hd' : Integrable (pA o' d) :=vB ((hiq j).sub (hiw j)).abs o'
    rw [show (∫ t, |U (i k) (q (i k)) t-U (i k) (w (i k)) t|) = _ from
      unfolded_diff_mass hIo.measurableSet hD hinj hinj.leftInvOn_invFunOn hd (by exact_mod_cast hn) (by exact_mod_cast hSN n hn k hk)]
    have hpt x: |pA o' (q j) x-pA o' (w j) x| = pA o' d x:=by
      by_cases hx: x ∈ Ioc o' (o'+1) <;> simp [pA,hx,d]
    simp_rw [show i k= j from rfl,hpt]
    apply (setIntegral_le_integral hd' (.of_forall fun x=>by rw [← hpt]; positivity)).trans
    rw [vJ]
    exact lT hψ hχ hχW (W:=W) hW.1 hc n j
  obtain ⟨hK,A',hA',M,hKs,hKy⟩ :=sG hJ hIo hinj hd hF hcF hsI hε hz
  have hiLead:=integrable_finsetSum (S n) (fun k hk=>hiU k hk (hiw (i k)))
  have hiFine:=(zD hK hA' hKs hKy hn hQ h).2
  apply (nX ((integrable_finsetSum _ (fun k hk=>hiU k hk (hiq (i k)))).sub hiLead).abs
    (hiLead.sub hiFine).abs).trans
  apply Qbr
  swap
  · simp only [hlead]; exact Qbf
  simp_rw [← Qdn]
  exact (jT (S n) hdiff).trans
    ((QdI hmass1).trans (fZ hE (fun _=>integral_nonneg fun _=>QaF _) hQ h (S n)))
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
lemma rL {A: Qaa→ ℝ→ ℂ}
    (hA: ∀ a x, ‖A a x‖ = ‖A 0 x‖) (C: Set ℝ) (V: ℝ→ ℝ) (a: Qaa) :
    cA C V (A a) = cA C V (A 0) :=by
  unfold cA
  congr 1
  funext x
  rw [hA a x]
end PkT
namespace PkT
open MeasureTheory Set Filter Function
open scoped Topology BigOperators FourierTransform
def qA (I: Set ℝ) (J₀: ℝ→ ℝ) (ψ: Qaa→ ℝ)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ) (n: ℕ) : Qaa→ ℝ:=
  dA (fun t=> ∑ j ∈ S,
    mA I J₀ (invFunOn J₀ I) (Qad J₀)
      (pA 0 (yA ψ χ
        (fun n j=>iA m (H n) A j) n j)) n j t)
lemma iL
    {I: Set ℝ} {J₀: ℝ→ ℝ} {ψ: Qaa→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ} {H: ℕ→ Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} {S: Finset ℤ} {n: ℕ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀) (hIo: Qat I)
    (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A)
    (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) :
    Integrable (qA I J₀ ψ χ m H A S n) Qaf:=by
  have hreg (j: ℤ) (hj: j ∈ S) :=pD hJ hIo hinj hd hψ hχ
    (fun n j=>iB (m:=m) (hH n) hA j) 0 hn (hS j hj)
  exact wA
    (QeC _ (fun j hj=>(hreg j hj).1))
    (integrable_finsetSum _ (fun j hj=>(hreg j hj).2))
lemma zK {X: Type*} [Qas X] {μ: Measure X}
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
lemma fa {f: ℝ→ ℝ} (hf: Qab ℝ 1 f) (a: ℝ) :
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
        simpa only [Qar] using Qes hx.1 (f:=Qad f)
      _≤ ∫ t in a..a+1, |Qad f t| :=by
        exact intervalIntegral.integral_mono_interval Qbf hx.1 hx.2
          (Qbk (fun _=>QaF _)) (hc.intervalIntegrable _ _)
  calc
    _= |∫ x in a..a+1, (f a-f x)| :=by
      rw [intervalIntegral.integral_sub Qct (hf.continuous.intervalIntegrable _ _)]
      simp
    _≤ ∫ x in a..a+1, |f a-f x| :=by
      simpa only [Qar] using Qes (by linarith: a≤ a+1)
        (f:=fun x=>f a-f x)
    _≤ ∫ _ in a..a+1, (∫ t in a..a+1, |Qad f t|) :=
      intervalIntegral.integral_mono_on (by linarith) ((continuous_const.sub hf.continuous).abs.intervalIntegrable _ _)
        Qct hbound
    _= _:=by simp
lemma mY {f: ℝ→ ℝ} (hf: Qab ℝ 1 f)
    (hi: Integrable f) (hdi: Integrable (fun x=> |Qad f x|)) (a: ℝ) :
    QaH (fun j: ℤ=>f (a+j)) ∧
      |(∑' j: ℤ,f (a+j)) - ∫ x,f x| ≤ ∫ x, |Qad f x| :=by
  let c (j: ℤ) := ∫ x in (a+j)..(a+j+1),f x
  let b (j: ℤ) := ∫ x in (a+j)..(a+j+1), |Qad f x|
  let e (j: ℤ) :=f (a+j)-c j
  have hc: HasSum c (∫ x,f x) :=hi.hasSum_intervalIntegral a
  have hb: HasSum b (∫ x, |Qad f x|) :=hdi.hasSum_intervalIntegral a
  have heB (j: ℤ) : ‖e j‖ ≤ b j:=by
    exact fa hf (a+j)
  have he: QaH e:=hb.summable.of_norm_bounded heB
  have hid (j: ℤ) : e j+c j= f (a+j) :=by dsimp [e,c]; ring
  have hsum: HasSum (fun j: ℤ=>f (a+j)) ((∑' j,e j)+(∫ x,f x)) :=
    (he.hasSum.add hc).congr_fun (fun j=>(hid j).symm)
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq,add_sub_cancel_right]
  calc
    _≤ ∑' j, ‖e j‖ :=by simpa only [Qar] using norm_tsum_le_tsum_norm he.norm
    _≤ ∑' j,b j:=he.norm.tsum_le_tsum heB hb.summable
    _= _:=hb.tsum_eq
lemma yT {f: ℝ→ ℝ} (hf: Qab ℝ 1 f)
    (hi: Integrable f) (hdi: Integrable (fun x=> |Qad f x|))
    {h: ℝ} (hh: 0 < h) (a: ℝ) :
    QaH (fun j: ℤ=>f (a+h*j)) ∧
      |h*(∑' j: ℤ,f (a+h*j)) - ∫ x,f x| ≤ h*∫ x, |Qad f x| :=by
  let g: ℝ→ ℝ:=fun x=>f (h*x)
  have hg: Qab ℝ 1 g:=hf.comp (contDiff_const.mul Qbn)
  have hgi: Integrable g:=hi.comp_mul_left' hh.ne'
  have hd (x: ℝ) : Qad g x= Qad f (h*x)*h:=by
    simpa only [g,QbI,QaE] using (((hf.differentiable (by norm_num) (h*x)).hasDerivAt).comp x
      ((hasDerivAt_id x).const_mul h)).deriv
  have hdgi: Integrable (fun x=> |Qad g x|) :=by
    simp_rw [hd,QaS,QaB hh]
    exact (hdi.comp_mul_left' hh.ne').mul_const h
  have hid (j: ℤ) : g (a/h+j) = f (a+h*j) :=by
    dsimp [g]; congr 1; field_simp
  obtain ⟨hs,hb⟩ :=mY hg hgi hdgi (a/h)
  simp_rw [hid] at hs hb
  refine ⟨hs, ?_⟩
  have hgint: (∫ x,g x) = h⁻¹*(∫ x,f x) :=by
    exact (Measure.integral_comp_mul_left f h).trans (by rw [QaB (inv_pos.mpr hh)]; rfl)
  have hdint: (∫ x, |Qad g x|) = ∫ x, |Qad f x| :=by
    simp_rw [hd,QaS,QaB hh]
    rw [integral_mul_const,Measure.integral_comp_mul_left (fun x=> |Qad f x|) h]
    rw [QaB (inv_pos.mpr hh)]
    simp only [QaC]
    field_simp
  rw [hgint,hdint] at hb
  calc
    _= |h*((∑' j: ℤ,f (a+h*j)) - h⁻¹*(∫ x,f x))| :=by
      congr 1
      rw [QbJ, ← mul_assoc,mul_inv_cancel₀ hh.ne',QaX]
    _= h*|(∑' j: ℤ,f (a+h*j)) - h⁻¹*(∫ x,f x)| :=by
      rw [QaS,QaB hh]
    _≤ _:=Qaw hb hh.le
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma dV {f: ℝ→ ℝ} (hf: Qab ℝ 1 f)
    (hi: Integrable f) (hdi: Integrable (fun x=> |Qad f x|))
    {h: ℝ} (hh: h ≠ 0) (a: ℝ) :
    QaH (fun j: ℤ=>f (a+h*j)) ∧
      |(|h| *(∑' j: ℤ,f (a+h*j))) - ∫ x,f x| ≤ |h| *∫ x, |Qad f x| :=by
  rcases lt_or_gt_of_ne hh with hh | hh
  · obtain ⟨hs,hb⟩ :=yT hf hi hdi (h:= -h) (by linarith) a
    have he (j: ℤ) : f (a+h*j) = f (a+(-h)*(-j:ℤ)) :=by
      push_cast; congr 1; ring
    have ht: (∑' j: ℤ,f (a+h*j)) = ∑' j: ℤ,f (a+(-h)*j) :=by
      simp_rw [he]
      exact (Equiv.neg ℤ).tsum_eq (fun j: ℤ=>f (a+(-h)*j))
    refine ⟨?_,?_⟩
    · simpa only [QbI,he] using hs.comp_injective (neg_injective: Injective (Neg.neg: ℤ→ ℤ))
    · rw [abs_of_neg hh,ht]
      exact hb
  · simpa only [QaB hh] using yT hf hi hdi hh a
lemma jR {f: ℝ→ ℝ} (hf: Qab ℝ 1 f)
    (hi: Integrable f) (hdi: Integrable (fun x=> |Qad f x|))
    {P s L: ℝ} (hP: 0 < P) (hs: s ≠ 0) (hL: 0 < L) (y β: ℝ) :
    QaH (fun j: ℤ=>(|s| *L)⁻¹*f (((y+j*P)/s-β)/L)) ∧
      |(∑' j: ℤ, (|s| *L)⁻¹*f (((y+j*P)/s-β)/L))-
          P⁻¹*(∫ a,f a)| ≤ (|s| *L)⁻¹*(∫ a, |Qad f a|) :=by
  have hh: P/(s*L) ≠ 0:=div_ne_zero hP.ne' (Qcx hs hL.ne')
  obtain ⟨hsum,hb⟩ :=dV hf hi hdi hh ((y/s-β)/L)
  have hi' (j: ℤ) : (y/s-β)/L+(P/(s*L))*j= ((y+j*P)/s-β)/L:=by ring
  simp_rw [hi'] at hsum hb
  have hab: |P/(s*L)| = P/(|s| *L) :=by rw [Qbm,QaS,QaB hP,QaB hL]
  rw [hab] at hb
  refine ⟨hsum.mul_left _,?_⟩
  rw [tsum_mul_left]
  calc
    _= |P⁻¹*((P/(|s| *L))*(∑' j: ℤ,f (((y+j*P)/s-β)/L)) - ∫ a,f a)| :=by
      generalize (∑' j: ℤ,f (((y+j*P)/s-β)/L)) = S
      congr 1; field_simp
    _= P⁻¹*|(P/(|s| *L))*(∑' j: ℤ,f (((y+j*P)/s-β)/L)) - ∫ a,f a| :=by
      rw [QaS,QaB (inv_pos.mpr hP)]
    _≤ P⁻¹*((P/(|s| *L))*(∫ a, |Qad f a|)) :=
      Qaw hb (by positivity)
    _= _:=by field_simp
lemma iU {F: ℝ × ℝ→ ℝ} {P n: ℕ} {h: ℤ} {L s: ℝ}
    (hP: 0 < P) (hs: s ≠ 0) (hL: 0 < L) (β: ℝ)
    (hF: Qab ℝ 1 (fun a=>F (s,a)))
    (hi: Integrable (fun a=>F (s,a)))
    (hd: Integrable (fun a=> |Qad (fun a=>F (s,a)) a|)) :
    |sA (oB F L β) P h n s-
      (P:ℝ)⁻¹*(∫ a,F (s,a))| ≤
      (|s| *L)⁻¹*(∫ a, |Qad (fun a=>F (s,a)) a|) :=by
  have hh:=(jR (P:=(P:ℝ)) hF hi hd (by exact_mod_cast hP) hs hL
    ((n:ℝ)*s-h) β).2
  have he: sA (oB F L β) P h n s=
      ∑' j: ℤ, (|s| *L)⁻¹*F (s,((((n:ℝ)*s-h)+j*P)/s-β)/L) :=by
    unfold sA oB
    have ht:=(Equiv.neg ℤ).tsum_eq
      (fun j: ℤ=>(|s| *L)⁻¹*F (s,((((n:ℝ)*s-h)+j*P)/s-β)/L))
    convert ht using 1
    apply tsum_congr
    intro j
    simp only [Equiv.neg_apply,Qcn]
    congr 3; ring
  rw [he]
  exact hh
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma gN {F: ℝ × ℝ→ ℝ} {D: ℝ}
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (s: ℝ) :
    Qam (fun a=>F (s,a)) ⊆ Icc (-D) D:=by
  apply Qcp _ isClosed_Icc
  intro a ha
  by_contra hn
  exact ha (hFa s a (Qcq (by simpa only [mem_Icc,← Qby] using hn)))
lemma oX {F: ℝ × ℝ→ ℝ} {D: ℝ}
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (s: ℝ) :
    Qak (fun a=>F (s,a)) :=
  isCompact_Icc.of_isClosed_subset Qdd (gN hFa s)
lemma mP {F: ℝ × ℝ→ ℝ} {D: ℝ} {C: ℝ≥0}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (hD: 0≤ D)
    (hC: Qcd C F) (s: ℝ) :
    Integrable (fun a=>F (s,a)) ∧
    Integrable (fun a=> |Qad (fun a=>F (s,a)) a|) ∧
    (∫ a, |Qad (fun a=>F (s,a)) a|) ≤ 2*D*C:=by
  have hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun a=>F (s,a)) :=
    hF.comp ((QaW (c:=s)).prodMk Qbn)
  have hc:=oX hFa s
  have hfd: Qac (Qad (fun a=>F (s,a))) :=hf.continuous_deriv (by simp)
  have hdi: Integrable (fun a=> |Qad (fun a=>F (s,a)) a|) :=
    hfd.abs.integrable_of_hasCompactSupport (hc.deriv.comp_left (Qck))
  have hl: Qcd C (fun a=>F (s,a)) :=by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hC.dist_le_mul (s,a) (s,b)
  refine ⟨hf.continuous.integrable_of_hasCompactSupport hc,hdi,?_⟩
  have hzero (a: ℝ) (ha: a ∉ Icc (-D) D) : Qad (fun a=>F (s,a)) a= 0:=by
    by_contra hn
    exact ha (gN hFa s (support_deriv_subset hn))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (-D) D)
    (f:=fun a=> |Qad (fun a=>F (s,a)) a|) (fun a ha=>by rw [hzero a ha,Qck])]
  calc
    _≤ ∫ _ in Icc (-D) D, (C:ℝ) :=
      setIntegral_mono_on hdi.integrableOn (integrableOn_const (by simp)) QcN
        (fun a _=>by simpa only [← Qar] using norm_deriv_le_of_lipschitz (x₀:=a) hl)
    _= _:=by
      rw [setIntegral_const,QeA (by linarith: -D≤ D)]
      simp only [QaC]
      ring
lemma mH {F: ℝ × ℝ→ ℝ} {D: ℝ}
    (hF: Qac F) (hFa: ∀ s a,D < |a| → F (s,a) = 0) :
    Qac (fun s=> ∫ a,F (s,a)) :=by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k:=Icc (-D) D) isCompact_Icc
  · exact hF.continuousOn
  · intro s a _ ha
    exact hFa s a (Qcq (by simpa only [mem_Icc,← Qby] using ha))
lemma dS {F: ℝ × ℝ→ ℝ} {P n: ℕ} {h: ℤ}
    {D ε L: ℝ} {C: ℝ≥0}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (hD: 0≤ D)
    (hC: Qcd C F) (hε: 0 < ε)
    (hz: ∀ s a, |s| < ε→ F (s,a) = 0)
    (hP: 0 < P) (hL: 0 < L) (β s: ℝ) :
    |sA (oB F L β) P h n s-
      (P:ℝ)⁻¹*(∫ a,F (s,a))| ≤ (ε*L)⁻¹*(2*D*C) :=by
  by_cases hs: |s| < ε
  · have he: (∫ a,F (s,a)) = 0:=by simp [hz s _ hs]
    have hk: sA (oB F L β) P h n s= 0:=by
      unfold sA oB
      simp [hz s _ hs]
    rw [hk,he,mul_zero,Qcu,Qck]
    positivity
  · have hsε: ε≤ |s| :=Qdm hs
    have hs0: s ≠ 0:=by intro hh; simp [hh] at hsε; linarith
    obtain ⟨hi,hd,hb⟩ :=mP hF hFa hD hC s
    calc
      _≤ (|s| *L)⁻¹*(∫ a, |Qad (fun a=>F (s,a)) a|) :=
        iU hP hs0 hL β
          ((hF.comp (contDiff_const.prodMk Qbn)).of_le (by simp)) hi hd
      _≤ (|s| *L)⁻¹*(2*D*C) :=Qaw hb (by positivity)
      _≤ _:=QbY
        (inv_anti₀ (by positivity) (QbY hsε hL.le)) (by positivity)
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma kR {F: ℝ × ℝ→ ℝ} {P n: ℕ} {h: ℤ}
    {A D ε L: ℝ} {C: ℝ≥0}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F)
    (hFs: ∀ s a,A < |s| → F (s,a) = 0) (hA: 0≤ A)
    (hFa: ∀ s a,D < |a| → F (s,a) = 0) (hD: 0≤ D)
    (hC: Qcd C F) (hε: 0 < ε)
    (hz: ∀ s a, |s| < ε→ F (s,a) = 0)
    (hn: 0 < n) (hP: 0 < P) (hL: 0 < L) (β: ℝ) :
    (∫ s, |sA (oB F L β) P h n s-
      (P:ℝ)⁻¹*(∫ a,F (s,a))|) ≤ (2*A)*((ε*L)⁻¹*(2*D*C)) :=by
  obtain ⟨M,hM⟩ :=QdE (A*(L*D+|β|))
  have hk:=zD (h:=h) (n:=n)
    (zH (L:=L) (β:=β) hF hε hz).continuous
    (show 0 < max A 1 from lt_max_of_lt_right zero_lt_one)
    (fun s y hh=>nD hFs (Qbc (QaQ _ _) hh))
    (fun s y hh=>tE hL hA hD hFs hFa (Qbc hM hh)) hn hP
  have hZ:=mH hF.continuous hFa
  have hcZ: Qak (fun s=> ∫ a,F (s,a)) :=by
    apply QcA (isCompact_Icc (a:= -A) (b:=A))
    intro s hs
    have hab: A < |s| :=Qcq (by simpa only [mem_Icc,← Qby] using hs)
    simp [hFs s _ hab]
  have hi:=(hk.2.sub ((hZ.integrable_of_hasCompactSupport hcZ).const_mul (P:ℝ)⁻¹)).abs
  have hzero (s: ℝ) (hs: s ∉ Icc (-A) A) :
      |sA (oB F L β) P h n s-(P:ℝ)⁻¹*(∫ a,F (s,a))| = 0:=by
    have hab: A < |s| :=Qcq (by simpa only [mem_Icc,← Qby] using hs)
    rw [kF (fun s y hh=>nD hFs hh) hab]
    simp [hFs s _ hab]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (-A) A) hzero]
  calc
    _≤ ∫ _ in Icc (-A) A, (ε*L)⁻¹*(2*D*C) :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) QcN
        (fun s _=>dS hF hFa hD hC hε hz hP hL β s)
    _= _:=by
      rw [setIntegral_const,QeA (by linarith: -A≤ A)]
      simp only [QaC]
      ring
lemma jK {F: ℝ × ℝ→ ℝ} (hc: Qak F) :
    ∃ A D: ℝ,0≤ A∧ 0≤ D∧
      (∀ s a,A < |s| → F (s,a) = 0) ∧ (∀ s a,D < |a| → F (s,a) = 0) :=by
  obtain ⟨R,hR⟩ :=hc.isBounded.subset_closedBall (0: ℝ × ℝ)
  refine ⟨max R 0,max R 0,QaZ _ _,QaZ _ _,?_,?_⟩
  · intro s a hs
    by_contra hn
    have hh:=hR (Qau _ hn)
    rw [QcV,Qca,Prod.norm_def] at hh
    have hh' : |s| ≤ R:=by simpa only [Qar] using (QaQ ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hh'.trans (QaQ _ _))) hs
  · intro s a hs
    by_contra hn
    have hh:=hR (Qau _ hn)
    rw [QcV,Qca,Prod.norm_def] at hh
    have hh' : |a| ≤ R:=by simpa only [Qar] using (QaZ ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hh'.trans (QaQ _ _))) hs
lemma pX {F: ℝ × ℝ→ ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hcF: Qak F)
    {ε: ℝ} (hε: 0 < ε) (hz: ∀ s a, |s| < ε→ F (s,a) = 0) :
    ∃ C: ℝ,0≤ C∧ ∀ {P n: ℕ},0 < P→ 0 < n→ ∀ h: ℤ, ∀ L: ℝ,0 < L→ ∀ β: ℝ,
      (∫ s, |sA (oB F L β) P h n s-
        (P:ℝ)⁻¹*(∫ a,F (s,a))|) ≤ C/L:=by
  obtain ⟨A,D,hA,hD,hFs,hFa⟩ :=jK hcF
  obtain ⟨C,hC⟩ :=pL hF hcF
  refine ⟨(2*A)*(2*D*C)/ε,by positivity,?_⟩
  intro P n hP hn h L hL β
  have hb:=kR (h:=h) hF hFs hA hFa hD hC hε hz hn hP hL β
  convert hb using 1; ring
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma pW {I: Set ℝ} {J: ℝ→ ℝ} {L β: ℝ}
    (hIo: Qat I) (he: ∀ a ∈ I,J a= L*a+β) {a: ℝ} (ha: a ∈ I) :
    Qad J a= L:=by
  have hev: J=ᶠ[𝓝 a] (fun x=>L*x+β) :=by
    filter_upwards [hIo.mem_nhds ha] with x hx using he x hx
  rw [hev.deriv_eq]
  simp
lemma yW {I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × ℝ→ ℝ} {L β: ℝ}
    (hIo: Qat I) (hL: 0 < L) (he: ∀ a ∈ I,J a= L*a+β)
    (hs: Qam F ⊆ I ×ˢ univ) (y s: ℝ) :
    bC I J F (y,s) = L⁻¹*F ((y-β)/L,s) :=by
  classical
  have hinj: InjOn J I:=by
    intro a ha b hb hab
    rw [he a ha,he b hb] at hab
    nlinarith
  by_cases hy: y ∈ J '' I
  · obtain ⟨a,ha,rfl⟩ :=hy
    have hg:=hinj.leftInvOn_invFunOn ha
    have ht: (J a-β)/L= a:=by rw [he a ha]; field_simp; ring
    rw [bC,if_pos (mem_image_of_mem J ha),hg,pW hIo he ha,
      QaB hL,ht]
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
      exact ha (hs (Qau _ hn)).1
    rw [bC,if_neg hy,hz,mul_zero]
lemma iQ {I: Set ℝ} {J: ℝ→ ℝ} {F: ℝ × ℝ→ ℝ} {L β: ℝ}
    (hIo: Qat I) (hL: 0 < L) (he: ∀ a ∈ I,J a= L*a+β)
    (hs: Qam F ⊆ I ×ˢ univ) :
    xB I J F= oB (F ∘ Qcr) L β:=by
  funext s y
  rw [qG,yW hIo hL he hs]
  simp only [oB,QbT,Prod.swap_prod_mk,mul_inv_rev]
  ring
lemma rF {F: ℝ × ℝ→ ℝ}
    (hF: Qac F) (hcF: Qak F) :
    Qac (fun s=> ∫ a,F (s,a)) ∧ Integrable (fun s=> ∫ a,F (s,a)) :=by
  obtain ⟨A,D,_,_,hFs,hFa⟩ :=jK hcF
  have hZ:=mH hF hFa
  refine ⟨hZ,hZ.integrable_of_hasCompactSupport ?_⟩
  apply QcA (isCompact_Icc (a:= -A) (b:=A))
  intro s hs
  have hab: A < |s| :=Qcq (by simpa only [mem_Icc,← Qby] using hs)
  simp [hFs s _ hab]
lemma gZ {F: ℝ × ℝ→ ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hcF: Qak F)
    {ε: ℝ} (hε: 0 < ε) (hz: ∀ s a, |s| < ε→ F (s,a) = 0)
    {P n: ℕ} (hP: 0 < P) (hn: 0 < n) (h: ℤ) {L: ℝ} (hL: 0 < L) (β: ℝ) :
    Qac (sA (oB F L β) P h n) ∧
      Integrable (sA (oB F L β) P h n) :=by
  obtain ⟨A,D,hA,hD,hFs,hFa⟩ :=jK hcF
  obtain ⟨M,hM⟩ :=QdE (A*(L*D+|β|))
  apply zD
    (zH (L:=L) (β:=β) hF hε hz).continuous
    (show 0 < max A 1 from lt_max_of_lt_right zero_lt_one)
    (fun s y hh=>nD hFs (Qbc (QaQ _ _) hh))
    (fun s y hh=>tE hL hA hD hFs hFa (Qbc hM hh)) hn hP
lemma nP {F: ℝ × ℝ→ ℝ}
    (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (hcF: Qak F)
    {ε: ℝ} (hε: 0 < ε) (hz: ∀ a s, |s| < ε→ F (a,s) = 0) :
    ∃ C: ℝ,0≤ C∧ ∀ {I: Set ℝ} {J: ℝ→ ℝ} {P n: ℕ},
      Qat I→ Qam F ⊆ I ×ˢ univ→ 0 < P→ 0 < n →
      ∀ h: ℤ, ∀ L: ℝ,0 < L→ ∀ β: ℝ, (∀ a ∈ I,J a= L*a+β) →
      (∫ z, |dA (sA (xB I J F) P h n) z-
        dA (fun s=>(P:ℝ)⁻¹*(∫ a,F (a,s))) z| ∂Qaf) ≤ C/L:=by
  have hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (F ∘ Qcr) :=
    hF.comp (contDiff_snd.prodMk Qbh)
  have hc: Qak (F ∘ Qcr) :=hcF.comp_homeomorph (QdX ℝ ℝ)
  have hzf: ∀ s a, |s| < ε→ (F ∘ Qcr) (s,a) = 0:=fun s a hs=>hz a s hs
  obtain ⟨C,hC,hb⟩ :=pX hf hc hε hzf
  refine ⟨C,hC,?_⟩
  intro I J P n hIo hsF hP hn h L hL β he
  rw [iQ hIo hL he hsF]
  have hq:=gZ hf hc hε hzf hP hn h hL β
  have hr:=rF hf.continuous hc
  calc
    _≤ ∫ s, |sA (oB (F ∘ Qcr) L β) P h n s-
        (P:ℝ)⁻¹*(∫ a,F (a,s))| :=
      cI hq.1.measurable hq.2
        (measurable_const.mul hr.1.measurable) (hr.2.const_mul _)
    _≤ _:=hb hP hn h L hL β
end PkT
namespace PkT
open MeasureTheory Set Function Filter
open scoped Topology NNReal
lemma kK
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
    (hIo: Qat I)
    (hψ₀: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hcψ₀: Qak ψ₀)
    (hsψ₀: Qam ψ₀ ⊆ Ioc o' (o'+1) ∩ I)
    (heψ: ∀ x ∈ Ioc o' (o'+1),ψ₀ x= ψ (x: Qaa))
    (hψc: Qac ψ) (hχc: Qac χ.uncurry) (hcχ: Qak χ.uncurry)
    (hzχ: ∀ a,χ 0 a= 0)
    (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1) (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (hχW: ∀ s a,cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s ≠ 0→ χ s a= 1)
    {Q: ℕ} (hQ: 0 < Q) (h: ℤ) :
    let F:=eB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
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
          (∫ a, |dA (fun t=> ∑ k ∈ S n,
            mA I J₀ (invFunOn J₀ I) (Qad J₀)
              (pA o' (yA ψ χ
                (fun n j=>iA m (H n) A j) n (h+k*(Q:ℤ))))
              n ((h+k*(Q:ℤ):ℤ):ℝ) t) a-
            dA (fun s=>(Q:ℝ)⁻¹*(∫ a,F (a,s))) a|
            ∂Qaf) < C/L+η:=by
  let B: ℝ × ℝ→ ℂ:=fun p=>A₀ (p.2: Qaa) p.1
  let F:=eB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) B ψ₀
  change ∃ C, _
  obtain ⟨hF,hcF,ε,hε,hz⟩ :=rG hm hR hV hdV hAr
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hψ₀ hcψ₀ h0
  have hKA: ∀ p: ℝ × ℝ,B p ≠ 0→ p.1 ∈ Icc l u:=
    fun p hp=>Ioc_subset_Icc_self (hsupp _ hp)
  have hsF: Qam F ⊆ I ×ˢ univ:=by
    intro p hp
    exact ⟨(hsψ₀ (cG (continuous_const.mul hV.continuous)
      isCompact_Icc hKA hp).1).2,mem_univ _⟩
  obtain ⟨C,hC,hBound⟩ :=nP hF hcF hε hz
  refine ⟨C,hC,?_⟩
  intro L hL β J₀ J he hJ hj hJe
  have hinj: InjOn J₀ I:=by
    intro a ha b hb hab
    rw [he a ha,he b hb] at hab
    nlinarith
  have hd: ∀ x ∈ I,Qad J₀ x ≠ 0:=fun x hx=>by
    rw [pW hIo he hx]
    exact hL.ne'
  obtain ⟨S,hSN,hST,ht⟩ :=iM hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hδt hJ hIo hinj hd hj hJe
    hψ₀ hcψ₀ hsψ₀ heψ hψc hχc hcχ hzχ hψ hχ hχW hQ h
  refine ⟨S,hSN,hST,?_⟩
  intro η hη
  have hηt:=ht.eventually (Qdh hη)
  have hu (n: ℕ) (hn: 0 < n) :
      Integrable (dA (fun t=> ∑ k ∈ S n,
        mA I J₀ (invFunOn J₀ I) (Qad J₀)
          (pA o' (yA ψ χ
            (fun n j=>iA m (H n) A j) n (h+k*(Q:ℤ))))
          n ((h+k*(Q:ℤ):ℤ):ℝ) t)) Qaf:=by
    apply wA
    · exact (S n).measurable_fun_sum (fun k hk=>(pD hJ hIo hinj hd
        hψc hχc (fun n j=>iB (hHc n) hAcont j)
        o' hn (hSN n hn k hk)).1)
    · exact integrable_finsetSum _ (fun k hk=>(pD hJ hIo hinj hd
        hψc hχc (fun n j=>iB (hHc n) hAcont j)
        o' hn (hSN n hn k hk)).2)
  obtain ⟨hK,AK,hAK,MK,hsK,hyK⟩ :=sG hJ hIo hinj hd hF hcF hsF hε hz
  have hv (n: ℕ) (hn: 0 < n) :=zD (h:=h) hK hAK hsK hyK hn hQ
  have hw:=rF ((hF.comp (contDiff_snd.prodMk Qbh)).continuous)
    (hcF.comp_homeomorph (QdX ℝ ℝ))
  have hwi: Integrable (dA (fun s=>(Q:ℝ)⁻¹*(∫ a,F (a,s))))
      Qaf:=
    wA (measurable_const.mul hw.1.measurable) (hw.2.const_mul _)
  filter_upwards [hηt,eventually_gt_atTop (0: ℕ)] with n hn hn0
  have hbn:=hBound hIo hsF hQ hn0 h L hL β he
  exact (zK (hu n hn0)
    (wA (hv n hn0).1.measurable (hv n hn0).2) hwi).trans_lt
    (by linarith)
end PkT
end
end
section
noncomputable section
open Set Function
open scoped Topology
namespace PkT
theorem xN {ι X: Type*} [Finite ι]
    [Qcv X] [CompactSpace X] (m: ι→ ℤ) (φ: X→ ℝ)
    (hm: ∀ i,m i ≠ 0) (hφ: Qac φ) :
    ∃ c: ℕ,0 < c∧
      (∀ i x, (m i: ℝ) * ((c:ℝ) + φ x) ≠ 0) ∧
      (∀ i j x y, (m i: ℝ) * ((c:ℝ) + φ x) =
        (m j: ℝ) * ((c:ℝ) + φ y) → m i= m j) :=by
  obtain ⟨R,hR⟩ :=(isCompact_range hφ).isBounded.exists_norm_le
  obtain ⟨D,hD⟩ :=(Set.finite_range (fun i=>(m i: ℝ))).isCompact.isBounded.exists_norm_le
  let B:=max R 0
  let M:=max D 0
  have hB: 0≤ B:=QaZ _ _
  have hM: 0≤ M:=QaZ _ _
  have hφB x: |φ x| ≤ B:=(hR _ (mem_range_self x)).trans (QaQ _ _)
  have hmM i: |(m i: ℝ)| ≤ M:=(hD _ (mem_range_self i)).trans (QaQ _ _)
  obtain ⟨c,hc⟩ :=QcK (2*M*B+B+1)
  have hMB: 0≤ M*B:=QbN hM hB
  have hcB: B < (c:ℝ) :=by nlinarith
  have hcp: (0:ℝ) < c:=hB.trans_lt hcB
  refine ⟨c,by exact_mod_cast hcp,?_,?_⟩
  · intro i x
    apply Qcx (by exact_mod_cast hm i)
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
      _= |(m j:ℝ)| *|φ y|+|(m i:ℝ)| *|φ x| :=by rw [QaS,QaS]
      _≤ M*B+M*B:=Qbr
        (mul_le_mul (hmM j) (hφB y) (QaF _) hM)
        (mul_le_mul (hmM i) (hφB x) (QaF _) hM)
      _= 2*M*B:=by ring
    rw [← he',QaS,QaB hcp] at hh
    simp only [Int.cast_sub] at hd
    nlinarith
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
lemma qX {H: Qaa→ Qaa} (hH: Qai H)
    (f: aA→ ℝ) :
    (∫ x,f (rA H x) ∂bA) = ∫ x,f x ∂bA:=by
  let e: aA ≃ᵐ aA:=
    { toEquiv:=rA H
      measurable_toFun:=(cC hH).measurable
      measurable_invFun:=aI hH }
  exact (cC hH).integral_comp e.measurableEmbedding f
lemma iN {m: ℤ} {H: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} (hH: Qac H) (hA: Qac A)
    (S: Finset ℤ) (χ W: ℤ→ Qaa→ ℝ) (hχc: ∀ j,Qac (χ j))
    (ψ: Qaa→ ℝ) (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    (hχ: ∀ j a,0≤ χ j a∧ χ j a≤ 1)
    (hW: ∀ j a,W j a ≠ 0→ j ∈ S∧ χ j a= 1)
    (hE: ∀ j,Integrable (fun a=> |‖iA m H A j a‖^2-W j a|)
      Qaf)
    (hp: ∀ᵐ a ∂Qaf,
      QaH (fun j=> |‖iA m H A j a‖^2-W j a|))
    (hs: QaH (fun j=> ∫ a, |‖iA m H A j a‖^2-W j a|
      ∂Qaf)) :
    (∫ x: aA,
      ‖(ψ x.2.2:ℂ)*oA m A x-tB m H A S χ ψ (rA H x)‖^2
        ∂bA) ≤
      ∑' j: ℤ, ∫ a, |‖iA m H A j a‖^2-W j a| ∂Qaf:=by
  have he:=qX hH.measurable (fun x: aA=>
    ‖(ψ x.2.1:ℂ)*oA m A ((rA H).symm x)-tB m H A S χ ψ x‖^2)
  simp only [Equiv.symm_apply_apply] at he
  change (∫ x: aA,
      ‖(ψ x.2.2:ℂ)*oA m A x-tB m H A S χ ψ (rA H x)‖^2
        ∂bA) = _ at he
  rw [he,sN hH hA S χ hχc ψ hψc]
  let E: Qaa→ Qaa→ ℝ:=fun a θ=>
    ‖wB m H A a θ-
      ∑ j ∈ S, (χ j a:ℂ)*iA m H A j a*Qaj j θ‖^2
  have hEc: Qac E.uncurry:=by
    apply Continuous.pow
    apply Continuous.norm
    apply (nC hH hA).sub
    apply Qbw
    intro j _hj
    exact (((Complex.continuous_ofReal.comp (hχc j)).comp Qaz).mul
      ((iB hH hA j).comp Qaz)).mul
      ((Qaj j).continuous.comp QaU)
  have hIc: Qac (fun a=> ∫ θ,E a θ ∂Qaf) :=by
    simpa only [setIntegral_univ] using
      QcS (μ:=Qaf) hEc QbP
  have hIi: Integrable (fun a=> ∫ θ,E a θ ∂Qaf) Qaf:=
    hIc.integrable_of_hasCompactSupport (Qao _)
  calc
    _≤ ∫ a, ∫ θ,E a θ ∂Qaf ∂Qaf:=by
      apply integral_mono_of_nonneg
      · exact Qbk (fun a=>QbN (Qaq _)
          (integral_nonneg (fun _=>Qaq _)))
      · exact hIi
      · filter_upwards [] with a
        exact QdU (integral_nonneg (fun _=>Qaq _))
          (by nlinarith [(hψ a).1,(hψ a).2])
    _≤ _:=yJ
      (fun a=>(nC hH hA).comp (continuous_const.prodMk QaI)) S χ W hχ hW hE hp hs
lemma jM {c: ℤ→ Qaa→ ℂ}
    {W: ℝ→ Qaa→ ℝ} (hc: Qak W.uncurry)
    (hcs: ∀ a,QaH (fun j=> ‖c j a‖^2)) {n: ℕ} (hn: 0 < n) (a: Qaa) :
    QaH (fun j: ℤ=> |‖c j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|) :=by
  obtain ⟨S,hS⟩ :=iI hc hn 0
  have hw: QaH (fun j: ℤ=> |(n:ℝ)⁻¹*W ((j:ℝ)/n) a|) :=by
    apply summable_of_ne_finset_zero (s:=S)
    intro j hj
    have hz: W ((j:ℝ)/n) a= 0:=by simpa using hS j hj a
    simp [hz]
  refine Qej (f:=fun j=> ‖c j a‖^2+|(n:ℝ)⁻¹*W ((j:ℝ)/n) a|)
    (fun _=>QaF _) (fun j=> ?_) ((hcs a).add hw)
  have hh:=abs_sub_le (‖c j a‖^2) 0 ((n:ℝ)⁻¹*W ((j:ℝ)/n) a)
  have he: |‖c j a‖^2| = ‖c j a‖^2:=QaA (Qaq _)
  simpa only [QaL,Qcz,abs_neg,he] using hh
lemma yN
    {m: ℤ} {H: ℕ→ Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} {W: ℝ→ Qaa→ ℝ}
    (hH: ∀ n,Qac (H n)) (hA: Qac A)
    (hWc: Qac W.uncurry) (hWk: Qak W.uncurry)
    (S: ℕ→ Finset ℤ) (χ: ℕ→ ℤ→ Qaa→ ℝ)
    (hχc: ∀ n j,Qac (χ n j)) (hχ: ∀ n j a,0≤ χ n j a∧ χ n j a≤ 1)
    (ψ: Qaa→ ℝ) (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    (hW: ∀ (n: ℕ),0 < n→ ∀ (j: ℤ) (a: Qaa),W ((j:ℝ)/n) a ≠ 0→ j ∈ S n∧ χ n j a= 1)
    (ht: Tendsto (fun n: ℕ=> ∑' j: ℤ, ∫ a: Qaa,
      |‖iA m (H n) A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|
        ∂Qaf) atTop (𝓝 0)) :
    Tendsto (fun n=> ∫ x: aA,
      ‖(ψ x.2.2:ℂ)*oA m A x-
        tB m (H n) A (S n) (χ n) ψ (rA (H n) x)‖^2
        ∂bA) atTop (𝓝 0) :=by
  apply squeeze_zero' (Qbk (fun _=>integral_nonneg (fun _=>Qaq _))) _ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hEc (j: ℤ) : Qac (fun a=>
      |‖iA m (H n) A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|) :=by
    exact (((iB (hH n) hA j).norm.pow 2).sub
      (continuous_const.mul (hWc.comp (continuous_const.prodMk QaI)))).abs
  apply iN (hH n) hA (S n) (χ n)
    (fun j a=>(n:ℝ)⁻¹*W ((j:ℝ)/n) a) (hχc n) ψ hψc hψ (hχ n)
  · intro j a ha
    exact hW n hn j a (fun hz=>ha (by simp [hz]))
  · intro j
    exact (hEc j).integrable_of_hasCompactSupport (Qao _)
  · apply Qbk
    intro a
    exact jM hWk
      (fun a=>oG
        ((nC (hH n) hA).comp (continuous_const.prodMk QaI))) hn a
  · simpa only [QaL] using pG hWc hWk
      (iB (hH n) hA) (bK (hH n) hA) hn 0
lemma lK
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {P V: ℝ→ ℝ} {m: ℤ} {δ: ℕ→ ℝ} {H: ℕ→ Qaa→ Qaa}
    {o l u R: ℝ}
    (hm: m ≠ 0)
    (hH: ∀ n (x: ℝ),H n (x: Qaa) = ((n:ℝ)*(P x+δ n*x) : Qaa))
    (hA: ∀ a x,x ∈ Ioc o (o+1) → A ((x: Qaa),a) = A₀ a x)
    (hA₀: ∀ a,Qab ℝ 2 (A₀ a)) (hAc: Qac A₀.uncurry)
    (hAd: Qac (fun p: Qaa × ℝ=>Qad (A₀ p.1) p.2))
    (hsupp: ∀ a,QaO (A₀ a) ⊆ Ioc l u)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (hP: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) P)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (hPV: Qad P= V)
    (hd: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x)
    (hHc: ∀ n,Qac (H n)) (hAcont: Qac A) (hδt: Tendsto δ atTop (𝓝 0))
    {χ: ℝ→ Qaa→ ℝ} (hχc: Qac χ.uncurry)
    (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (ψ: Qaa→ ℝ) (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    (hχW: ∀ s a,cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
      (A₀ a) s ≠ 0→ χ s a= 1)
    (S: ℕ→ Finset ℤ)
    (hS: ∀ n,0 < n→ ∀ j ∉ S n, ∀ a,χ ((j:ℝ)/n) a= 0) :
    Tendsto (fun n=> ∫ x: aA,
      ‖(ψ x.2.2:ℂ)*oA m A x-
        tB m (H n) A (S n) (fun j=>χ ((j:ℝ)/n)) ψ
          (rA (H n) x)‖^2 ∂bA) atTop (𝓝 0) :=by
  have hbranch:=aC hm hR hV hd
  have hW:=rD (contDiff_const.mul hV) hAc
    (fun a=>(hsupp a).trans Ioc_subset_Icc_self) hR hbranch.1 hbranch.2
  apply yN
    (W:=fun s a=>cA (Icc (l-R) (u+R))
      (fun x=>(m:ℝ)*V x) (A₀ a) s) hHc hAcont hW.1 hW.2 S
    (fun n j=>χ ((j:ℝ)/n))
    (fun _ _=>hχc.comp (continuous_const.prodMk QaI))
    (fun _ _ _=>hχ _ _) ψ hψc hψ
  · intro n hn j a hw
    have he:=hχW ((j:ℝ)/n) a hw
    refine ⟨?_,he⟩
    by_contra hj
    have hz:=hS n hn j hj a
    linarith
  · exact oL hm hH hA hA₀ hAc hAd hsupp hlo huo hlu hR
      hP hV hPV hd hHc hAcont hδt
end PkT
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology
noncomputable section
open Set Function Filter
open scoped Topology
namespace PkT
theorem jN {ι: Type*} [Finite ι]
    (K U: ι→ Set ℝ) (hK: ∀ i,QaN (K i)) (hU: ∀ i,Qat (U i))
    (hKU: ∀ i,K i ⊆ U i) (hdisj: Pairwise (Qce on K)) :
    ∃ χ: ι→ ℝ→ ℝ,
      (∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (χ i) ∧ Qak (χ i) ∧
        Qam (χ i) ⊆ U i∧ (∀ s,0≤ χ i s∧ χ i s≤ 1) ∧
        ∀ s ∈ K i,χ i=ᶠ[𝓝 s] 1) ∧
      Pairwise (fun i j=>Qce (Qam (χ i)) (Qam (χ j))) :=by
  have hd: Pairwise (fun i j=>Qce (𝓝ˢ (K i)) (𝓝ˢ (K j))) :=
    fun i j hij=>disjoint_nhdsSet_nhdsSet (hK i).isClosed (hK j).isClosed (hdisj hij)
  obtain ⟨O,hO,hOd⟩ :=hd.exists_mem_filter_of_disjoint
  have hv i: K i ⊆ interior (O i) ∩ U i:=
    subset_inter (subset_interior_iff_mem_nhdsSet.mpr (hO i)) (hKU i)
  choose χ hχ using fun i=>eO (hK i)
    (isOpen_interior.inter (hU i)) (hv i)
  refine ⟨χ,fun i=> ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1.trans inter_subset_right,
    (hχ i).2.2.2⟩,?_⟩
  intro i j hij
  exact (hOd hij).mono ((hχ i).2.2.1.trans (inter_subset_left.trans QbZ))
    ((hχ j).2.2.1.trans (inter_subset_left.trans QbZ))
lemma kN {χ: ℝ→ ℝ} (hc: Qak χ) :
    Qak (fun p: ℝ × Qaa=>χ p.1) :=by
  apply (hc.prod QbP).of_isClosed_subset Qdd
  apply Qcp _ ((Qcc χ).prod isClosed_univ)
  intro p hp
  exact ⟨Qau χ hp,mem_univ _⟩
end PkT
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace PkT
namespace eV
lemma aG
    {E: Type} {G: Type*} [QaJ E] [QaK ℝ E] [Qcs ℝ E]
    [QaJ G] [QaK ℝ G] [QcZ G]
    {F: E × ℝ→ G} (hF: Qab ℝ 1 F) (a b: ℝ) (x: E) :
    HasFDerivAt (fun y=> ∫ t in a..b,F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (QbQ ℝ E ℝ)) x:=by
  let D: E × ℝ→ E →L[ℝ] G:=fun p=>
    (fderiv ℝ F p).comp (QbQ ℝ E ℝ)
  have hD: Qac D:=hF.continuous_fderiv (by norm_num) |>.clm_comp Qbi
  obtain ⟨C,hC⟩ :=((isCompact_closedBall x 1).prod (isCompact_uIcc (a:=a) (b:=b))).exists_bound_of_continuousOn hD.continuousOn
  refine QeJ
    (F:=fun y t=>F (y,t)) (F' :=fun y t=>D (y,t))
    (bound:=fun _=>C) (Qei x (by norm_num: (0:ℝ)<1)) ?_ ?_ ?_ ?_
    Qct ?_
  · exact Eventually.of_forall (fun y=>(hF.continuous.comp (continuous_const.prodMk QaI)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk QaI)).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk QaI)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    exact hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall (fun t y _=>by
      simpa [D,QbI] using ((hF.differentiable one_ne_zero ((QbQ ℝ E ℝ) y+(0,t))).hasFDerivAt).comp y
        ((QbQ ℝ E ℝ).hasFDerivAt.add_const (0,t)))
lemma eH
    {E: Type} {G: Type*} [QaJ E] [QaK ℝ E] [Qcs ℝ E]
    [QaJ G] [QaK ℝ G] [QcZ G]
    (n: ℕ) {F: E × ℝ→ G} (hF: Qab ℝ n F) (a b: ℝ) :
    Qab ℝ n (fun y=> ∫ t in a..b,F (y,t)) :=by
  induction n generalizing G with
  | zero=>
    apply contDiff_zero.mpr
    exact QeK
      (show Qac (QbR (fun y t=>F (y,t))) from hF.continuous) a b
  | succ n ih=>
    let D: E × ℝ→ E →L[ℝ] G:=fun p=>
      (fderiv ℝ F p).comp (QbQ ℝ E ℝ)
    have hD: Qab ℝ n D:=(hF.fderiv_right (by simp)).clm_comp QaW
    have hder (x: E) :=aG (hF.of_le (by exact_mod_cast Nat.succ_pos n)) a b x
    rw [show ((n+1: ℕ) : Qae ℕ∞) = (n: Qae ℕ∞)+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(hder x).differentiableAt, ?_, ?_⟩
    · simp
    · have heq: fderiv ℝ (fun y=> ∫ t in a..b,F (y,t)) =
          fun y=> ∫ t in a..b,D (y,t) :=by
        funext y
        exact (hder y).fderiv
      rw [heq]
      exact ih hD
lemma eI
    {E: Type} {G: Type*} [QaJ E] [QaK ℝ E] [Qcs ℝ E]
    [QaJ G] [QaK ℝ G] [QcZ G]
    {F: E × ℝ→ G} (hF: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) F) (a b: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun y=> ∫ t in a..b,F (y,t)) :=by
  rw [contDiff_infty]
  intro n
  exact eH n (hF.of_le (by exact_mod_cast (Qbv: (n: ℕ∞) ≤ ⊤))) a b
end eV
lemma jU {E: Type} [QaJ E] [QaK ℝ E]
    [Qcs ℝ E] {f: E→ Qaa→ ℂ}
    (hf: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: E × ℝ=>f p.1 (p.2: Qaa))) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=>Qax (f x) j) :=by
  have hchar: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: E × ℝ=>(Qaj (-j) (p.2: Qaa) : ℂ)) :=by
    simp only [QdT,QcG,div_one]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Qcj)).cexp
  have h:=eV.eI (hchar.mul hf) 0 1
  have he (x: E) : Qax (f x) j=
      ∫ t in (0:ℝ)..1, (Qaj (-j) (t: Qaa) : ℂ) * f x t:=by
    simpa only [one_div_one,Qbp,QaY,QaC] using
      fourierCoeff_eq_intervalIntegral (f x) j 0
  simpa only [he] using h
lemma yF (m: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>(Qaj m (x: Qaa) : ℂ)) :=by
  simp only [QdT,QcG,div_one]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
lemma tH {m: ℤ} {H: Qaa→ Qaa}
    {Hl: ℝ→ ℝ} {A: Qaa × Qaa→ ℂ}
    (hHl: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Hl)
    (hH: ∀ t: ℝ,H (t: Qaa) = (Hl t: Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>A (p.1,p.2))) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun a: ℝ=>iA m H A j a) :=by
  apply jU
  change Qab ℝ _ (fun p: ℝ × ℝ=>A (p.2,p.1)*Qaj m (H p.2))
  simp_rw [hH]
  exact (hA.comp (contDiff_snd.prodMk Qbh)).mul ((yF m).comp (hHl.comp Qcj))
lemma kU {m j: ℤ} {H: Qaa→ Qaa}
    {Hl: ℝ→ ℝ} {A: Qaa × Qaa→ ℂ}
    {χ: ℝ × Qaa→ ℝ} {ψ: Qaa→ ℝ} (s: ℝ)
    (hHl: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Hl)
    (hH: ∀ t: ℝ,H (t: Qaa) = (Hl t: Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hχ: rB χ)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun a: ℝ=>ψ a)) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>
      (χ (s,p.1):ℂ)*(ψ p.1:ℂ)*iA m H A j p.1*Qaj m (p.2:Qaa)) :=by
  have hc: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>χ (s,(p.1:Qaa))) :=
    hχ.comp (contDiff_const.prodMk Qbh)
  exact (((Complex.ofRealCLM.contDiff.comp hc).mul (Complex.ofRealCLM.contDiff.comp (hψ.comp Qbh))).mul
    ((tH hHl hH hA j).comp Qbh)).mul
      ((yF m).comp Qcj)
end PkT
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology ENNReal
namespace PkT
lemma iG
    {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {f: X→ Y} {q: X→ ℝ} {p: Y→ ℝ}
    (hf: Qai f) (hq: Integrable q μ) (hp: Integrable p ν)
    (hq0: ∀ x,0≤ q x) (hp0: ∀ y,0≤ p y)
    (he: (μ.withDensityᵥ q).map f= ν.withDensityᵥ p) :
    (μ.withDensity (fun x=>Qap (q x))).map f=
      ν.withDensity (fun y=>Qap (p y)) :=by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs]
  rw [← ofReal_integral_eq_lintegral_ofReal hq.integrableOn (Eventually.of_forall hq0),
    ← ofReal_integral_eq_lintegral_ofReal hp.integrableOn (Eventually.of_forall hp0)]
  congr 1
  have h:=congrArg (fun v: VectorMeasure Y ℝ=>v s) he
  simpa only [VectorMeasure.map_apply _ hf hs,withDensityᵥ_apply hq (hf hs),
    withDensityᵥ_apply hp hs] using h
lemma gH {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hq: ∀ t,0≤ q t) (y: ℝ) : 0≤ kA I J g D q y:=by
  classical
  simp only [kA,QeB]
  split_ifs
  · exact Qdf (hq _) (QaF _)
  · rfl
lemma aH {I: Set ℝ} {J g D q: ℝ→ ℝ}
    (hq: ∀ t,0≤ q t) {n: ℝ} (hn: 0≤ n) (j t: ℝ) :
    0≤ mA I J g D q n j t:=by
  unfold mA sB
  exact QbN (inv_nonneg.mpr (QaF _))
    (gH (fun a=>QbN hn (hq a)) _)
lemma sD {q: ℝ→ ℝ} (hq: ∀ t,0≤ q t) (z: Qaa) :
    0≤ dA q z:=by
  unfold dA gD
  exact tsum_nonneg (fun k=>hq _)
def uA (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ)
    (p: Qaa × Qaa) : ℂ:=
  (ψ p.1:ℂ)*(χ ((j:ℝ)/n) p.1:ℂ)*iA m (H n) A j p.1*Qaj m p.2
lemma oP (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ) (n: ℕ) (x: aA) :
    tB m (H n) A S (fun j=>χ ((j:ℝ)/n)) ψ x=
      ∑ j ∈ S,oA j (uA ψ χ m H A n j) x:=rfl
lemma lU (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ)
    (p: Qaa × Qaa) :
    ‖uA ψ χ m H A n j p‖^2=
      yA ψ χ (fun n j=>iA m (H n) A j) n j p.1:=by
  simp only [uA,Qay,show ‖Qaj m p.2‖ = 1 from QbB _,
    QaE,QbL,QbK,Qar,sq_abs,yA]
lemma aL (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) (a b: Qaa) :
    ‖uA ψ χ m H A n j (a,b)‖ =
      ‖uA ψ χ m H A n j (a,0)‖ :=by
  simp only [uA,Qay,show ‖Qaj m b‖ = 1 from QbB _,
    show ‖Qaj m (0:Qaa)‖ = 1 from QbB _]
lemma nY {X Y: Type*} [Qas X] [Qas Y]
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
lemma uH
    {φ: Qaa→ Qaa} (hφ: Qai φ) {j: ℤ}
    {B: Qaa × Qaa→ ℂ} {q: Qaa→ ℝ}
    (hq: Qai q) (hB: ∀ p, ‖B p‖^2= q p.1) :
    zA φ j B=
      (AddCircle.haarAddCircle.withDensity (fun a=>Qap (q a))).map
        (fun a=>j • φ a) :=by
  unfold zA
  have he: (fun p: Qaa × Qaa=>Qap (‖B p‖^2)) =
      (fun a=>Qap (q a)) ∘ Qci:=funext (fun p=>congrArg _ (hB p))
  rw [he]
  change Measure.map ((fun a=>j • φ a) ∘ Qci) _= _
  rw [← Measure.map_map (show Qai (fun a=>j • φ a) from hφ.const_smul j) Qba,
    nY nA Qba hq.ennreal_ofReal]
  simp only [nA,Measure.map_fst_prod,measure_univ,Qbp]
lemma tG (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (c: ℕ→ ℤ→ Qaa→ ℂ) (n: ℕ) (j: ℤ) (a: Qaa) :
    0≤ yA ψ χ c n j a:=by unfold yA; positivity
lemma vH {q: Qaa→ ℝ} (hq: ∀ a,0≤ q a)
    (o x: ℝ) : 0≤ pA o q x:=by
  classical
  simp only [pA,QeB]
  split_ifs
  · exact hq _
  · rfl
lemma mK {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf) (hqm: Qai q₀)
    (hq0: ∀ a,0≤ q a) (hq00: ∀ x,0≤ q₀ x)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hIo: Qat I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n j: ℝ} (hn: 0 < n) (hjn: j ≠ 0) :
    (AddCircle.haarAddCircle.withDensity (fun a=>Qap (q a))).map
        (fun a=>(((j+(j/n)*J a)/n: ℝ) : Qaa)) =
      AddCircle.haarAddCircle.withDensity
        (fun z=>Qap
          (dA (mA I J₀ (invFunOn J₀ I) (Qad J₀) q₀ n j) z)) :=by
  have hqi: Integrable q₀:=by
    rw [← dD hq₀ hq₀s]
    exact vB hq o
  have hD: ∀ x ∈ I,QbE J₀ (Qad J₀ x) I x:=
    fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hmi:=qF hJ hIo hinj hd hqm n j
  have hii:=yD hIo.measurableSet
    (nB hJ hIo hd).measurableSet hD hinj
    (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hqi hn hjn
  exact iG
    (AddCircle.measurable_mk'.comp ((measurable_const.add (hj.const_mul _)).div_const n))
    hq (wA hmi hii) hq0
    (sD (aH hq00 hn.le j))
    (gQ hq hqm hq₀ hq₀s hqs hj hJ hJe hIo hinj hd hn hjn)
lemma vZ (J: Qaa→ ℝ) (n: ℝ) (j: ℤ) (a: Qaa) :
    j • (((1+J a/n)/n: ℝ) : Qaa) =
      ((((j:ℝ)+((j:ℝ)/n)*J a)/n: ℝ) : Qaa) :=by
  rw [← Qdb]
  congr 1
  simp only [QcM]
  ring
lemma rO {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    {B: Qaa × Qaa→ ℂ}
    (hq: Integrable q Qaf) (hqmeas: Qai q) (hqm: Qai q₀)
    (hB: ∀ p, ‖B p‖^2= q p.1) (hq00: ∀ x,0≤ q₀ x)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x: Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x: Qaa) = J₀ x)
    (hIo: Qat I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n: ℝ} {j: ℤ} (hn: 0 < n) (hjn: j ≠ 0) :
    zA (fun a=>(((1+J a/n)/n:ℝ):Qaa)) j B=
      AddCircle.haarAddCircle.withDensity
        (fun z=>Qap
          (dA (mA I J₀ (invFunOn J₀ I) (Qad J₀) q₀ n j) z)) :=by
  have hσ: Qai (fun a=>(((1+J a/n)/n:ℝ):Qaa)) :=
    AddCircle.measurable_mk'.comp ((measurable_const.add (hj.div_const n)).div_const n)
  rw [uH hσ hqmeas hB]
  simp_rw [vZ]
  exact mK hq hqm
    (fun a=>(hB (a,0)) ▸ Qaq _) hq00 hq₀ hq₀s hqs hj hJ hJe hIo hinj hd hn
    (by exact_mod_cast hjn)
lemma nH
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {A: Qaa × Qaa→ ℂ}
    {J: Qaa→ ℝ} {J₀: ℝ→ ℝ} {o: ℝ} {I: Set ℝ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A)
    (hψs: ∀ x ∈ Ioc o (o+1),ψ (x:Qaa) ≠ 0→ x ∈ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qat I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n: ℕ} {j: ℤ} (hn: 0 < n) (hjn: j ≠ 0) :
    zA (fun a=>(((1+J a/n)/n:ℝ):Qaa)) j
      (uA ψ χ m H A n j) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qap
        (dA (mA I J₀ (invFunOn J₀ I) (Qad J₀)
          (pA o (yA ψ χ
            (fun n j=>iA m (H n) A j) n j)) n j) z)) :=by
  let C n j:=iA m (H n) A j
  let q:=yA ψ χ C n j
  have hC n j: Qac (C n j) :=iB (hH n) hA j
  have hq: Qac q:=
    ((hψ.pow 2).mul ((hχ.comp (continuous_const.prodMk QaI)).pow 2)).mul
      ((hC n j).norm.pow 2)
  have hqs: support (pA o q) ⊆ Ioc o (o+1) ∩ I:=by
    intro x hx
    have hxI: x ∈ Ioc o (o+1) :=by
      by_contra hh
      exact hx (by simp [pA,hh])
    refine ⟨hxI,hψs x hxI ?_⟩
    intro hz
    exact hx (by simp [pA,hxI,q,yA,hz])
  exact rO
    (lF hψ hχ hC n j) hq.measurable
    (eJ hq.measurable o)
    (lU ψ χ m H A n j)
    (vH (tG ψ χ C n j) o)
    (fun _ hx=>by simp only [pA,indicator_of_mem hx]; rfl)
    (hqs.trans inter_subset_left) (hqs.trans inter_subset_right)
    hj hJ hJe hIo hinj hd (by exact_mod_cast hn) hjn
lemma gV {A B: Qaa × Qaa→ ℂ}
    (hA: Qac A) (hB: Qac B)
    {φ: Qaa→ Qaa} (hφ: Qac φ) {m k: ℤ}
    (hdisj: m= k→ Qce (support A) (support B)) (n: ℤ) :
    (∫ x: aA,Qav ℂ (oA m A x)*oA k B (iC φ n x)
      ∂bA) = 0:=by
  let B' : Qaa × Qaa→ ℂ:=fun p=>Qaj n (k • φ p.1)*B p
  have hb' : Qac B' :=
    ((Qaj n).continuous.comp ((hφ.comp Qaz).const_smul k)).mul hB
  have he (x: aA) : oA k B (iC φ n x) = oA k B' x:=by
    rw [uJ]
    dsimp [oA,B']
    ring
  simp_rw [he]
  rw [xO hA hb']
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
lemma zN {ι: Type*} [QaG ι]
    (m: ι→ ℤ) (A: ι→ Qaa × Qaa→ ℂ)
    (hA: ∀ i,Qac (A i)) {φ: Qaa→ Qaa} (hφ: Qac φ)
    (hd: ∀ i j,i ≠ j→ m i= m j→ Qce (support (A i)) (support (A j)))
    (n: ℤ) :
    (∫ x: aA,Qav ℂ (∑ i,oA (m i) (A i) x)*
        (∑ i,oA (m i) (A i) (iC φ n x)) ∂bA) =
      ∑ i, ∫ z,Qaj n z ∂zA φ (m i) (A i) :=by
  classical
  have ht: Qac (iC φ n) :=
    (continuous_fst.add ((hφ.comp (continuous_fst.comp QaU)).const_smul n)).prodMk
      QaU
  have hc (i j: ι) : Qac (fun x: aA=>
      Qav ℂ (oA (m i) (A i) x)*oA (m j) (A j) (iC φ n x)) :=
    (Complex.continuous_conj.comp (qD (hA i))).mul
      ((qD (hA j)).comp ht)
  have hi (i j: ι) : Integrable (fun x: aA=>
      Qav ℂ (oA (m i) (A i) x)*oA (m j) (A j) (iC φ n x)) bA:=
    (hc i j).integrable_of_hasCompactSupport (Qao _)
  simp_rw [map_sum,Finset.sum_mul,Qdt]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hi i j))]
  apply Qbt rfl
  intro i _
  rw [integral_finsetSum _ (fun j _=>hi i j),Finset.sum_eq_single i]
  · exact (sW hφ (hA i) (m i) n).symm
  · intro j _ hji
    exact gV (hA i) (hA j) hφ (hd i j hji.symm) n
  · intro hi
    exact (hi (Finset.mem_univ i)).elim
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
lemma iV {q r: ℝ→ ℝ} (hq: Qai q) (hr: Qai r)
    (hqi: Integrable q) (hri: Integrable r) :
    dA (fun x=>q x+r x) =ᵐ[Qaf]
      fun z=>dA q z+dA r z:=by
  apply (wA (hq.add hr) (hqi.add hri)).ae_eq_of_withDensityᵥ_eq
    ((wA hq hqi).add (wA hr hri))
  rw [← jC (hq.add hr) (hqi.add hri),
    withDensityᵥ_add hqi hri,
    withDensityᵥ_add (wA hq hqi) (wA hr hri)]
  have he:=map_add (VectorMeasure.mapGm (fun x: ℝ=>(x:Qaa)))
    (volume.withDensityᵥ q) (volume.withDensityᵥ r)
  change (volume.withDensityᵥ q+volume.withDensityᵥ r).map _=
    (volume.withDensityᵥ q).map _+(volume.withDensityᵥ r).map _ at he
  rw [he,jC hq hqi,jC hr hri]
lemma mI {ι: Type*} (S: Finset ι) (q: ι→ ℝ→ ℝ)
    (hq: ∀ i ∈ S,Qai (q i)) (hqi: ∀ i ∈ S,Integrable (q i)) :
    dA (fun x=> ∑ i ∈ S,q i x) =ᵐ[Qaf]
      fun z=> ∑ i ∈ S,dA (q i) z:=by
  classical
  induction S using Finset.induction_on with
  | empty=>
    filter_upwards [] with z
    simp [dA,gD,AddCircle.liftIoc,Set.domRestrict]
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    have hh:=iV (hq i (Finset.mem_insert_self i S))
      (QeC S (fun j hj=>hq j (QdZ hj)))
      (hqi i (Finset.mem_insert_self i S))
      (integrable_finsetSum S (fun j hj=>hqi j (QdZ hj)))
    have ht:=ih (fun j hj=>hq j (QdZ hj))
      (fun j hj=>hqi j (QdZ hj))
    filter_upwards [hh,ht] with z hz ht
    rw [hz,ht]
lemma aW {p: Qaa→ ℝ} (hp: Qai p)
    (hp0: ∀ z,0≤ p z) (v: Qaa→ ℂ) :
    (∫ z,v z ∂AddCircle.haarAddCircle.withDensity (fun z=>Qap (p z))) =
      ∫ z, (p z:ℂ)*v z ∂Qaf:=by
  rw [Qds hp.ennreal_ofReal
    (by filter_upwards [] with z; finiteness)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [Qbj (hp0 z),Complex.real_smul]
lemma fJ
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {A: Qaa × Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A) (n: ℕ) (j: ℤ) :
    Qac (uA ψ χ m H A n j) :=by
  unfold uA
  exact ((((Complex.continuous_ofReal.comp hψ).comp Qaz).mul
    (Complex.continuous_ofReal.comp (hχ.comp (continuous_const.prodMk Qaz)))).mul
    ((iB (hH n) hA j).comp Qaz)).mul
      ((Qaj m).continuous.comp QaU)
theorem sO
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {A: Qaa × Qaa→ ℂ}
    {J: Qaa→ ℝ} {J₀: ℝ→ ℝ} {I: Set ℝ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A)
    (hψs: ∀ x ∈ Ioc (0:ℝ) 1,ψ (x:Qaa) ≠ 0→ x ∈ I)
    (hj: Qac J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qat I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    {n: ℕ} {S: Finset ℤ} (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) (k: ℤ) :
    let φ:=fun a=>(((1+J a/n)/n:ℝ):Qaa)
    let f:=tB m (H n) A S (fun j=>χ ((j:ℝ)/n)) ψ
    (∫ x: aA,Qav ℂ (f x)*f (iC φ k x) ∂bA) =
      ∫ z, (qA I J₀ ψ χ m H A S n z:ℂ)*Qaj k z
        ∂Qaf:=by
  classical
  dsimp only
  let φ:=fun a=>(((1+J a/n)/n:ℝ):Qaa)
  let B:=uA ψ χ m H A n
  let q:=fun j: ℤ=>mA I J₀ (invFunOn J₀ I) (Qad J₀)
    (pA 0 (yA ψ χ
      (fun n j=>iA m (H n) A j) n j)) n j
  have hφ: Qac φ:=
    (Qem 1).comp ((continuous_const.add (hj.div_const n)).div_const n)
  have hB j: Qac (B j) :=fJ hψ hχ hH hA n j
  have hreg j (hjS: j ∈ S) :=pD hJ hIo hinj hd hψ hχ
    (fun n j=>iB (m:=m) (hH n) hA j) 0 hn (hS j hjS)
  have hqm j (hjS: j ∈ S) : Qai (q j) :=(hreg j hjS).1
  have hqi j (hjS: j ∈ S) : Integrable (q j) :=(hreg j hjS).2
  have hq0 j: ∀ t,0≤ q j t:=
    aH (vH
      (tG ψ χ _ n j) 0) (QbC n) j
  have hds j (hjS: j ∈ S) : zA φ j (B j) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qap (dA (q j) z)) :=
    nH hψ hχ hH hA (by simpa using hψs) hj.measurable
      hJ hJe hIo hinj hd hn (hS j hjS)
  have hfold:=mI S q hqm hqi
  have hint j (hjS: j ∈ S) : Integrable
      (fun z=>(dA (q j) z:ℂ)*Qaj k z) Qaf:=
    (wA (hqm j hjS) (hqi j hjS)).ofReal.mul_bdd
      (Qaj k).continuous.aestronglyMeasurable
      (ae_of_all _ (fun z=>le_of_eq (QbB _)))
  have hc:=zN (fun j: S=>(j:ℤ))
    (fun j: S=>B j) (fun j=>hB j) hφ
    (fun i j hij he=>(hij (QcB he)).elim) k
  have hsum (x: aA) : (∑ j: S,oA (j:ℤ) (B j) x) =
      ∑ j ∈ S,oA j (B j) x:=Qea S (fun j=>oA j (B j) x)
  simp_rw [hsum] at hc
  rw [Qea S (fun j=> ∫ z,Qaj k z ∂zA φ j (B j))] at hc
  simp only [oP]
  change (∫ x: aA,Qav ℂ (∑ j ∈ S,oA j (B j) x)*
      (∑ j ∈ S,oA j (B j) (iC φ k x)) ∂bA) = _
  rw [hc]
  calc
    _= ∑ j ∈ S, ∫ z, (dA (q j) z:ℂ)*Qaj k z
        ∂Qaf:=by
      apply Qbt rfl
      intro j hjS
      rw [hds j hjS]
      exact aW (dG (hqm j hjS))
        (sD (hq0 j)) (Qaj k)
    _= ∫ z, (∑ j ∈ S, (dA (q j) z:ℂ))*Qaj k z
        ∂Qaf:=by
      simp_rw [Finset.sum_mul]
      exact (integral_finsetSum _ hint).symm
    _= _:=by
      apply integral_congr_ae
      filter_upwards [hfold] with z hz
      change (∑ j ∈ S, (dA (q j) z:ℂ))*Qaj k z=
        (dA (fun t=> ∑ j ∈ S,q j t) z:ℂ)*Qaj k z
      rw [hz,Complex.ofReal_sum]
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
lemma gJ {J q: ℝ→ ℝ} {I: Set ℝ} :
    support (kA I J (invFunOn J I) (Qad J) q) ⊆ J '' Qam q:=by
  intro y hy
  have hyI: y ∈ J '' I:=by
    by_contra hh
    exact hy (by simp [kA,hh])
  have hx:=invFunOn_pos hyI
  refine ⟨invFunOn J I y,Qau q ?_,hx.2⟩
  intro hq
  exact hy (by simp [kA,hyI,hq])
lemma fO {J q: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qac J) (hq: Qak q) :
    Qak (kA I J (invFunOn J I) (Qad J) q) :=by
  apply QcA (hq.image hJ)
  intro y hy
  exact notMem_support.mp (fun hh=>hy (gJ hh))
lemma pP {J q: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hq: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) q) (hc: Qak q)
    (hs: Qam q ⊆ I) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (kA I J (invFunOn J I) (Qad J) q) :=by
  classical
  let g:=invFunOn J I
  have hM: QaN (J '' Qam q) :=hc.image hJ.continuous
  have hD: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Qad J) :=hJ.deriv'
  rw [Qdy]
  intro y
  by_cases hy: y ∈ J '' Qam q
  · obtain ⟨x,hx,rfl⟩ :=hy
    have hxI:=hs hx
    have hyI: J x ∈ J '' I:=mem_image_of_mem J hxI
    have hg:=mD hJ hIo hinj hxI
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hxI)
    have hge: g (J x) = x:=hinj (invFunOn_pos hyI).1 hxI (invFunOn_pos hyI).2
    have hden: Qco ℝ ((⊤:ℕ∞):Qae ℕ∞)
        (fun y=> |Qad J (g y)|) (J x) :=
      (contDiffAt_abs (by simpa only [hge] using hd x hxI)).comp (J x)
        (hD.contDiffAt.comp (J x) hg)
    have hquot:=(hq.contDiffAt.comp (J x) hg).div hden
      (by simpa only [hge] using abs_ne_zero.mpr (hd x hxI))
    apply hquot.congr_of_eventuallyEq
    filter_upwards [(nB hJ hIo hd).mem_nhds hyI] with z hz
    simp only [kA,indicator_of_mem hz,g]
    rfl
  · apply (Qdl (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact notMem_support.mp (fun hh=>hz (gJ hh))
lemma cK {J q: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hq: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) q) (hc: Qak q)
    (hs: Qam q ⊆ I) (n j: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (mA I J (invFunOn J I) (Qad J) q n j) :=by
  have hmul: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=>n*q x) :=contDiff_const.mul hq
  have hcs: Qak (fun x=>n*q x) :=hc.mul_left
  have hs' : Qam (fun x=>n*q x) ⊆ I:=tsupport_mul_subset_right.trans hs
  have hh:=pP hJ hIo hinj hd hmul hcs hs'
  unfold mA sB
  exact contDiff_const.mul (hh.comp ((contDiff_const.mul Qbn).sub QaW |>.div_const _))
lemma pJ {J q: ℝ→ ℝ} {I: Set ℝ}
    (hJ: Qac J) (hc: Qak q) {n j: ℝ} (hn: n ≠ 0) (hj: j ≠ 0) :
    Qak (mA I J (invFunOn J I) (Qad J) q n j) :=by
  have hh:=fO (I:=I) hJ (hc.mul_left (f:=fun _=>n))
  let e: ℝ ≃ₜ ℝ:=(Homeomorph.mulLeft₀ n hn).trans (Homeomorph.addRight (-j))
  let e' : ℝ ≃ₜ ℝ:=e.trans (Homeomorph.mulRight₀ (n/j) (div_ne_zero hn hj))
  have he (t: ℝ) : e' t= (n*t-j)/(j/n) :=by
    dsimp [e',e]
    field_simp
    ring
  have hc' :=hh.comp_homeomorph e'
  have heq: mA I J (invFunOn J I) (Qad J) q n j=
      fun t=> |j/n|⁻¹ * kA I J (invFunOn J I) (Qad J) (fun x=>n*q x) (e' t) :=by
    funext t
    rw [he]
    rfl
  rw [heq]
  exact hc'.mul_left
lemma fS {q: ℝ→ ℝ} (hc: Qak q) :
    gD q= dF q:=by
  funext x
  obtain ⟨R,hR⟩ :=hc.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ :=QcK (R+|x|+1)
  have hs: support (fun k: ℤ=>q (x+k)) ⊆ (Qcw (-(N:ℤ)) N: Set ℤ) :=by
    intro k hk
    have hr:=hR (x+k) (Qau q hk)
    have hh: |(k:ℝ)| < N:=by
      have ha:=abs_sub_le (x+(k:ℝ)) 0 x
      simp only [QaL,Qcz,abs_neg,add_sub_cancel_left,Qar] at hr ha
      linarith
    have hab:=abs_lt.mp hh
    simp only [Finset.mem_coe,QcL]
    constructor
    · exact_mod_cast (by linarith: -(N:ℝ) ≤ (k:ℝ))
    · exact_mod_cast (by linarith: (k:ℝ) ≤ (N:ℝ))
  exact tsum_eq_finsum ((Finset.finite_toSet _).subset hs)
lemma cE {q: ℝ→ ℝ}
    (hq: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) q) (hc: Qak q) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>dA q (x:Qaa)) :=by
  have he: (fun x: ℝ=>dA q (x:Qaa)) = dF q:=by
    funext x
    rw [gU]
    exact QcC (fS hc) x
  rw [he]
  exact nG hq hc
def fE (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) (x: ℝ) : ℝ:=
  ψ₀ x^2*χ ((j:ℝ)/n) x^2*‖iA m (H n) A j x‖^2
lemma xE (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) :
    Qam (fE ψ₀ χ m H A n j) ⊆ Qam ψ₀:=by
  apply closure_mono
  intro x hx hz
  exact hx (by simp [fE,hz])
lemma yE {ψ₀: ℝ→ ℝ} (hc: Qak ψ₀)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) :
    Qak (fE ψ₀ χ m H A n j) :=
  hc.of_isClosed_subset Qdd (xE ψ₀ χ m H A n j)
lemma bL {ψ₀: ℝ→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ}
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀)
    (hχ: rB χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (n: ℕ) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fE ψ₀ χ m H A n j) :=by
  have hχ' : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>χ ((j:ℝ)/n) x) :=hχ.comp (contDiff_const.prodMk Qbn)
  exact ((hψ.pow 2).mul (hχ'.pow 2)).mul
    ((tH (hHl n) (hH n) hA j).norm_sq (𝕜:= ℂ))
lemma lN {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qam ψ₀ ⊆ Ioc (0:ℝ) (0+1)) :
    pA 0 (yA ψ χ
      (fun n j=>iA m (H n) A j) n j) =
      fE ψ₀ χ m H A n j:=by
  apply dD
  · intro x hx
    simp only [yA,fE,he x hx]
  · exact (Qau _).trans ((xE ψ₀ χ m H A n j).trans hs)
theorem zF
    {I: Set ℝ} {J: ℝ→ ℝ} {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ} {S: Finset ℤ} {n: ℕ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hc: Qak ψ₀)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qam ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχ: rB χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>qA I J ψ χ m H A S n x) :=by
  unfold qA
  simp_rw [lN χ m H A n _ he (hs.trans inter_subset_left)]
  apply cE
  · apply Qdz
    intro j hj
    exact cK hJ hIo hinj hd
      (bL hψ hχ hHl hH hA n j)
      (yE hc χ m H A n j)
      ((xE ψ₀ χ m H A n j).trans (hs.trans inter_subset_right)) n j
  · have hh (j: ℤ) (hj: j ∈ S) : Qak
        (mA I J (invFunOn J I) (Qad J)
          (fE ψ₀ χ m H A n j) n j) :=
      pJ hJ.continuous
        (yE hc χ m H A n j)
        (by exact_mod_cast hn.ne') (by exact_mod_cast hS j hj)
    convert HasCompactSupport.finset_sum hh using 1
    all_goals first | rfl | (funext t; exact (Finset.sum_apply _ _ _).symm) | infer_instance
lemma cD {Y: Type*} [Qcv Y]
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
lemma qJ
    {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf) (hqm: Qai q₀)
    (hq0: ∀ a,0≤ q a) (hq00: ∀ x,0≤ q₀ x)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x:Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qat I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0) :
    (AddCircle.haarAddCircle.withDensity (fun a=>Qap (q a))).map
        (fun a=>(J a:Qaa)) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qap
        (dA (kA I J₀ (invFunOn J₀ I) (Qad J₀) q₀) z)) :=by
  let w:=kA I J₀ (invFunOn J₀ I) (Qad J₀) q₀
  have hqi: Integrable q₀:=by
    rw [← dD hq₀ hq₀s]
    exact vB hq o
  have hD: ∀ x ∈ I,QbE J₀ (Qad J₀ x) I x:=
    fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hIm:=(nB hJ hIo hd).measurableSet
  have hwi: Integrable w:=eE hIo.measurableSet hIm hD hinj
    (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hqi.integrableOn
  have hwm: Qai w:=mF hJ hIo hinj hd hqm
  have hmap:=fH hq hq₀ hq₀s hqs hj hJ.continuous.measurable hJe
    hIo.measurableSet hIm hD hinj (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd
  apply iG (AddCircle.measurable_mk'.comp hj) hq
    (wA hwm hwi) hq0
    (sD (gH hq00))
  rw [← jC hwm hwi,← hmap]
  exact (pI _ hj QbF).symm
lemma aE {A: ℝ→ ℂ} {J: ℝ→ ℝ} {C I: Set ℝ}
    (hIC: I ⊆ C) (hi: InjOn J C) (hs: support A ⊆ I) :
    cA C J A= cA I J A:=by
  have h:=uE (Ω:=Unit) hIC hi (fun _=>hs)
  funext s
  have hh:=QcC h (s,())
  exact hh
theorem sL
    {A: Qaa × Qaa→ ℂ} {A₀: ℝ→ ℂ}
    {v: Qaa→ ℝ} {V: ℝ→ ℝ} {m c: ℤ} {o: ℝ} {C I: Set ℝ}
    (hA: Qac A) (hA₀: Qac A₀)
    (hmod: ∀ u a, ‖A (u,a)‖ = ‖A (u,0)‖)
    (hAe: ∀ x ∈ Ioc o (o+1),A ((x:Qaa),0) = A₀ x)
    (has: support A₀ ⊆ Ioc o (o+1)) (hAs: support A₀ ⊆ I)
    (hv: Qai v) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVe: ∀ x ∈ I,v (x:Qaa) = V x)
    (hIo: Qat I) (hIC: I ⊆ C) (hinj: InjOn (fun x=>(m:ℝ)*V x) C)
    (hd: ∀ x ∈ I,Qad (fun x=>(m:ℝ)*V x) x ≠ 0) :
    zA (fun a=>((v a-c:ℝ):Qaa)) m A=
      AddCircle.haarAddCircle.withDensity (fun z=>Qap
        (dA (cA C (fun x=>(m:ℝ)*V x) A₀) z)) :=by
  have hqc: Qac (fun u: Qaa=> ‖A (u,0)‖^2) :=
    ((hA.comp (continuous_id.prodMk Qbi)).norm.pow 2)
  have hps:=uH
    (φ:=fun a=>(((v a-(c:ℝ)) : ℝ):Qaa)) (j:=m) (B:=A)
    (q:=fun u=> ‖A (u,0)‖^2)
    (AddCircle.measurable_mk'.comp (hv.sub Qeb)) hqc.measurable
    (fun p=>by rw [hmod])
  rw [hps]
  have hmode (a: Qaa) : m • ((v a-c:ℝ):Qaa) = ((m:ℝ)*v a:Qaa) :=by
    rw [← Qdb]
    simp only [QcM]
    rw [QbJ]
    have he: ((m:ℝ)*(c:ℝ):Qaa) = 0:=by
      rw [← Int.cast_mul]
      exact (QdJ 1).mpr ⟨m*c,by simp⟩
    rw [Qcf,he,QaL]
  simp_rw [hmode]
  rw [aE hIC hinj hAs]
  apply qJ (q₀:=fun x=> ‖A₀ x‖^2)
    (hqc.integrable_of_hasCompactSupport (Qao _))
    ((hA₀.norm.pow 2).measurable) (fun _=>Qaq _) (fun _=>Qaq _)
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
lemma lR
    {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} [SFinite μ] [SFinite ν]
    {q: X × Y→ ℝ≥0∞} (hq: Qai q) :
    ((μ.prod ν).withDensity q).map Qci=
      μ.withDensity (fun x=> ∫⁻ y,q (x,y) ∂ν) :=by
  ext s hs
  rw [Measure.map_apply Qba hs,withDensity_apply _ (Qba hs),
    withDensity_apply _ hs,← lintegral_indicator (Qba hs),
    ← lintegral_indicator hs,lintegral_prod _ (hq.indicator (Qba hs)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx: x ∈ s
  · simp only [QeD hx]
    apply lintegral_congr
    intro y
    exact QeD (show (x,y) ∈ Qci ⁻¹' s from hx) q
  · simp only [QeE hx]
    have hz (y: Y) : ((Qci ⁻¹' s).indicator q) (x,y) = 0:=
      QeE (show (x,y) ∉ Qci ⁻¹' s from hx) q
    simp only [hz,lintegral_zero]
lemma wF {A: Qaa × Qaa→ ℂ}
    (hA: Qac A) :
    Qac (fun u=> ∫ a, ‖A (u,a)‖^2 ∂Qaf) :=by
  have hc: Qac (uncurry (fun (u a: Qaa) => ‖A (u,a)‖^2)) :=hA.norm.pow 2
  simpa only [setIntegral_univ] using
    QcS (X:=Qaa) (Y:=Qaa)
      (μ:=Qaf) hc QbP
lemma qP {φ: Qaa→ Qaa}
    {A: Qaa × Qaa→ ℂ} {m: ℤ}
    (hφ: Qai φ) (hA: Qac A) :
    zA φ m A=
      (AddCircle.haarAddCircle.withDensity (fun u=>Qap
        (∫ a, ‖A (u,a)‖^2 ∂Qaf))).map (fun u=>m • φ u) :=by
  unfold zA nA
  change Measure.map ((fun u=>m • φ u) ∘ Qci) _= _
  rw [← Measure.map_map (show Qai (fun u=>m • φ u) from hφ.const_smul m) Qba,
    lR (q:=fun p=>Qap (‖A p‖^2))
      (by simpa only [Pi.pow_apply] using (hA.norm.pow 2).measurable.ennreal_ofReal)]
  congr 2
  funext u
  exact (ofReal_integral_eq_lintegral_ofReal
    (((hA.comp (continuous_const.prodMk QaI)).norm.pow 2).integrable_of_hasCompactSupport
      (Qao _)) (ae_of_all _ (fun a=>Qaq _))).symm
lemma mN {Ω: Type*} [Qas Ω] {ν: Measure Ω}
    (I: Set ℝ) (J g D: ℝ→ ℝ) (q: ℝ × Ω→ ℝ) (s: ℝ) :
    kA I J g D (fun u=> ∫ a,q (u,a) ∂ν) s=
      ∫ a,kA I J g D (fun u=>q (u,a)) s ∂ν:=by
  classical
  unfold kA
  by_cases hs: s ∈ J '' I
  · simp only [QeD hs,integral_div]
  · simp only [QeE hs,integral_zero]
theorem mU
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {v: Qaa→ ℝ} {V: ℝ→ ℝ} {m c: ℤ} {o: ℝ} {C I: Set ℝ}
    (hA: Qac A) (hA₀: Qac A₀.uncurry)
    (hAe: ∀ a x,x ∈ Ioc o (o+1) → A ((x:Qaa),a) = A₀ a x)
    (has: ∀ a,support (A₀ a) ⊆ Ioc o (o+1)) (hAs: ∀ a,support (A₀ a) ⊆ I)
    (hv: Qai v) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVe: ∀ x ∈ I,v (x:Qaa) = V x)
    (hIo: Qat I) (hIC: I ⊆ C) (hinj: InjOn (fun x=>(m:ℝ)*V x) C)
    (hd: ∀ x ∈ I,Qad (fun x=>(m:ℝ)*V x) x ≠ 0) :
    zA (fun a=>((v a-c:ℝ):Qaa)) m A=
      AddCircle.haarAddCircle.withDensity (fun z=>Qap
        (dA (fun s=> ∫ a,cA C (fun x=>(m:ℝ)*V x)
          (A₀ a) s ∂Qaf) z)) :=by
  let q: Qaa→ ℝ:=fun u=> ∫ a, ‖A (u,a)‖^2 ∂Qaf
  let q₀: ℝ→ ℝ:=fun x=> ∫ a, ‖A₀ a x‖^2 ∂Qaf
  have hqc: Qac q:=wF hA
  have hq₀c: Qac q₀:=by
    have hc: Qac (uncurry (fun (x: ℝ) (a: Qaa) => ‖A₀ a x‖^2)) :=
      (hA₀.comp Qcm).norm.pow 2
    simpa only [q₀,setIntegral_univ] using
      QcS (X:= ℝ) (Y:=Qaa)
        (μ:=Qaf) hc QbP
  have hs (K: Set ℝ) (hK: ∀ a,support (A₀ a) ⊆ K) : support q₀ ⊆ K:=by
    intro x hx
    by_contra hnot
    apply hx
    have hz (a: Qaa) : A₀ a x= 0:=by
      by_contra hn
      exact hnot (hK a hn)
    simp only [q₀,hz,norm_zero,zero_pow (by decide: 2 ≠ 0),integral_zero]
  have hmap:=qP (m:=m) (A:=A)
    (φ:=fun a=>(((v a-(c:ℝ)) : ℝ):Qaa))
    (AddCircle.measurable_mk'.comp (hv.sub Qeb)) hA
  rw [hmap]
  have hmode (a: Qaa) : m • ((v a-c:ℝ):Qaa) =
      (((m:ℝ)*v a:ℝ):Qaa) :=by
    rw [← Qdb]
    simp only [QcM]
    rw [QbJ]
    have he: ((m:ℝ)*(c:ℝ):Qaa) = 0:=by
      rw [← Int.cast_mul]
      exact (QdJ 1).mpr ⟨m*c,by simp⟩
    rw [Qcf,he,QaL]
  simp_rw [hmode]
  have hb: kA I (fun x=>(m:ℝ)*V x)
      (invFunOn (fun x=>(m:ℝ)*V x) I) (Qad (fun x=>(m:ℝ)*V x)) q₀=
      fun s=> ∫ a,cA C (fun x=>(m:ℝ)*V x) (A₀ a) s
        ∂Qaf:=by
    funext s
    rw [show q₀= fun x=> ∫ a, ‖A₀ a x‖^2 ∂Qaf from rfl,
      mN (q:=fun p: ℝ × Qaa=> ‖A₀ p.2 p.1‖^2)]
    apply integral_congr_ae
    filter_upwards [] with a
    exact QcC (aE hIC hinj (hAs a)).symm s
  rw [← hb]
  exact qJ
    (hqc.integrable_of_hasCompactSupport (Qao _))
    hq₀c.measurable (fun _=>integral_nonneg (fun _=>Qaq _))
    (fun _=>integral_nonneg (fun _=>Qaq _))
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
lemma nU
    {q: Qaa→ ℝ} {q₀ J₀: ℝ→ ℝ}
    {J: Qaa→ ℝ} {o: ℝ} {I: Set ℝ}
    (hq: Integrable q Qaf) (hqm: Qai q₀)
    (hq₀: ∀ x ∈ Ioc o (o+1),q (x:Qaa) = q₀ x)
    (hq₀s: support q₀ ⊆ Ioc o (o+1)) (hqs: support q₀ ⊆ I)
    (hj: Qai J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qat I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0) :
    Integrable (dA (kA I J₀ (invFunOn J₀ I) (Qad J₀) q₀))
      Qaf∧
    (AddCircle.haarAddCircle.withDensityᵥ q).map (fun a=>(J a:Qaa)) =
      AddCircle.haarAddCircle.withDensityᵥ
        (dA (kA I J₀ (invFunOn J₀ I) (Qad J₀) q₀)) :=by
  let w:=kA I J₀ (invFunOn J₀ I) (Qad J₀) q₀
  have hqi: Integrable q₀:=by
    rw [← dD hq₀ hq₀s]
    exact vB hq o
  have hD: ∀ x ∈ I,QbE J₀ (Qad J₀ x) I x:=
    fun x _=>(hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hIm:=(nB hJ hIo hd).measurableSet
  have hwi: Integrable w:=eE hIo.measurableSet hIm hD hinj
    (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd hqi.integrableOn
  have hwm: Qai w:=mF hJ hIo hinj hd hqm
  have hmap:=fH hq hq₀ hq₀s hqs hj hJ.continuous.measurable hJe
    hIo.measurableSet hIm hD hinj (fun _ hx=>hinj.leftInvOn_invFunOn hx) hd
  refine ⟨wA hwm hwi,?_⟩
  rw [← jC hwm hwi,← hmap]
  exact (pI _ hj QbF).symm
theorem iH
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {v: Qaa→ ℝ} {V: ℝ→ ℝ} {m: ℤ} {o: ℝ} {C I: Set ℝ}
    (hA: Qac A) (hA₀: Qac A₀.uncurry)
    (hAe: ∀ a x,x ∈ Ioc o (o+1) → A ((x:Qaa),a) = A₀ a x)
    (has: ∀ a,support (A₀ a) ⊆ Ioc o (o+1)) (hAs: ∀ a,support (A₀ a) ⊆ I)
    (hv: Qai v) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVe: ∀ x ∈ I,v (x:Qaa) = V x)
    (hIo: Qat I) (hIC: I ⊆ C) (hinj: InjOn (fun x=>(m:ℝ)*V x) C)
    (hd: ∀ x ∈ I,Qad (fun x=>(m:ℝ)*V x) x ≠ 0) :
    let p:=dA (fun s=> ∫ a,cA C (fun x=>(m:ℝ)*V x)
      (A₀ a) s ∂Qaf)
    Integrable p Qaf∧
      (AddCircle.haarAddCircle.withDensityᵥ (fun u=> ∫ a, ‖A (u,a)‖^2
        ∂Qaf)).map (fun u=>(((m:ℝ)*v u: ℝ):Qaa)) =
          AddCircle.haarAddCircle.withDensityᵥ p:=by
  dsimp only
  let q: Qaa→ ℝ:=fun u=> ∫ a, ‖A (u,a)‖^2 ∂Qaf
  let q₀: ℝ→ ℝ:=fun x=> ∫ a, ‖A₀ a x‖^2 ∂Qaf
  have hqc: Qac q:=wF hA
  have hq₀c: Qac q₀:=by
    have hc: Qac (uncurry (fun (x: ℝ) (a: Qaa) => ‖A₀ a x‖^2)) :=
      (hA₀.comp Qcm).norm.pow 2
    simpa only [q₀,setIntegral_univ] using
      QcS (X:= ℝ) (Y:=Qaa)
        (μ:=Qaf) hc QbP
  have hs (K: Set ℝ) (hK: ∀ a,support (A₀ a) ⊆ K) : support q₀ ⊆ K:=by
    intro x hx
    by_contra hnot
    apply hx
    have hz (a: Qaa) : A₀ a x= 0:=by
      by_contra hn
      exact hnot (hK a hn)
    simp only [q₀,hz,norm_zero,zero_pow (by decide: 2 ≠ 0),integral_zero]
  have hb: kA I (fun x=>(m:ℝ)*V x)
      (invFunOn (fun x=>(m:ℝ)*V x) I) (Qad (fun x=>(m:ℝ)*V x)) q₀=
      fun s=> ∫ a,cA C (fun x=>(m:ℝ)*V x) (A₀ a) s
        ∂Qaf:=by
    funext s
    rw [show q₀= fun x=> ∫ a, ‖A₀ a x‖^2 ∂Qaf from rfl,
      mN (q:=fun p: ℝ × Qaa=> ‖A₀ p.2 p.1‖^2)]
    apply integral_congr_ae
    filter_upwards [] with a
    exact QcC (aE hIC hinj (hAs a)).symm s
  rw [← hb]
  exact nU
    (hqc.integrable_of_hasCompactSupport (Qao _))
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
lemma zW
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
      (hA.comp (continuous_const.prodMk QaI)).norm.pow 2
    have hap: Qac (fun a=> ‖(ψ a:ℂ)*A (u,a)‖^2) :=
      ((Complex.continuous_ofReal.comp hψc).mul
        (hA.comp (continuous_const.prodMk QaI))).norm.pow 2
    have hc: Qac (fun a=> ‖A (u,a)‖^2-‖(ψ a:ℂ)*A (u,a)‖^2) :=ha.sub hap
    have he (a: Qaa) : ‖A (u,a)‖^2-‖(ψ a:ℂ)*A (u,a)‖^2=
        (1-ψ a^2)*‖A (u,a)‖^2:=by
      simp only [Qay,QbL,QbK,Qar,sq_abs]
      ring
    have hz (a: Qaa) : 0≤ ‖A (u,a)‖^2-‖(ψ a:ℂ)*A (u,a)‖^2:=by
      rw [he]
      exact QbN (by nlinarith [(hψ a).1,(hψ a).2]) (Qaq _)
    rw [← integral_sub (ha.integrable_of_hasCompactSupport (Qao _))
      (hap.integrable_of_hasCompactSupport (Qao _)),
      QaA (integral_nonneg hz)]
    have hbound: Qac (fun a=>B*(1-ψ a^2)) :=
      continuous_const.mul (continuous_const.sub (hψc.pow 2))
    calc
      _≤ ∫ a,B*(1-ψ a^2) ∂Qaf:=by
        apply integral_mono (hc.integrable_of_hasCompactSupport (Qao _))
          (hbound.integrable_of_hasCompactSupport (Qao _))
        intro a
        dsimp only
        rw [he,QaT B]
        exact Qaw (hAb _) (by nlinarith [(hψ a).1,(hψ a).2])
      _= D:=by rw [integral_const_mul]
  calc
    _≤ ∫ _: Qaa,D ∂Qaf:=by
      exact integral_mono_of_nonneg (ae_of_all _ (fun _=>QaF _)) (integrable_const D)
        (ae_of_all _ hd)
    _= _:=by simp [D]
theorem tO
    {A: Qaa × Qaa→ ℂ} {A₀: Qaa→ ℝ→ ℂ}
    {v: Qaa→ ℝ} {V: ℝ→ ℝ} {m: ℤ} {o: ℝ} {C I: Set ℝ}
    (hA: Qac A) (hA₀: Qac A₀.uncurry)
    (hAe: ∀ a x,x ∈ Ioc o (o+1) → A ((x:Qaa),a) = A₀ a x)
    (has: ∀ a,support (A₀ a) ⊆ Ioc o (o+1)) (hAs: ∀ a,support (A₀ a) ⊆ I)
    (hv: Qai v) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVe: ∀ x ∈ I,v (x:Qaa) = V x)
    (hIo: Qat I) (hIC: I ⊆ C) (hinj: InjOn (fun x=>(m:ℝ)*V x) C)
    (hd: ∀ x ∈ I,Qad (fun x=>(m:ℝ)*V x) x ≠ 0)
    {ψ: Qaa→ ℝ} (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    {B: ℝ} (hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B) :
    let p:=dA (fun s=> ∫ a,cA C (fun x=>(m:ℝ)*V x)
      (A₀ a) s ∂Qaf)
    let pψ:=dA (fun s=> ∫ a,cA C (fun x=>(m:ℝ)*V x)
      (fun x=>(ψ a:ℂ)*A₀ a x) s ∂Qaf)
    (∫ z, |pψ z-p z| ∂Qaf) ≤
      B*(∫ a, (1-ψ a^2) ∂Qaf) :=by
  dsimp only
  let Aψ: Qaa × Qaa→ ℂ:=fun p=>(ψ p.2:ℂ)*A p
  let A₀ψ: Qaa→ ℝ→ ℂ:=fun a x=>(ψ a:ℂ)*A₀ a x
  have hAψ: Qac Aψ:=((Complex.continuous_ofReal.comp hψc).comp QaU).mul hA
  have hA₀ψ: Qac A₀ψ.uncurry:=
    ((Complex.continuous_ofReal.comp hψc).comp Qaz).mul hA₀
  have hs (K: Set ℝ) (hK: ∀ a,support (A₀ a) ⊆ K) : ∀ a,support (A₀ψ a) ⊆ K:=by
    intro a x hx
    exact hK a (right_ne_zero_of_mul hx)
  have he: ∀ a x,x ∈ Ioc o (o+1) → Aψ ((x:Qaa),a) = A₀ψ a x:=by
    intro a x hx
    dsimp only [Aψ,A₀ψ]
    rw [hAe a x hx]
  obtain ⟨hpi,hmap⟩ :=iH hA hA₀ hAe has hAs hv hV hVe hIo hIC hinj hd
  obtain ⟨hψi,hψmap⟩ :=iH hAψ hA₀ψ he (hs _ has) (hs _ hAs)
    hv hV hVe hIo hIC hinj hd
  have hq:=wF hA
  have hqψ:=wF hAψ
  have hb:=wK
    (hqψ.integrable_of_hasCompactSupport (Qao _))
    (hq.integrable_of_hasCompactSupport (Qao _)) hψi hpi
    (AddCircle.measurable_mk'.comp (hv.const_mul (m:ℝ))) hψmap hmap
  refine hb.trans ?_
  simp only [Aψ,abs_sub_comm]
  exact zW hA hψc hψ hB hAb
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators FourierTransform
namespace PkT
lemma wZ (x y z: ℂ) :
    ‖x-z‖^2≤ 2*‖x-y‖^2+2*‖y-z‖^2:=by
  have hh: ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ :=by
    convert Qcy (x-y) (y-z) using 1
    congr 1
    ring
  have h0:=QaM (x-z)
  have h1:=QaM (x-y)
  have h2:=QaM (y-z)
  nlinarith [Qaq (‖x-y‖-‖y-z‖)]
lemma kD {H: Qaa→ Qaa} (hH: Qac H) :
    Qac (rA H) :=by
  change Qac (fun x: aA=>(x.2.1,x.2.2,x.1+(-H x.2.1)))
  exact continuous_snd.fst.prodMk (continuous_snd.snd.prodMk
    (continuous_fst.add (hH.comp continuous_snd.fst).neg))
lemma nT {ψ: Qaa→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {A: Qaa × Qaa→ ℂ}
    (hψ: Qac ψ) (hχ: Qac χ.uncurry)
    (hH: ∀ n,Qac (H n)) (hA: Qac A) (n: ℕ) (S: Finset ℤ) :
    Qac (tB m (H n) A S (fun j=>χ ((j:ℝ)/n)) ψ) :=by
  change Qac (fun x=> ∑ j ∈ S,oA j (uA ψ χ m H A n j) x)
  exact Qbw _ (fun j _=>qD
    (fJ hψ hχ hH hA n j))
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
lemma jQ {A: Qaa→ ℝ→ ℂ}
    {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ} {o: ℝ}
    (heψ: ∀ x ∈ Ioc o (o+1),ψ₀ x= ψ (x:Qaa))
    (hsψ: support ψ₀ ⊆ Ioc o (o+1)) (C: Set ℝ) (J: ℝ→ ℝ) (s: ℝ) :
    (∫ a: ℝ,eB C J
      (fun p: ℝ × ℝ=>A (p.2:Qaa) p.1) ψ₀ (a,s)) =
      ∫ a,cA C J (fun x=>(ψ a:ℂ)*A a x) s ∂Qaf:=by
  let q: Qaa→ ℝ:=fun a=>ψ a^2*cA C J (A a) s
  have he: pA o q= fun a=>eB C J
      (fun p: ℝ × ℝ=>A (p.2:Qaa) p.1) ψ₀ (a,s) :=by
    apply dD
    · intro x hx
      simp only [q,eB,heψ x hx]
    · intro x hx
      apply hsψ
      intro hz
      exact hx (by simp [eB,hz])
  rw [← he,vJ]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [kP]
  simp [q,QbK,Qar,sq_abs]
lemma gS {A: Qaa × Qaa→ ℂ}
    {ψ: Qaa→ ℝ} (hψc: Qac ψ) (hψ: ∀ a,0≤ ψ a∧ ψ a≤ 1)
    {B: ℝ} (hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B) (m: ℤ) :
    (∫ x: aA, ‖oA m A x-(ψ x.2.2:ℂ)*oA m A x‖^2 ∂bA) ≤
      B*(∫ a, (1-ψ a^2) ∂Qaf) :=by
  have hc: Qac (fun x: aA=>B*(1-ψ x.2.2^2)) :=
    continuous_const.mul (continuous_const.sub ((hψc.comp continuous_snd.snd).pow 2))
  have hi:=hc.integrable_of_hasCompactSupport (μ:=bA)
    (Qao _)
  calc
    _≤ ∫ x: aA,B*(1-ψ x.2.2^2) ∂bA:=by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _=>Qaq _)) hi
      filter_upwards [] with x
      have he: ‖oA m A x-(ψ x.2.2:ℂ)*oA m A x‖^2=
          ‖A (x.2.1,x.2.2)‖^2*(1-ψ x.2.2)^2:=by
        rw [show oA m A x-(ψ x.2.2:ℂ)*oA m A x=
          (1-(ψ x.2.2:ℂ))*oA m A x by ring]
        simp only [oA,Qay,QcF,QbB,QaE]
        rw [← QcG,← Complex.ofReal_sub,QbK,Qar,
          QbL,sq_abs]
        ring
      rw [he]
      have h:=hψ x.2.2
      calc
        _≤ B*(1-ψ x.2.2)^2:=QbY (hAb _) (Qaq _)
        _≤ _:=Qaw (by nlinarith) hB
    _= _:=by
      change (∫ x: Qaa × (Qaa × Qaa),
        B*(1-ψ x.2.2^2) ∂AddCircle.haarAddCircle.prod nA) = _
      rw [integral_fun_snd (μ:=Qaf (T:=(1:ℝ))) (ν:=nA)
        (fun p: Qaa × Qaa=>B*(1-ψ p.2^2))]
      simp only [probReal_univ,Qbp]
      change (∫ x: Qaa × Qaa,B*(1-ψ x.2^2)
        ∂AddCircle.haarAddCircle.prod Qaf) = _
      rw [integral_fun_snd (μ:=Qaf (T:=(1:ℝ)))
        (ν:=Qaf) (fun a: Qaa=>B*(1-ψ a^2))]
      simp only [probReal_univ,Qbp,integral_const_mul]
lemma iS {A: Qaa × Qaa→ ℂ}
    {B: ℝ} (hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B) {δ: ℝ}
    (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) (m: ℤ) :
    (∫ x: aA, ‖oA m A x-(vA c x.2.2:ℂ)*oA m A x‖^2
      ∂bA) ≤ B*(4*δ) :=
  (gS (mC c)
    (wE c hδ) hB hAb m).trans
      (Qaw (tK c hδ hδ') hB)
lemma kM
    {A: Qaa × Qaa→ ℂ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {χ: ℝ→ Qaa→ ℝ}
    (hA: Qac A) (hH: ∀ n,Qac (H n)) (hχ: Qac χ.uncurry)
    {B: ℝ} (hB: 0≤ B) (hAb: ∀ p, ‖A p‖^2≤ B) {δ: ℝ}
    (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8) (n: ℕ) (S: Finset ℤ) :
    (∫ x: aA,
      ‖oA m A x-tB m (H n) A S (fun j=>χ ((j:ℝ)/n))
        (vA c) (rA (H n) x)‖^2 ∂bA) ≤
      8*δ*B+2*(∫ x: aA,
      ‖(vA c x.2.2:ℂ)*oA m A x-
        tB m (H n) A S (fun j=>χ ((j:ℝ)/n))
          (vA c) (rA (H n) x)‖^2 ∂bA) :=by
  let f:=oA m A
  let g:=fun x: aA=>(vA c x.2.2:ℂ)*f x
  let h:=fun x: aA=>tB m (H n) A S (fun j=>χ ((j:ℝ)/n))
    (vA c) (rA (H n) x)
  have hf: Qac f:=qD hA
  have hg: Qac g:=(Complex.continuous_ofReal.comp
    ((mC c).comp continuous_snd.snd)).mul hf
  have hh: Qac h:=
    (nT (mC c) hχ hH hA n S).comp
      (kD (hH n))
  have hi (v w: aA→ ℂ) (hv: Qac v) (hw: Qac w) :
      Integrable (fun x=> ‖v x-w x‖^2) bA:=
    ((hv.sub hw).norm.pow 2).integrable_of_hasCompactSupport (Qao _)
  have hfg:=hi f g hf hg
  have hgh:=hi g h hg hh
  calc
    _≤ ∫ x, (2*‖f x-g x‖^2+2*‖g x-h x‖^2) ∂bA:=by
      apply integral_mono (hi f h hf hh) ((hfg.const_mul 2).add (hgh.const_mul 2))
      intro x
      exact wZ (f x) (g x) (h x)
    _= 2*(∫ x, ‖f x-g x‖^2 ∂bA)+2*(∫ x, ‖g x-h x‖^2 ∂bA) :=by
      rw [integral_add (hfg.const_mul 2) (hgh.const_mul 2),integral_const_mul,integral_const_mul]
    _≤ _:=by
      have hh:=iS hB hAb c hδ hδ' m
      change (∫ x, ‖f x-g x‖^2 ∂bA) ≤ _ at hh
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
theorem rX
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
    (hχs: rB χ.uncurry)
    (hχc: Qac χ.uncurry) (hcχ: Qak χ.uncurry) (hzχ: ∀ a,χ 0 a= 0)
    (hχ: ∀ s a,0≤ χ s a∧ χ s a≤ 1)
    (hχW: ∀ s a,cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s ≠ 0→ χ s a= 1) :
    let pold:=dA (fun s=> ∫ a,cA (Icc (l-R) (u+R))
      (fun x=>(m:ℝ)*V x) (A₀ a) s ∂Qaf)
    ∃ C: ℝ,0≤ C∧ ∀ L: ℝ,0 < L→ ∀ β: ℝ,
      ∃ S: ℕ→ Finset ℤ,
        (∀ n,0 < n→ ∀ j ∈ S n,j ≠ 0) ∧
        (∀ n,0 < n→ ∀ j ∉ S n, ∀ a,χ ((j:ℝ)/n) a= 0) ∧
        ∀ η: ℝ,0 < η→ ∀ᶠ n: ℕ in atTop,
          let ψ:=vA c
          let J:=zG c L β
          let φ:=fun a=>(((1+J a/n)/n:ℝ):Qaa)
          let f:=tB m (H n) A (S n) (fun j=>χ ((j:ℝ)/n)) ψ
          let p:=qA (Ioo δ (1-δ)) (gB c L β)
            ψ χ m H A (S n) n
          (∫ x: aA, ‖oA m A x-f (rA (H n) x)‖^2 ∂bA) <
            8*δ*B+η∧
          (∫ z, |p z-pold z| ∂Qaf) < C/L+4*δ*B+η∧
          Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>p x) ∧
          (∀ k: ℤ, (∫ x: aA,Qav ℂ (f x)*f (iC φ k x) ∂bA) =
            ∫ z, (p z:ℂ)*Qaj k z ∂Qaf) ∧
          (∀ j u a, ‖uA ψ χ m H A n j (u,a)‖ =
            ‖uA ψ χ m H A n j (u,0)‖) :=by
  dsimp only
  let ψ:=vA c
  let W:=fun s a=>cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x) (A₀ a) s
  let pold:=dA (fun s=> ∫ a,W s a ∂Qaf)
  let pcut:=dA (fun s=> ∫ a,cA (Icc (l-R) (u+R))
    (fun x=>(m:ℝ)*V x) (fun x=>(ψ a:ℂ)*A₀ a x) s ∂Qaf)
  let F:=eB (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
    (fun p: ℝ × ℝ=>A₀ (p.2:Qaa) p.1) c.ψ
  have hψc:=mC c
  have hψs: Qam c.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) :=by
    intro x hx
    have hh:=c.lI hx
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  have heψ: ∀ x ∈ Ioc (0:ℝ) (0+1),c.ψ x= ψ (x:Qaa) :=by
    intro x hx
    exact (fb c hδ ⟨hx.1.le,by simpa using hx.2⟩).symm
  have hψsupport: ∀ x ∈ Ioc (0:ℝ) 1,ψ (x:Qaa) ≠ 0→ x ∈ Ioo δ (1-δ) :=by
    intro x hx hn
    rw [← heψ x (by simpa using hx)] at hn
    exact (hψs (Qau c.ψ hn)).2
  have hcut: (∫ z, |pcut z-pold z| ∂Qaf) ≤ B*(4*δ) :=by
    have hs₁: ∀ a,support (A₀ a) ⊆ Ioc o (o+1) :=by
      intro a x hx
      have hh:=hsupp a hx
      exact ⟨Qbc hlo hh.1,hh.2.trans huo⟩
    have hs₂: ∀ a,support (A₀ a) ⊆ Ioo (l-R) (u+R) :=by
      intro a x hx
      have hh:=hsupp a hx
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    have hb:=tO hAcont hAc hA hs₁ hs₂ hv hV
      (fun x _=>hVe x) Qbg Ioo_subset_Icc_self
      (aC hm hR hV hdV).1 (aC hm hR hV hdV).2
      hψc (wE c hδ) hB hAb
    exact hb.trans (Qaw (tK c hδ hδ') hB)
  have hmarg: (fun s=> ∫ a,F (a,s)) = fun s=> ∫ a,
      cA (Icc (l-R) (u+R)) (fun x=>(m:ℝ)*V x)
        (fun x=>(ψ a:ℂ)*A₀ a x) s ∂Qaf:=by
    funext s
    exact jQ heψ
      (fun x hx=>(hψs (Qau c.ψ hx)).1) _ _ s
  obtain ⟨C,hC,hsp⟩ :=kK hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hΔt Qbg
    c.xG c.eF hψs heψ hψc hχc hcχ hzχ
    (wE c hδ) hχ hχW (Q:=1) (by decide) 0
  refine ⟨C,hC,?_⟩
  intro L hL β
  have hJs:=dE c L β
  have hJc:=sH c L β
  have heJ: ∀ a ∈ Ioo δ (1-δ),gB c L β a= L*a+β:=
    fun a ha=>oF c hδ L β ⟨ha.1.le,ha.2.le⟩
  have hJinj: InjOn (gB c L β) (Ioo δ (1-δ)) :=by
    intro a ha b hb hab
    rw [heJ a ha,heJ b hb] at hab
    nlinarith
  have hJd: ∀ a ∈ Ioo δ (1-δ),Qad (gB c L β) a ≠ 0:=by
    intro a ha
    rw [qM c hδ L β ha]
    exact hL.ne'
  obtain ⟨S,hSN,hST,ht⟩ :=hsp L hL β (gB c L β) (zG c L β)
    heJ hJs hJc.measurable (fun x _=>wT c L β x)
  simp only [Nat.cast_one,QaE,QaY,inv_one,QaX] at hSN hST ht
  refine ⟨S,hSN,hST,?_⟩
  intro η hη
  have hph:=lK hm hH hA hA₀ hAc hAd hsupp
    hlo huo hlu hR hPr hV hPV hdV hHc hAcont hΔt hχc hχ
    ψ hψc (wE c hδ) hχW S hST
  have hpi (n: ℕ) (hn: 0 < n) :=iL (m:=m) hJs Qbg hJinj hJd
    hψc hχc hHc hAcont hn (hSN n hn)
  have hpcuti: Integrable pcut Qaf:=by
    have hreg:=rG hm hR hV hdV hAr
      (fun a=>(hsupp a).trans Ioc_subset_Icc_self) c.xG c.eF h0
    have hi:=rF
      ((hreg.1.comp (contDiff_snd.prodMk Qbh)).continuous)
      (hreg.2.1.comp_homeomorph (QdX ℝ ℝ))
    dsimp only [pcut]
    rw [← hmarg]
    exact wA hi.1.measurable hi.2
  have hpoldi: Integrable pold Qaf:=by
    have hs₁: ∀ a,support (A₀ a) ⊆ Ioc o (o+1) :=fun a x hx=>
      ⟨Qbc hlo (hsupp a hx).1,(hsupp a hx).2.trans huo⟩
    have hs₂: ∀ a,support (A₀ a) ⊆ Ioo (l-R) (u+R) :=by
      intro a x hx
      have hh:=hsupp a hx
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    exact (iH hAcont hAc hA hs₁ hs₂ hv hV
      (fun x _=>hVe x) Qbg Ioo_subset_Icc_self
      (aC hm hR hV hdV).1 (aC hm hR hV hdV).2).1
  have hspec:=ht (η/2) (QcD hη)
  change ∀ᶠ n: ℕ in atTop, (∫ z, |qA (Ioo δ (1-δ))
    (gB c L β) ψ χ m H A (S n) n z-dA (fun s=> ∫ a,F (a,s)) z|
      ∂Qaf) < C/L+η/2 at hspec
  rw [hmarg] at hspec
  have hHl: ∀ n: ℕ,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x=>(n:ℝ)*(Pr x+Δ n*x)) :=
    fun _=>contDiff_const.mul (hPr.add (contDiff_const.mul Qbn))
  filter_upwards [hspec,hph.eventually (eventually_lt_nhds (QcD hη)),
    eventually_gt_atTop (0:ℕ)] with n hnsp hnph hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh:=kM (m:=m) hAcont hHc hχc hB hAb c hδ hδ' n (S n)
    exact hh.trans_lt (by linarith)
  · exact (zK (hpi n hn) hpcuti hpoldi).trans_lt (by linarith)
  · exact zF hJs Qbg hJinj hJd
      c.xG c.eF (fun x hx=>(heψ x hx).symm) hψs hχs hHl hH hAs hn (hSN n hn)
  · intro k
    exact sO hψc hχc hHc hAcont hψsupport hJc hJs
      (fun x _=>wT c L β x) Qbg hJinj hJd hn (hSN n hn) k
  · exact fun _ _ _=>aL _ _ _ _ _ _ _ _ _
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
lemma oY {V: ℝ→ ℝ} (hV: Qac V) :
    Qad (fun x=> ∫ t in 0..x,V t) = V:=by
  funext x
  exact (QeM (hV.intervalIntegrable 0 x)
    hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).deriv
theorem uO {V: ℝ→ ℝ}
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
            project (qB V J 1 ((n:ℝ)⁻¹,Δ n) x) ∧
          (kB (H n) (σ n)).symm (project x) =
            project (qB V J (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
        ∀ r: ℝ, ∀ K: Set Cover,QaN K→ ∀ d: ℕ,
          QcJ
            (fun (n: ℕ) x=>QaD ℝ d (qB V J r ((n:ℝ)⁻¹,Δ n)) x)
            (fun x=>QaD ℝ d (fun y: Cover=> ![y 0+r*V (y 1),y 1,y 2]) x)
            atTop K:=by
  classical
  have hr: ∀ n: ℕ, ∃ d: ℝ, ∃ k: ℤ,
      (0 < n→ |d| ≤ (n:ℝ)⁻¹) ∧ (n:ℝ)*((∫ t in 0..1,V t)+d) = k:=by
    intro n
    by_cases hn: 0 < n
    · obtain ⟨d,k,hd,hk⟩ :=na (∫ t in 0..1,V t) hn
      exact ⟨d,k,fun _=>hd,hk⟩
    · have he: n= 0:=Nat.eq_zero_of_not_pos hn
      subst n
      exact ⟨0,0,by simp⟩
  choose Δ k hΔ hk using hr
  have hsp (n: ℕ) : Periodic (fun x=>(n:ℝ)*(V x+Δ n)) 1:=
    (cO hp hV.continuous n (Δ n) (hk n)).1
  have hsi (n: ℕ) : (∫ t in 0..1, (n:ℝ)*(V t+Δ n)) = k n:=
    (cO hp hV.continuous n (Δ n) (hk n)).2
  have hsc (n: ℕ) : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x=>(n:ℝ)*(V x+Δ n)) :=
    contDiff_const.mul (hV.add QaW)
  let H n:=rK (hsp n) (hsc n).continuous (hsi n)
  have hHe (n: ℕ) (x: ℝ) : H n (x:Qaa) =
      ((n:ℝ)*((∫ t in 0..x,V t)+Δ n*x):Qaa) :=by
    rw [show H n (x:Qaa) = (((∫ t in 0..x, (n:ℝ)*(V t+Δ n)):ℝ):Qaa) from rfl]
    congr 1
    rw [Qcg,
      QdK (hV.continuous.intervalIntegrable 0 x) Qct]
    simp only [Qet,QaL,QaC]
    ring
  refine ⟨Δ,H,hΔ,(continuous_snd.tendsto (0,0)).comp (wG hΔ),
    fun n=>zJ (hsp n) (hsc n).continuous (hsi n),hHe,?_⟩
  intro J hJp hJ
  let σ:=fun (n: ℕ) (a: Qaa) =>(((1+hJp.lift a/(n:ℝ))/(n:ℝ):ℝ):Qaa)
  have htsp (n: ℕ) : Periodic (fun a=>(n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a) 1:=by
    intro a
    dsimp only
    rw [hJp a]
  have hσ (n: ℕ) : σ n= fK (htsp n) :=by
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
    exact cR (hsp n) (htsp n) (hsc n) (hY hJ n) (hsi n)
  · intro n hn x
    change kB (H n) (σ n) (project x) =
        project (qB V J 1 ((n:ℝ)⁻¹,Δ n) x) ∧
      (kB (H n) (σ n)).symm (project x) =
        project (qB V J (-1) ((n:ℝ)⁻¹,Δ n) x)
    rw [hσ]
    have Hlift (u: ℝ) : H n (u:Qaa) =
        (((∫ t in 0..u, (n:ℝ)*(V t+Δ n)):ℝ):Qaa) :=rfl
    have hgraphs: kB (H n) (fK (htsp n)) (project x) =
          project (kH (fun u=> ∫ t in 0..u, (n:ℝ)*(V t+Δ n))
            (fun a=>(n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a) x) ∧
        (kB (H n) (fK (htsp n))).symm (project x) =
          project (wD (fun u=> ∫ t in 0..u, (n:ℝ)*(V t+Δ n))
            (fun a=>(n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a) x) :=by
      constructor
      · rw [wR]
        ext i
        fin_cases i <;> simp only [project,kH,sK,
          ← QbV,Hlift,← Qcf] <;> rfl
      · rw [pM]
        ext i
        fin_cases i <;> simp only [project,wD,sK,
          ← QbV,Hlift,← Qcf] <;> rfl
    rw [(dO (J:=J) hV.continuous hn (Δ n)).1,
      (dO (J:=J) hV.continuous hn (Δ n)).2] at hgraphs
    exact hgraphs
  · intro r K hK d
    exact jY hV hJ hΔ r hK d
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace PkT
lemma jS {α M: Type*} [DecidableEq α] [AddCommMonoid M]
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
lemma kS (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S T: Finset ℤ)
    (χ: ℤ→ Qaa→ ℝ) (ψ: Qaa→ ℝ)
    (hS: ∀ j,j ∉ S→ ∀ a,χ j a= 0) (hT: ∀ j,j ∉ T→ ∀ a,χ j a= 0) :
    tB m H A S χ ψ= tB m H A T χ ψ:=by
  funext x
  apply jS
  · intro j hj
    simp [hS j hj]
  · intro j hj
    simp [hT j hj]
lemma nK
    (I: Set ℝ) (J₀: ℝ→ ℝ) (ψ: Qaa→ ℝ)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S T: Finset ℤ) (n: ℕ)
    (hS: ∀ j,j ∉ S→ ∀ a,χ ((j:ℝ)/n) a= 0)
    (hT: ∀ j,j ∉ T→ ∀ a,χ ((j:ℝ)/n) a= 0) :
    qA I J₀ ψ χ m H A S n=
      qA I J₀ ψ χ m H A T n:=by
  unfold qA
  congr 1
  funext t
  apply jS
  · intro j hj
    simp [mA,sB,kA,
      pA,yA,hS j hj]
  · intro j hj
    simp [mA,sB,kA,
      pA,yA,hT j hj]
theorem kQ {ι: Type*}
    (χ: ι→ ℝ→ Qaa→ ℝ)
    (hc: ∀ i,Qak (χ i).uncurry) (hz: ∀ i a,χ i 0 a= 0) :
    ∃ S: ℕ→ ι→ Finset ℤ,
      (∀ n i j,j ∈ S n i→ j ≠ 0) ∧
      ∀ n,0 < n→ ∀ i j,j ∈ S n i ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0:=by
  classical
  have hex (n: ℕ) (i: ι) : ∃ S: Finset ℤ,
      (∀ j ∈ S,j ≠ 0) ∧
      (0 < n→ ∀ j,j ∈ S ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0) :=by
    by_cases hn: 0 < n
    · obtain ⟨S,hS,hS'⟩ :=aP (hc i) (hz i) n hn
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
theorem lM {ι: Type*} [QaG ι]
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
    (hχs: ∀ i,rB (χ i).uncurry)
    (hχc: ∀ i,Qac (χ i).uncurry) (hcχ: ∀ i,Qak (χ i).uncurry)
    (hzχ: ∀ i a,χ i 0 a= 0) (hχ: ∀ i s a,0≤ χ i s a∧ χ i s a≤ 1)
    (hχW: ∀ i s a,cA (Icc (l-R) (u+R)) (fun x=>(m i:ℝ)*V x)
      (A₀ i a) s ≠ 0→ χ i s a= 1) :
    ∃ Δ: ℕ→ ℝ, ∃ H: ℕ→ Qaa→ Qaa,
      (∀ n,0 < n→ |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n,Qac (H n)) ∧
      (∀ n (x: ℝ),H n (x:Qaa) =
        ((n:ℝ)*((∫ t in 0..x,V t)+Δ n*x):Qaa)) ∧
      ∃ C: ι→ ℝ, (∀ i,0≤ C i) ∧ ∀ L: ℝ,0 < L→ ∀ β: ℝ,
        let ψ:=vA c
        let J:=zG c L β
        let J₀:=gB c L β
        let σ:=fun (n: ℕ) a=>(((1+J a/n)/n:ℝ):Qaa)
        (∀ n,Smooth (kB (H n) (σ n)) ∧
          Smooth (kB (H n) (σ n)).symm∧
          MeasurePreserving (kB (H n) (σ n)) μ μ) ∧
        (∀ n,0 < n→ ∀ x: Cover,
          kB (H n) (σ n) (project x) =
            project (qB V J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
          (kB (H n) (σ n)).symm (project x) =
            project (qB V J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
        (∀ r: ℝ, ∀ K: Set Cover,QaN K→ ∀ d: ℕ,
          QcJ
            (fun (n: ℕ) x=>QaD ℝ d (qB V J₀ r ((n:ℝ)⁻¹,Δ n)) x)
            (fun x=>QaD ℝ d (fun y: Cover=> ![y 0+r*V (y 1),y 1,y 2]) x)
            atTop K) ∧
        ∃ S: ℕ→ ι→ Finset ℤ,
          (∀ n,0 < n→ ∀ i j,j ∈ S n i→ j ≠ 0) ∧
          (∀ n,0 < n→ ∀ i j,j ∉ S n i→ ∀ a,χ i ((j:ℝ)/n) a= 0) ∧
          (∀ n,0 < n→ ∀ i j,j ∈ S n i ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0) ∧
          ∀ η: ℝ,0 < η→ ∀ᶠ n: ℕ in atTop,
            0 < n∧ ∀ i,
            let f:=tB (m i) (H n) (A i) (S n i) (fun j=>χ i ((j:ℝ)/n)) ψ
            let p:=qA (Ioo δ (1-δ)) J₀ ψ (χ i) (m i) H (A i) (S n i) n
            let pold:=dA (fun s=> ∫ a,cA (Icc (l-R) (u+R))
              (fun x=>(m i:ℝ)*V x) (A₀ i a) s ∂Qaf)
            (∫ x: aA, ‖oA (m i) (A i) x-f (rA (H n) x)‖^2 ∂bA) <
              8*δ*B i+η∧
            (∫ z, |p z-pold z| ∂Qaf) < C i/L+4*δ*B i+η∧
            Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>p x) ∧
            (∀ k: ℤ, (∫ x: aA,Qav ℂ (f x)*f (iC (σ n) k x) ∂bA) =
              ∫ z, (p z:ℂ)*Qaj k z ∂Qaf) ∧
            (∀ j u a, ‖uA ψ (χ i) (m i) H (A i) n j (u,a)‖ =
              ‖uA ψ (χ i) (m i) H (A i) n j (u,0)‖) :=by
  classical
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,hgeo⟩ :=uO hp hV
  have hPr: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=> ∫ t in 0..x,V t) :=
    mE hV
  have hPV: Qad (fun x=> ∫ t in 0..x,V t) = V:=oY hV.continuous
  have hv: Qac hp.lift:=by
    apply QdL
    exact hV.continuous
  have heV (x: ℝ) : hp.lift (x:Qaa) = V x:=rfl
  have hneutral i:=rX (hm i) hHe (hA i) (hA₀ i) (hAc i) (hAd i)
    (hAr i) (hsupp i) hlo huo hlu hR hPr hV hPV hdV (h0 i) hHc (hAcont i) hΔt (hAs i)
    hv.measurable heV (hB i) (hAb i) c hδ hδ' (hχs i) (hχc i) (hcχ i) (hzχ i) (hχ i) (hχW i)
  choose C hC hrest using hneutral
  refine ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,hC,?_⟩
  intro L hL β
  dsimp only
  obtain ⟨hg,hgraph,hlimit⟩ :=hgeo (gB c L β)
    (yG c L β) (dE c L β)
  refine ⟨hg,hgraph,hlimit,?_⟩
  choose S hSN hST hgood using fun i=>hrest i L hL β
  obtain ⟨T,hTN,hTE⟩ :=kQ χ hcχ hzχ
  have hTZ n (hn: 0 < n) i j (hj: j ∉ T n i) a: χ i ((j:ℝ)/n) a= 0:=by
    by_contra hh
    exact hj ((hTE n hn i j).mpr ⟨a,hh⟩)
  refine ⟨T,fun n _ i=>hTN n i,hTZ,hTE,?_⟩
  intro η hη
  have hgall:=(Filter.eventually_all).mpr (fun i=>hgood i η hη)
  filter_upwards [eventually_gt_atTop (0:ℕ),hgall] with n hn hall
  refine ⟨hn,fun i=> ?_⟩
  have ef:=kS (m i) (H n) (A i) (S i n) (T n i)
    (fun j=>χ i ((j:ℝ)/n)) (vA c) (hST i n hn) (hTZ n hn i)
  have ep:=nK (Ioo δ (1-δ))
    (gB c L β) (vA c) (χ i) (m i) H (A i)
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
def wH (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ) (u: ℝ) : ℂ:=
  (ψ₀ u:ℂ)*(χ s (u:Qaa):ℂ)*iA m H A j (u:Qaa)
def uB (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ)
    (b: Qaa) (u: ℝ) : ℂ:=
  wH ψ₀ χ m H A s j u*Qaj m b
lemma bW {ψ₀: ℝ→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: Qaa→ Qaa} {Hl: ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ}
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hχ: rB χ.uncurry)
    (hHl: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) Hl)
    (hH: ∀ t: ℝ,H (t:Qaa) = (Hl t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (s: ℝ) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (wH ψ₀ χ m H A s j) :=by
  have hχ' : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun u: ℝ=>χ s (u:Qaa)) :=
    hχ.comp (contDiff_const.prodMk Qbn)
  exact ((Complex.ofRealCLM.contDiff.comp hψ).mul
    (Complex.ofRealCLM.contDiff.comp hχ')).mul (tH hHl hH hA j)
lemma lQ (ψ₀: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ) (b: Qaa) :
    support (uB ψ₀ χ m H A s j b) ⊆ support ψ₀:=by
  intro u hu hz
  exact hu (by simp [uB,wH,hz])
lemma mQ {C: ℝ→ ℂ}
    (hC: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) C) (m: ℤ) :
    (∀ b: Qaa,Qab ℝ 2 (fun u: ℝ=>C u*Qaj m b)) ∧
    Qac (fun p: Qaa × ℝ=>C p.2*Qaj m p.1) ∧
    Qac (fun p: Qaa × ℝ=>Qad (fun u: ℝ=>C u*Qaj m p.1) p.2) ∧
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>C p.1*Qaj m (p.2:Qaa)) :=by
  refine ⟨fun _=>(hC.mul QaW).of_le (by exact WithTop.coe_le_coe.mpr (Qbv: (2: ℕ∞) ≤ ⊤)),
    (hC.continuous.comp QaU).mul ((Qaj m).continuous.comp Qaz),?_,
    (hC.comp Qbh).mul ((yF m).comp Qcj)⟩
  have hD: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Qad C) :=
    (contDiff_infty_iff_deriv.mp hC).2
  have he (p: Qaa × ℝ) : Qad (fun u: ℝ=>C u*Qaj m p.1) p.2=
      Qad C p.2*Qaj m p.1:=deriv_mul_const (hC.differentiable (by simp) p.2) _
  simp_rw [he]
  exact (hD.continuous.comp QaU).mul ((Qaj m).continuous.comp Qaz)
lemma nQ {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) {o: ℝ}
    (he: ∀ u ∈ Ioc o (o+1),ψ (u:Qaa) = ψ₀ u) :
    ∀ b u,u ∈ Ioc o (o+1) →
      uA ψ χ m H A n j ((u:Qaa),b) =
        uB ψ₀ χ m (H n) A ((j:ℝ)/n) j b u:=by
  intro b u hu
  simp only [uA,uB,wH,he u hu]
lemma oQ
    {ψ: Qaa→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m: ℤ} {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ}
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun u: ℝ=>ψ u))
    (hχ: rB χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (n: ℕ) (j: ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: ℝ × ℝ=>uA ψ χ m H A n j (p.1,p.2)) :=by
  have hs:=kU (m:=m) (j:=j) ((j:ℝ)/n) (hHl n) (hH n) hA hχ hψ
  convert hs using 1
  funext p
  dsimp [uA]
  ring
end PkT
namespace PkT
open Set
lemma xH {K: Set ℝ} {a b: ℝ}
    (hK: QaN K) (hab: a < b) (hKI: K ⊆ Ioo a b) :
    ∃ l u R: ℝ,a < l∧ l < u∧ u < b∧ 0 < R∧
      K ⊆ Ioc l u∧ Icc (l-2*R) (u+2*R) ⊆ Ioo a b:=by
  let K' :=insert ((a+b)/2) K
  have hc: QaN K' :=hK.insert _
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
  have hR: 0 < R:=QbA (QbG (sub_pos.mpr hal) (sub_pos.mpr hub)) (by norm_num)
  have hR₁: 4*R≤ l-a:=by dsimp [R]; linarith [Qbu (l-a) (b-u)]
  have hR₂: 4*R≤ b-u:=by dsimp [R]; linarith [QbD (l-a) (b-u)]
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
abbrev cB {ι: Type*} (S: ι→ Finset ℤ) := Σ i, {j // j ∈ S i}
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
structure eA (ι: Type*) where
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
  oK: 0 < R
  tD: ∀ i a x,x ∈ Ioc o (o+1) → A i ((x:Qaa),a) = A₀ i a x
  two: ∀ i a,Qab ℝ 2 (A₀ i a)
  continuous_lift: ∀ i,Qac (A₀ i).uncurry
  continuous_deriv: ∀ i,Qac (fun p: Qaa × ℝ=>Qad (A₀ i p.1) p.2)
  iE: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
    (fun p: ℝ × ℝ=>A₀ i (p.2:Qaa) p.1)
  fC: ∀ i a,support (A₀ i a) ⊆ Ioc l u
  aB: ∀ i,Qac (A i)
  pC: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
    (fun p: ℝ × ℝ=>A i (p.1,p.2))
  V: ℝ→ ℝ
  periodic: Periodic V 1
  pB: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V
  uC: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x
def eA.bF {ι: Type*} (F: eA ι) : Prop:=
  (∀ i a x, ‖F.A₀ i a x‖ = ‖F.A₀ i 0 x‖) ∧
    ∀ i u a, ‖F.A i (u,a)‖ = ‖F.A i (u,0)‖
lemma ra {J: ℝ→ ℝ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (n: ℕ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun u=>(1+J u/n)/n) :=
  (contDiff_const.add (hJ.div_const _)).div_const _
lemma tL {J: ℝ→ ℝ} {n: ℕ} {x: ℝ}
    (hn: 0 < n) (hd: 0 < Qad J x) :
    0 < Qad (fun u=>(1+J u/n)/n) x:=by
  simpa only [deriv_div_const,deriv_const_add] using
    QbA (QbA hd (show (0:ℝ)<n by exact_mod_cast hn)) (show (0:ℝ)<n by exact_mod_cast hn)
theorem aX {ι: Type*} [QaG ι]
    (m: ι→ ℤ) (A: ι→ Qaa × Qaa→ ℂ)
    (H: ℕ→ Qaa→ Qaa) (Hl: ℕ→ ℝ→ ℝ)
    (χ: ι→ ℝ→ Qaa→ ℝ) (S: ι→ Finset ℤ)
    (hS: ∀ i j,j ∈ S i→ j ≠ 0)
    (hAc: ∀ i,Qac (A i))
    (hAs: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A i (p.1,p.2)))
    (hχ: ∀ i,rB (χ i).uncurry) (hχc: ∀ i,Qac (χ i).uncurry)
    (hHc: ∀ n,Qac (H n))
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hHe: ∀ n (x: ℝ),H n (x:Qaa) = (Hl n x:Qaa))
    {δ: ℝ} (c: zB δ) (hδ: 0 < δ) (hδ' : δ < 1/8)
    {J: ℝ→ ℝ} (hpJ: Periodic J 1) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J)
    (hdJ: ∀ x ∈ Ioo δ (1-δ),0 < Qad J x) {n: ℕ} (hn: 0 < n) :
    ∃ F: eA (cB S),
      (∀ i,F.m i= i.2.val) ∧
      (∀ i,F.A i= uA (vA c) (χ i.1) (m i.1) H (A i.1) n i.2.val) ∧
      (∀ i,F.A₀ i= uB c.ψ (χ i.1) (m i.1) (H n) (A i.1)
        ((i.2.val:ℝ)/n) i.2.val) ∧
      F.V= (fun x=>(1+J x/n)/n) ∧ F.o= 0∧
      δ < F.l∧ F.u < 1-δ∧ F.bF:=by
  obtain ⟨l,u,R,hδl,hlu,huδ,hR,hKI,hbuffer⟩ :=xH
    c.eF (by linarith: δ < 1-δ) c.lI
  let ψ:=vA c
  have hψs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x: ℝ=>ψ x) :=by
    simp only [ψ,gI]
    exact nG c.xG c.eF
  have hψe: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = c.ψ x:=by
    intro x hx
    rw [show ψ (x:Qaa) = bP c x from gI c x]
    exact kE ((Qau c.ψ).trans
      (c.lI.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
  let A' (i: cB S) :=uA ψ (χ i.1) (m i.1) H (A i.1) n i.2.val
  let A₀' (i: cB S) :=uB c.ψ (χ i.1) (m i.1) (H n) (A i.1)
    ((i.2.val:ℝ)/n) i.2.val
  have hcore (i: cB S) :=bW (m:=m i.1) c.xG (hχ i.1)
    (hHl n) (hHe n) (hAs i.1) ((i.2.val:ℝ)/n) i.2.val
  have hreg (i: cB S) :=mQ (hcore i) (m i.1)
  have hA' i: Qac (A' i) :=by
    dsimp [A',uA]
    exact (((Complex.continuous_ofReal.comp ((mC c).comp Qaz)).mul
      (Complex.continuous_ofReal.comp ((hχc i.1).comp (continuous_const.prodMk Qaz)))).mul
      ((iB (hHc n) (hAc i.1) _).comp Qaz)).mul
      ((Qaj (m i.1)).continuous.comp QaU)
  let F: eA (cB S) := {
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
    oK:=hR
    tD:=fun i=>nQ (χ i.1) (m i.1) H (A i.1) n i.2.val hψe
    two:=fun i=>(hreg i).1
    continuous_lift:=fun i=>(hreg i).2.1
    continuous_deriv:=fun i=>(hreg i).2.2.1
    iE:=fun i=>(hreg i).2.2.2
    fC:=fun i a=>(lQ _ _ _ _ _ _ _ a).trans
      ((Qau c.ψ).trans hKI)
    aB:=hA'
    pC:=fun i=>oQ hψs (hχ i.1) hHl hHe (hAs i.1) n i.2.val
    V:=fun x=>(1+J x/n)/n
    periodic:=fun x=>by dsimp; rw [hpJ x]
    pB:=ra hJ n
    uC:=fun x hx=>tL hn (hdJ x (hbuffer hx)) }
  refine ⟨F,fun _=>rfl,fun _=>rfl,fun _=>rfl,rfl,rfl,hδl,huδ,?_,?_⟩
  · intro i a x
    dsimp [F,A₀',uB]
    simp only [Qay,QbB]
  · intro i v a
    exact aL ψ (χ i.1) (m i.1) H (A i.1) n i.2.val v a
lemma bX {ι: Type*} {S: ι→ Finset ℤ}
    (hd: Pairwise (fun i j=>Qce (S i) (S j))) :
    Injective (fun i: cB S=>i.2.val) :=by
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
      exact congrArg (Sigma.mk i) (QcB he)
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
namespace eA
variable {ι: Type*} (F: eA ι)
def core (i: ι) : Set ℝ:=Qam (F.A₀ i 0)
lemma la (i: ι) : F.core i ⊆ Icc F.l F.u:=
  Qcp ((F.fC i 0).trans Ioc_subset_Icc_self) isClosed_Icc
lemma sb (i: ι) : QaN (F.core i) :=
  isCompact_Icc.of_isClosed_subset (Qcc _) (F.la i)
lemma za [Finite ι] : ∃ B: ℝ,0≤ B∧ ∀ i p, ‖F.A i p‖^2≤ B:=by
  classical
  have hb i:=(isCompact_range ((F.aB i).norm.pow 2)).isBounded.exists_norm_le
  choose B hB using hb
  obtain ⟨C,hC⟩ :=(Set.finite_range B).isCompact.isBounded.exists_norm_le
  refine ⟨max C 0,QaZ _ _,fun i p=> ?_⟩
  have h₁:=hB i _ (mem_range_self p)
  have h₂:=hC _ (mem_range_self i)
  exact (Qbx _).trans (h₁.trans ((Qbx _).trans (h₂.trans (QaQ _ _))))
def carrier (c: ℤ) : eA ι:= { F with
  V:=fun x=>(c:ℝ)+F.V x
  periodic:=fun x=>by dsimp; rw [F.periodic x]
  pB:=contDiff_const.add F.pB
  uC:=fun x hx=>by
    simpa only [deriv_const_add] using F.uC x hx }
lemma bb (c: ℤ) (x: ℝ) :
    ((F.carrier c).V x:Qaa) = (F.V x:Qaa) :=by
  change (((c:ℝ)+F.V x:ℝ):Qaa) = _
  rw [QbV]
  have hc: ((c:ℝ):Qaa) = 0:=
    (QdJ 1).mpr ⟨c,by simp⟩
  rw [hc,QaY]
end eA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma oU {p q: Qaa→ ℝ}
    (hp: Qac p) (hq: Qac q) (hp0: ∀ z,0≤ p z) (hq0: ∀ z,0≤ q z)
    (he: AddCircle.haarAddCircle.withDensity (fun z=>Qap (p z)) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qap (q z))) : p= q:=by
  apply (Continuous.ae_eq_iff_eq Qaf hp hq).mp
  have hh:=(withDensity_eq_iff_of_sigmaFinite
    hp.measurable.ennreal_ofReal.aemeasurable hq.measurable.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [hh] with z hz
  have hh:=congrArg Qec hz
  simpa only [Qbj (hp0 z),Qbj (hq0 z)] using hh
lemma rP {ι: Type*} (S: Finset ι) (q: ι→ ℝ→ ℝ)
    (hq: ∀ i ∈ S,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (q i))
    (hc: ∀ i ∈ S,Qak (q i)) :
    dA (fun x=> ∑ i ∈ S,q i x) =
      fun z=> ∑ i ∈ S,dA (q i) z:=by
  have hqS: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun x=> ∑ i ∈ S,q i x) :=Qdz hq
  have hcS: Qak (fun x=> ∑ i ∈ S,q i x) :=by
    have h:=HasCompactSupport.finset_sum hc
    rwa [show (∑ i ∈ S,q i) = (fun x=> ∑ i ∈ S,q i x) from
      funext fun x=>Finset.sum_apply x S q] at h
  apply (Continuous.ae_eq_iff_eq Qaf
    (cD (cE hqS hcS).continuous)
    (Qbw _ (fun i hi=>cD
      (cE (hq i hi) (hc i hi)).continuous))).mp
  exact mI S q
    (fun i hi=>(hq i hi).continuous.measurable)
    (fun i hi=>(hq i hi).continuous.integrable_of_hasCompactSupport (hc i hi))
namespace eA
variable {ι: Type*} (F: eA ι)
def weight (i: ι) : ℝ→ ℝ:=
  cA (Icc (F.l-F.R) (F.u+F.R)) (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i 0)
def density (i: ι) : Qaa→ ℝ:=dA (F.weight i)
lemma weight_nonneg (i: ι) (s: ℝ) : 0≤ F.weight i s:=
  gH (fun _=>Qaq _) s
lemma density_nonneg (i: ι) (z: Qaa) : 0≤ F.density i z:=
  sD (F.weight_nonneg i) z
lemma jV (i: ι) : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (F.A₀ i 0) :=by
  simpa only [QbI,AddCircle.coe_zero] using
    (F.iE i).comp (show Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: ℝ=>(x,(0:ℝ))) from contDiff_id.prodMk QaW)
lemma sX (i: ι) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (F.weight i) ∧ Qak (F.weight i) :=by
  let q:=fun x=> ‖F.A₀ i 0 x‖^2
  have hqs: Qam q ⊆ F.core i:=by
    apply closure_mono
    intro x hx hz
    exact hx (by simp [q,hz])
  have hqc: Qak q:=(F.sb i).of_isClosed_subset Qdd hqs
  have hs: Qam q ⊆ Ioo (F.l-F.R) (F.u+F.R) :=by
    intro x hx
    have hh:=F.la i (hqs hx)
    constructor <;> linarith [F.oK,hh.1,hh.2]
  have has: support (F.A₀ i 0) ⊆ Ioo (F.l-F.R) (F.u+F.R) :=by
    intro x hx
    have hh:=F.fC i 0 hx
    constructor <;> linarith [F.oK,hh.1,hh.2]
  have hb:=aC (F.nonzero i) F.oK F.pB F.uC
  have he:=aE Ioo_subset_Icc_self hb.1 has
  change Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
    (cA _ _ _) ∧ Qak (cA _ _ _)
  rw [he]
  exact ⟨pP (contDiff_const.mul F.pB) Qbg
    (hb.1.mono Ioo_subset_Icc_self) hb.2 ((F.jV i).norm_sq (𝕜:= ℂ)) hqc hs,
    fO (continuous_const.mul F.pB.continuous) hqc⟩
lemma cb (i: ι) : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
    (fun x: ℝ=>F.density i (x:Qaa)) :=
  cE (F.sX i).1 (F.sX i).2
lemma lS (i: ι) : Qac (F.density i) :=
  cD (F.cb i).continuous
lemma wJ: Qac F.periodic.lift:=by
  apply QdL
  exact F.pB.continuous
theorem sa (hmod: F.bF) (i: ι) :
    zA (fun u=>(F.periodic.lift u:Qaa)) (F.m i) (F.A i) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qap (F.density i z)) :=by
  have hb:=aC (F.nonzero i) F.oK F.pB F.uC
  have hs: support (F.A₀ i 0) ⊆ Ioo (F.l-F.R) (F.u+F.R) :=by
    intro x hx
    have hh:=F.fC i 0 hx
    constructor <;> linarith [F.oK,hh.1,hh.2]
  have he:=sL (m:=F.m i) (c:=0) (v:=F.periodic.lift)
    (F.aB i) (F.jV i).continuous (hmod.2 i)
    (F.tD i 0) ((F.fC i 0).trans (by
      intro x hx; exact ⟨Qbc F.lo hx.1,hx.2.trans F.uo⟩)) hs
    F.wJ.measurable F.pB (fun _ _=>rfl)
    Qbg Ioo_subset_Icc_self hb.1 hb.2
  simpa only [Int.cast_zero,QaL,density,weight] using he
lemma ta (hmod: F.bF) (i: ι) :
    dA (fun s=> ∫ a,cA (Icc (F.l-F.R) (F.u+F.R))
      (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i a) s ∂Qaf) = F.density i:=by
  congr 1
  funext s
  simp [rL (hmod.1 i),weight]
end eA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma nN (I: Set ℝ) (J: ℝ→ ℝ) (ψ: Qaa→ ℝ)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (S: Finset ℤ) (n: ℕ) (z: Qaa) :
    0≤ qA I J ψ χ m H A S n z:=by
  apply sD
  intro t
  apply Qed
  intro j _hj
  exact aH
    (vH (tG ψ χ _ n j) 0) (QbC n) j t
lemma uL (I: Set ℝ) (J: ℝ→ ℝ) (ψ: Qaa→ ℝ)
    (χ: ℝ→ Qaa→ ℝ) (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (j: ℤ) (n: ℕ) :
    qA I J ψ χ m H A {j} n=
      dA (mA I J (invFunOn J I) (Qad J)
        (pA 0 (yA ψ χ
          (fun n j=>iA m (H n) A j) n j)) n j) :=by
  simp only [qA,Finset.sum_singleton]
lemma mJ
    {I: Set ℝ} {J: ℝ→ ℝ} {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ} {S: Finset ℤ} {n: ℕ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hc: Qak ψ₀)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qam ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχ: rB χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) :
    qA I J ψ χ m H A S n=
      fun z=> ∑ j ∈ S,qA I J ψ χ m H A {j} n z:=by
  unfold qA
  simp only [Finset.sum_singleton]
  simp_rw [lN χ m H A n _ he (hs.trans inter_subset_left)]
  apply rP
  · intro j _hj
    exact cK hJ hIo hinj hd
      (bL hψ hχ hHl hH hA n j)
      (yE hc χ m H A n j)
      ((xE ψ₀ χ m H A n j).trans (hs.trans inter_subset_right)) n j
  · intro j hj
    exact pJ hJ.continuous
      (yE hc χ m H A n j)
      (by exact_mod_cast hn.ne') (by exact_mod_cast hS j hj)
lemma jI
    {I: Set ℝ} {J: ℝ→ ℝ} {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ}
    {χ: ℝ→ Qaa→ ℝ} {m: ℤ}
    {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ} {S: Finset ℤ} {n: ℕ}
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J) (hIo: Qat I)
    (hinj: InjOn J I) (hd: ∀ x ∈ I,Qad J x ≠ 0)
    (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀) (hc: Qak ψ₀)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qam ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχ: rB χ.uncurry)
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hn: 0 < n) (hS: ∀ j ∈ S,j ≠ 0) (E: ℤ→ Prop) [DecidablePred E] :
    qA I J ψ χ m H A (S.filter E) n=
      fun z=> ∑ j: ↥S,if E j.val then
        qA I J ψ χ m H A {j.val} n z else 0:=by
  rw [mJ hJ hIo hinj hd hψ hc he hs hχ hHl hH hA hn
    (fun j hj=>hS j (Finset.mem_filter.mp hj).1)]
  funext z
  rw [Finset.sum_filter]
  exact (Qea S (fun j=>if E j then
    qA I J ψ χ m H A {j} n z else 0)).symm
theorem aO {ι: Type*} (F: eA ι)
    (hmod: F.bF) (i: ι)
    {I: Set ℝ} {J: Qaa→ ℝ} {J₀: ℝ→ ℝ}
    {ψ: Qaa→ ℝ} {ψ₀: ℝ→ ℝ} {χ: ℝ→ Qaa→ ℝ}
    {m j: ℤ} {n: ℕ} {H: ℕ→ Qaa→ Qaa} {Hl: ℕ→ ℝ→ ℝ}
    {A: Qaa × Qaa→ ℂ}
    (hm: F.m i= j) (hamp: F.A i= uA ψ χ m H A n j)
    (hspeed: ∀ a, (F.periodic.lift a:Qaa) = (((1+J a/n)/n:ℝ):Qaa))
    (hJc: Qac J) (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) J₀)
    (hJe: ∀ x ∈ I,J (x:Qaa) = J₀ x)
    (hIo: Qat I) (hinj: InjOn J₀ I) (hd: ∀ x ∈ I,Qad J₀ x ≠ 0)
    (hψc: Qac ψ) (hψ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) ψ₀)
    (hc: Qak ψ₀)
    (he: ∀ x ∈ Ioc (0:ℝ) (0+1),ψ (x:Qaa) = ψ₀ x)
    (hs: Qam ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχc: Qac χ.uncurry) (hχ: rB χ.uncurry)
    (hHc: ∀ n,Qac (H n))
    (hHl: ∀ n,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n))
    (hH: ∀ n (t: ℝ),H n (t:Qaa) = (Hl n t:Qaa))
    (hAc: Qac A)
    (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>A (p.1,p.2)))
    (hn: 0 < n) :
    F.density i= qA I J₀ ψ χ m H A {j} n:=by
  have hj: j ≠ 0:=hm ▸ F.nonzero i
  have hps:=zF (m:=m) hJ hIo hinj hd hψ hc he hs hχ hHl hH hA hn
    (S:= {j}) (fun k hk=>by simpa only [Finset.mem_singleton.mp hk] using hj)
  apply oU (F.lS i)
    (cD hps.continuous) (F.density_nonneg i)
    (nN I J₀ ψ χ m H A {j} n)
  rw [← F.sa hmod i,hm,hamp,show
    (fun a=>(F.periodic.lift a:Qaa)) =
      (fun a=>(((1+J a/n)/n:ℝ):Qaa)) from funext hspeed,
    uL]
  exact nH hψc hχc hHc hAc
    (fun x hx hp=>(hs (Qau ψ₀ (by rwa [he x hx] at hp))).2)
    hJc.measurable hJ hJe hIo hinj hd hn hj
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma pU (ψ: Qaa→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: ℕ→ Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (n: ℕ) (j: ℤ) (p: Qaa × Qaa) :
    uA ψ (fun s a=>χ (-s) a) (-m) H (fun x=>conj (A x)) n j p=
      conj (uA ψ χ m H A n (-j) p) :=by
  simp only [uA,bJ,Qcn,neg_div,QbS,
    Qee,Qdu]
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
namespace eA
variable {ι: Type*} (F: eA ι)
def kC (δ: ℝ) : Prop:=
  F.o= 0∧ δ < F.l∧ F.u < 1-δ∧
    ∀ x ∈ Ioo δ (1-δ),0 < Qad F.V x
structure Reflection (τ: ι→ ι) : Prop where
  index: ∀ i,F.m (τ i) = -F.m i
  oH: ∀ i p,F.A (τ i) p= conj (F.A i p)
  lift: ∀ i a x,F.A₀ (τ i) a x= conj (F.A₀ i a x)
variable {F}
end eA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
namespace eA
variable {ι κ: Type*} (F: eA ι)
def qc (q: κ→ ι) (χ: κ→ ℝ × Qaa→ ℝ)
    (hχ: ∀ k,rB (χ k)) (hc: ∀ k,Qak (χ k))
    (hs: ∀ k,support (χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ) : eA κ where
  m:=fun k=>F.m (q k)
  nonzero:=fun k=>F.nonzero (q k)
  A:=fun k p=>(tC (χ k) p:ℂ)*F.A (q k) p
  A₀:=fun k a x=>(χ k (x,a):ℂ)*F.A₀ (q k) a x
  o:=F.o
  l:=F.l
  u:=F.u
  R:=F.R
  lo:=F.lo
  uo:=F.uo
  lu:=F.lu
  oK:=F.oK
  tD:=by
    intro k a x hx
    rw [jG (hs k) hx,F.tD (q k) a x hx]
  two:=by
    intro k a
    have hh:=(nE (hχ k)).1 a
    exact ((Complex.ofRealCLM.contDiff.comp hh).of_le
      (WithTop.coe_le_coe.mpr (Qbv: (2:ℕ∞) ≤ ⊤))).mul (F.two (q k) a)
  continuous_lift:=by
    intro k
    exact (Complex.continuous_ofReal.comp ((hχ k).continuous.comp Qcm)).mul
      (F.continuous_lift (q k))
  continuous_deriv:=by
    intro k
    have he (p: Qaa × ℝ) :
        Qad (fun x=>(χ k (x,p.1):ℂ)*F.A₀ (q k) p.1 x) p.2=
          Complex.ofReal (Qad (fun x=>χ k (x,p.1)) p.2)*F.A₀ (q k) p.1 p.2 +
          (χ k (p.2,p.1):ℂ)*Qad (F.A₀ (q k) p.1) p.2:=by
      have hχd:=((nE (hχ k)).1 p.1).differentiable (by simp) p.2
      have hFd:=(F.two (q k) p.1).differentiable (by norm_num) p.2
      have hx: Qbq (fun x=>(χ k (x,p.1):ℂ))
          (Complex.ofReal (Qad (fun x=>χ k (x,p.1)) p.2)) p.2:=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hχd.hasDerivAt
      exact (hx.mul hFd.hasDerivAt).deriv
    simp_rw [he]
    exact ((Complex.continuous_ofReal.comp ((nE (hχ k)).2.2.comp Qcm)).mul
      (F.continuous_lift (q k))).add
      ((Complex.continuous_ofReal.comp ((hχ k).continuous.comp Qcm)).mul (F.continuous_deriv (q k)))
  iE:=fun k=>(Complex.ofRealCLM.contDiff.comp (hχ k)).mul (F.iE (q k))
  fC:=by
    intro k a x hx
    apply F.fC (q k) a
    intro hz
    exact hx (by simp [hz])
  aB:=fun k=>(Complex.continuous_ofReal.comp
    (kI (hχ k) (hc k))).mul (F.aB (q k))
  pC:=fun k=>(Complex.ofRealCLM.contDiff.comp
    (aK (hχ k) (hc k))).mul (F.pC (q k))
  V:=F.V
  periodic:=F.periodic
  pB:=F.pB
  uC:=F.uC
end eA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
namespace eA
variable {ι: Type*} (F: eA ι)
def iJ (i: ι) (s: ℝ) : ℝ:=
  ∫ a,cA (Icc (F.l-F.R) (F.u+F.R))
    (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i a) s ∂Qaf
def tA (i: ι) : Qaa→ ℝ:=dA (F.iJ i)
lemma lG (i: ι) : Qac (F.iJ i) ∧
    Qak (F.iJ i) :=by
  let w: ℝ × Qaa→ ℝ:=fun p=>cA (Icc (F.l-F.R) (F.u+F.R))
    (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i p.2) p.1
  have hb:=aC (F.nonzero i) F.oK F.pB F.uC
  have hw:=rD (contDiff_const.mul F.pB)
    (F.continuous_lift i) (fun a=>(F.fC i a).trans Ioc_subset_Icc_self) F.oK hb.1 hb.2
  have hc: Qac (F.iJ i) :=by
    have hh: Qac (uncurry (fun (s: ℝ) (a: Qaa) =>w (s,a))) :=hw.1
    change Qac (fun s=> ∫ a,w (s,a) ∂Qaf)
    simpa only [setIntegral_univ] using
      QcS (X:= ℝ) (Y:=Qaa)
        (μ:=Qaf) hh QbP
  refine ⟨hc, (hw.2.image Qaz).of_isClosed_subset (Qcc _) ?_⟩
  apply Qcp ?_ (hw.2.image Qaz).isClosed
  intro s hs
  by_contra hn
  have hz (a: Qaa) : w (s,a) = 0:=by
    by_contra hh
    exact hn ⟨(s,a),Qau w hh,rfl⟩
  apply hs
  simp only [iJ,show ∀ a,cA (Icc (F.l-F.R) (F.u+F.R))
    (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i a) s= 0 from hz,integral_zero]
lemma oD (i: ι) (z: Qaa) : 0≤ F.tA i z:=
  sD (fun s=>integral_nonneg (fun _a=>gH
    (fun _=>Qaq _) s)) z
lemma lD (i: ι) : Qai (F.tA i) :=
  dG (F.lG i).1.measurable
lemma bH (i: ι) : Integrable (F.tA i) Qaf:=
  wA (F.lG i).1.measurable
    ((F.lG i).1.integrable_of_hasCompactSupport (F.lG i).2)
theorem gE (i: ι) :
    zA (fun u=>(F.periodic.lift u:Qaa)) (F.m i) (F.A i) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qap (F.tA i z)) :=by
  have hb:=aC (F.nonzero i) F.oK F.pB F.uC
  have hs a: support (F.A₀ i a) ⊆ Ioo (F.l-F.R) (F.u+F.R) :=by
    intro x hx
    have hh:=F.fC i a hx
    constructor <;> linarith [F.oK,hh.1,hh.2]
  have he:=mU (m:=F.m i) (c:=0) (v:=F.periodic.lift)
    (F.aB i) (F.continuous_lift i) (F.tD i)
    (fun a=>(F.fC i a).trans (by
      intro x hx; exact ⟨Qbc F.lo hx.1,hx.2.trans F.uo⟩)) hs
    F.wJ.measurable F.pB (fun _ _=>rfl) Qbg Ioo_subset_Icc_self hb.1 hb.2
  change _= AddCircle.haarAddCircle.withDensity (fun z=>Qap
    (dA (fun s=> ∫ a,cA (Icc (F.l-F.R) (F.u+F.R))
      (fun x=>(F.m i:ℝ)*F.V x) (F.A₀ i a) s ∂Qaf) z))
  simpa only [Int.cast_zero,QaL] using he
lemma cW (c: ℤ) (i: ι) :
    (F.carrier c).tA i=ᵐ[Qaf] F.tA i:=by
  have he: AddCircle.haarAddCircle.withDensity (fun z=>Qap ((F.carrier c).tA i z)) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qap (F.tA i z)) :=by
    rw [← (F.carrier c).gE i,← F.gE i]
    congr 1
    funext z
    obtain ⟨x,rfl⟩ :=Qef z
    exact F.bb c x
  have h:=(withDensity_eq_iff_of_sigmaFinite
    ((F.carrier c).lD i).ennreal_ofReal.aemeasurable
    (F.lD i).ennreal_ofReal.aemeasurable).mp he
  filter_upwards [h] with z hz
  have hh:=congrArg Qec hz
  simpa only [Qbj ((F.carrier c).oD i z),
    Qbj (F.oD i z)] using hh
lemma xZ (hmod: F.bF) (i: ι) :
    F.tA i= F.density i:=F.ta hmod i
end eA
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
structure yB (V: ℝ→ ℝ) where
  c: ℕ
  pc: 0 < c
  Δ: ℕ→ ℝ
  H: ℕ→ Qaa→ Qaa
  J: Qaa→ ℝ
  J₀: ℝ→ ℝ
  mc: ∀ x: ℝ,J (x:Qaa) = J₀ x
  xb: Qac J
  ma: ∀ n,0 < n→ |Δ n| ≤ (n:ℝ)⁻¹
  lb: Tendsto Δ atTop (𝓝 0)
  oN: ∀ n,Qac (H n)
  tb: ∀ n (x: ℝ),H n (x:Qaa) =
    ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+V t)+Δ n*x):Qaa)
  eD: ∀ n: ℕ,let σ:=fun a=>(((1+J a/n)/n:ℝ):Qaa)
    Smooth (kB (H n) σ) ∧ Smooth (kB (H n) σ).symm∧
      MeasurePreserving (kB (H n) σ) μ μ
  graph: ∀ n,0 < n→ ∀ x: Cover,
    kB (H n) (fun a=>(((1+J a/n)/n:ℝ):Qaa)) (project x) =
      project (qB (fun t=>(c:ℝ)+V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
    (kB (H n) (fun a=>(((1+J a/n)/n:ℝ):Qaa))).symm (project x) =
      project (qB (fun t=>(c:ℝ)+V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)
  yb: ∀ r: ℝ, ∀ K: Set Cover,QaN K→ ∀ d: ℕ,
    QcJ
      (fun (n: ℕ) x=>QaD ℝ d
        (qB (fun t=>(c:ℝ)+V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
      (fun x=>QaD ℝ d (fun y: Cover=> ![y 0+r*((c:ℝ)+V (y 1)),y 1,y 2]) x)
      atTop K
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
namespace yB
variable {V: ℝ→ ℝ} (g: yB V)
def uD (r: ℝ) (p: ℝ × ℝ) (x: Cover) : Cover:=
  qB (fun t=>(g.c:ℝ)+V t) g.J₀ r p x - ![r*(g.c:ℝ),0,0]
lemma pY (r: ℝ) : g.uD r (0,0) =
    fun x: Cover=> ![x 0+r*V (x 1),x 1,x 2] :=by
  funext x
  rw [uD,yR]
  ext i
  fin_cases i <;> simp
  ring
lemma cX (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) g.J₀) (r: ℝ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun p: (ℝ × ℝ) × Cover=>g.uD r p.1 p.2) :=
  (zO (contDiff_const.add hV) hJ r).sub QaW
lemma tX (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) g.J₀)
    {A B: Cover→ Cover} (hA: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) A)
    (hB: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) B)
    (r: ℝ) {K: Set Cover} (hK: QaN K) (d: ℕ) :
    QcJ
      (fun (n: ℕ) x=>QaD ℝ d
        (fun y=>B (g.uD r ((n:ℝ)⁻¹,g.Δ n) (A y))) x)
      (fun x=>QaD ℝ d
        (fun y=>B ![A y 0+r*V (A y 1),A y 1,A y 2]) x) atTop K:=by
  have hs:=hB.comp ((g.cX hV hJ r).comp
    (contDiff_fst.prodMk (hA.comp Qcj)))
  have ht:=sI hs (0,0) hK d
  have he (x: Cover) : g.uD r (0,0) (A x) =
      ![A x 0+r*V (A x 1),A x 1,A x 2] :=QcC (g.pY r) (A x)
  change QcJ
    (fun a x=>QaD ℝ d (fun y=>B (g.uD r a (A y))) x)
    (fun x=>QaD ℝ d (fun y=>B (g.uD r (0,0) (A y))) x)
    (𝓝 (0,0)) K at ht
  simp only [he] at ht
  exact fun U hU=>(wG g.ma).eventually (ht U hU)
end yB
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
def aD (x: Cover) : aA:=nF (project x)
def mM (V: ℝ→ ℝ) (r: ℝ) (x: Cover) : Cover:=
  ![x 0+r*V (x 1),x 1,x 2]
def nI (h: ℝ→ ℝ) (x: Cover) : Cover:= ![x 1,x 2,x 0-h (x 1)]
def tF (h: ℝ→ ℝ) (x: Cover) : Cover:= ![x 2+h (x 0),x 0,x 1]
def gO (k: ℤ) (x: Cover) : Cover:= ![x 0+(k:ℝ),x 1,x 2]
lemma ga {h: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) h) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (nI h) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [nI] <;> fun_prop
lemma qY {h: ℝ→ ℝ}
    (hh: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) h) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (tF h) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [tF] <;> fun_prop
lemma va (k: ℤ) : Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (gO k) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [gO] <;> fun_prop
lemma dW (k: ℤ) (x: Cover) : aD (gO k x) = aD x:=by
  change (((x 0+(k:ℝ):ℝ):Qaa),(x 1:Qaa),(x 2:Qaa)) = _
  rw [QbV]
  have hz: ((k:ℝ):Qaa) = 0:=by
    rw [← QaE (k:ℝ),← QcM,Qdb,AddCircle.coe_period,smul_zero]
  rw [hz,QbW]
  rfl
lemma wa {h: ℝ→ ℝ} {H: Qaa→ Qaa}
    (hH: ∀ x: ℝ,H (x:Qaa) = (h x:Qaa)) (x: Cover) :
    aD (nI h x) = rA H (aD x) :=by
  change ((x 1:Qaa),(x 2:Qaa),((x 0-h (x 1):ℝ):Qaa)) =
    ((x 1:Qaa),(x 2:Qaa),(x 0:Qaa)+(-H (x 1:Qaa)))
  rw [Qcf,hH,QbM]
lemma iZ {h: ℝ→ ℝ} {H: Qaa→ Qaa}
    (hH: ∀ x: ℝ,H (x:Qaa) = (h x:Qaa)) (x: Cover) :
    aD (tF h x) = (rA H).symm (aD x) :=by
  change (((x 2+h (x 0):ℝ):Qaa),(x 0:Qaa),(x 1:Qaa)) =
    ((x 2:Qaa)-(-H (x 0:Qaa)),(x 0:Qaa),(x 1:Qaa))
  rw [QbV,hH,sub_neg_eq_add]
structure dB where
  lE: QcH aA
  forward: Cover→ Cover
  backward: ℤ→ Cover→ Cover
  nM: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) forward
  cL: ∀ k,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (backward k)
  qN: ∀ x,aD (forward x) = lE (aD x)
  oM: ∀ k x,aD (backward k x) = lE.symm (aD x)
namespace dB
def ident: dB where
  lE:=Equiv.refl _
  forward:=id
  backward:=fun _=>id
  nM:=Qbn
  cL:=fun _=>Qbn
  qN:=fun _=>rfl
  oM:=fun _ _=>rfl
def mapLift (F: dB) (V: ℝ→ ℝ) (k: ℤ) : Cover→ Cover:=
  F.backward k ∘ mM V (k:ℝ) ∘ F.forward
end dB
namespace yB
variable {V: ℝ→ ℝ} (g: yB V)
def pH (n: ℕ) (x: ℝ) : ℝ:= ∫ t in 0..x, (n:ℝ)*((g.c:ℝ)+V t+g.Δ n)
lemma kV (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (n: ℕ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (g.pH n) :=
  mE (contDiff_const.mul ((contDiff_const.add hV).add QaW))
lemma zT (hV: Qac V) (n: ℕ) (x: ℝ) :
    g.H n (x:Qaa) = (g.pH n x:Qaa) :=by
  rw [g.tb,pH,Qcg,
    QdK (f:=fun t=>(g.c:ℝ)+V t) (g:=fun _=>g.Δ n) ((continuous_const.add hV: Qac (fun t=>(g.c:ℝ)+V t)).intervalIntegrable 0 x)
      (continuous_const.intervalIntegrable 0 x)]
  simp only [Qet,QaL,QaC,QaT (g.Δ n) x]
lemma rY (hV: Qac V) {n: ℕ} (hn: 0 < n) (r: ℝ) (x: Cover) :
    tF (g.pH n) (mM (fun a=>(1+g.J₀ a/n)/n) r
      (nI (g.pH n) x)) =
      qB (fun t=>(g.c:ℝ)+V t) g.J₀ r ((n:ℝ)⁻¹,g.Δ n) x:=by
  have hi:=fI (v:=fun t=>(g.c:ℝ)+V t) (J:=g.J₀) (continuous_const.add hV) hn (g.Δ n) r (x 1) (x 2)
  have he (a: ℝ) : (1+g.J₀ a/n)/n= (n:ℝ)⁻¹+(n:ℝ)⁻¹^2*g.J₀ a:=by
    simp only [div_eq_mul_inv]
    ring
  have hs: r*((n:ℝ)⁻¹+(n:ℝ)⁻¹^2*g.J₀ (x 2)) =
      r*(n:ℝ)⁻¹*(1+(n:ℝ)⁻¹*g.J₀ (x 2)) :=by ring
  ext i
  fin_cases i
  · dsimp [tF,nI,mM,qB,pH]
    rw [he]
    linarith [hi]
  · dsimp [tF,nI,mM,qB]
    rw [he,hs]
  · rfl
end yB
namespace dB
def next (F: dB) {V: ℝ→ ℝ} (g: yB V)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) (n: ℕ) : dB where
  lE:=F.lE.trans (rA (g.H n))
  forward:=nI (g.pH n) ∘ F.forward
  backward:=fun k=>F.backward k ∘ gO (-k*(g.c:ℤ)) ∘ tF (g.pH n)
  nM:=(ga (g.kV hV n)).comp F.nM
  cL:=fun k=>(F.cL k).comp ((va _).comp
    (qY (g.kV hV n)))
  qN:=by
    intro x
    dsimp only [QbT,Qdw]
    rw [wa (g.zT hV.continuous n),F.qN]
  oM:=by
    intro k x
    dsimp only [QbT,Equiv.symm_trans_apply]
    rw [F.oM,dW,iZ (g.zT hV.continuous n)]
lemma ub (F: dB) {V: ℝ→ ℝ} (g: yB V)
    (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V) {n: ℕ} (hn: 0 < n) (k: ℤ) :
    (F.next g hV n).mapLift (fun a=>(1+g.J₀ a/n)/n) k=
      fun x=>F.backward k (g.uD (k:ℝ) ((n:ℝ)⁻¹,g.Δ n) (F.forward x)) :=by
  funext x
  change F.backward k (gO (-k*(g.c:ℤ))
    (tF (g.pH n) (mM _ (k:ℝ) (nI (g.pH n) (F.forward x))))) = _
  rw [g.rY hV.continuous hn]
  congr 1
  ext i
  fin_cases i <;> simp [gO,yB.uD,QbM]
end dB
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
def sC (f g: aA→ ℂ) : ℝ:=
  ∫ x, ‖f x-g x‖^2 ∂bA
lemma sY (f g: aA→ ℂ) : 0≤ sC f g:=
  integral_nonneg (fun _=>Qaq _)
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
abbrev xA: Measure Qaa:=Qaf
end PkT
end
end
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma mR {f: Qaa→ ℝ} (hf: Qac f) :
    Integrable f xA:=
  hf.integrable_of_hasCompactSupport (Qao _)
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
 def xD {ι: Type*} {S: ι→ Finset ℤ}
    (G: eA (cB S)) (i: ι) (x: aA) : ℂ:=
  ∑ j: ↥(S i),oA (G.m ⟨i,j⟩) (G.A ⟨i,j⟩) x
 def bD {ι: Type*} {S: ι→ Finset ℤ}
    (G: eA (cB S)) (i: ι) (z: Qaa) : ℝ:=
  ∑ j: ↥(S i),G.density ⟨i,j⟩ z
lemma lV {ι: Type*} {S: ι→ Finset ℤ}
    (G: eA (cB S)) (i: ι) : Qac (bD G i) :=
  Qbw _ (fun _ _=>G.lS _)
lemma eW {ι: Type*} {S: ι→ Finset ℤ}
    (G: eA (cB S)) (i: ι) : Qac (xD G i) :=by
  apply Qbw
  intro j _
  exact qD (G.aB ⟨i,j⟩)
lemma mV {ι: Type*} {S: ι→ Finset ℤ}
    (F: eA ι) (G: eA (cB S))
    (ψ: Qaa→ ℝ) (χ: ι→ ℝ→ Qaa→ ℝ)
    (H: ℕ→ Qaa→ Qaa) (n: ℕ)
    (hm: ∀ i,G.m i= i.2.val)
    (hA: ∀ i,G.A i= uA ψ (χ i.1) (F.m i.1) H (F.A i.1) n i.2.val)
    (i: ι) :
    xD G i= tB (F.m i) (H n) (F.A i) (S i)
      (fun j=>χ i ((j:ℝ)/n)) ψ:=by
  funext x
  unfold xD
  simp_rw [hm,hA]
  exact Qea (S i) (fun j=>
    oA j (uA ψ (χ i) (F.m i) H (F.A i) n j) x)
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
namespace eA
variable {ι κ: Type*}
def reindex (F: eA ι) (r: κ→ ι) : eA κ where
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
  oK:=F.oK
  tD:=fun i=>F.tD (r i)
  two:=fun i=>F.two (r i)
  continuous_lift:=fun i=>F.continuous_lift (r i)
  continuous_deriv:=fun i=>F.continuous_deriv (r i)
  iE:=fun i=>F.iE (r i)
  fC:=fun i=>F.fC (r i)
  aB:=fun i=>F.aB (r i)
  pC:=fun i=>F.pC (r i)
  V:=F.V
  periodic:=F.periodic
  pB:=F.pB
  uC:=F.uC
lemma vb (F: eA ι) (r: κ→ ι) {δ: ℝ} (h: F.kC δ) :
    (F.reindex r).kC δ:=h
lemma mS (F: eA ι) {r: κ→ ι}
    {τ: ι→ ι} {σ: κ→ κ} (h: F.Reflection τ) (he: ∀ i,r (σ i)=τ (r i)) :
    (F.reindex r).Reflection σ:=by
  constructor
  · intro i; change F.m (r (σ i)) = -F.m (r i); rw [he,h.index]
  · intro i p; change F.A (r (σ i)) p= conj (F.A (r i) p); rw [he,h.oH]
  · intro i a x; change F.A₀ (r (σ i)) a x= conj (F.A₀ (r i) a x); rw [he,h.lift]
def append (F: eA ι) (G: eA κ) {δ: ℝ}
    (hδ: 0≤ δ) (hF: F.kC δ) (hG: G.kC δ) (_hV: G.V=F.V) :
    eA (ι ⊕ κ) :=by
  let l:=min F.l G.l
  let u:=max F.u G.u
  let R:=min (l-δ) (1-δ-u)/4
  have hl: δ < l:=QbG hF.2.1 hG.2.1
  have hu: u < 1-δ:=max_lt hF.2.2.1 hG.2.2.1
  have hR: 0 < R:=by dsimp only [R]; positivity
  have hRl: 2*R < l-δ:=by
    have ha: min (l-δ) (1-δ-u) ≤ l-δ:=Qbu _ _
    dsimp only [R]; linarith
  have hRu: 2*R < 1-δ-u:=by
    have ha: min (l-δ) (1-δ-u) ≤ 1-δ-u:=QbD _ _
    dsimp only [R]; linarith
  refine {
    m:=Sum.elim F.m G.m
    nonzero:= ?_
    A:=Sum.elim F.A G.A
    A₀:=Sum.elim F.A₀ G.A₀
    o:=0
    l:=l
    u:=u
    R:=R
    lo:=hδ.trans hl.le
    uo:=by linarith
    lu:=(Qbu _ _).trans (F.lu.trans (QaQ _ _))
    oK:=hR
    tD:= ?_
    two:= ?_
    continuous_lift:= ?_
    continuous_deriv:= ?_
    iE:= ?_
    fC:= ?_
    aB:= ?_
    pC:= ?_
    V:=F.V
    periodic:=F.periodic
    pB:=F.pB
    uC:= ?_ }
  · intro i; cases i with
    | inl i=>exact F.nonzero i
    | inr i=>exact G.nonzero i
  · intro i a x hx; cases i with
    | inl i=>exact F.tD i a x (by rwa [hF.1])
    | inr i=>exact G.tD i a x (by rwa [hG.1])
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
    | inl i=>exact F.iE i
    | inr i=>exact G.iE i
  · intro i a x hx; cases i with
    | inl i=>exact ⟨(Qbu _ _).trans_lt (F.fC i a hx).1,
        (F.fC i a hx).2.trans (QaQ _ _)⟩
    | inr i=>exact ⟨(QbD _ _).trans_lt (G.fC i a hx).1,
        (G.fC i a hx).2.trans (QaZ _ _)⟩
  · intro i; cases i with
    | inl i=>exact F.aB i
    | inr i=>exact G.aB i
  · intro i; cases i with
    | inl i=>exact F.pC i
    | inr i=>exact G.pC i
  · intro x hx
    exact hF.2.2.2 x ⟨by linarith [hx.1],by linarith [hx.2]⟩
lemma zb (F: eA ι) (G: eA κ) {δ: ℝ}
    (hδ: 0≤ δ) (hF: F.kC δ) (hG: G.kC δ) (hV: G.V=F.V) :
    (F.append G hδ hF hG hV).kC δ:=
  ⟨rfl,QbG hF.2.1 hG.2.1,max_lt hF.2.2.1 hG.2.2.1,hF.2.2.2⟩
lemma aU (F: eA ι) (G: eA κ) {δ: ℝ}
    (hδ: 0≤ δ) (hF: F.kC δ) (hG: G.kC δ) (hV: G.V=F.V)
    {τ: ι→ ι} {σ: κ→ κ} (hrF: F.Reflection τ) (hrG: G.Reflection σ) :
    (F.append G hδ hF hG hV).Reflection (Sum.map τ σ) :=by
  constructor
  · intro i; cases i with
    | inl i=>exact hrF.index i
    | inr i=>exact hrG.index i
  · intro i p; cases i with
    | inl i=>exact hrF.oH i p
    | inr i=>exact hrG.oH i p
  · intro i a x; cases i with
    | inl i=>exact hrF.lift i a x
    | inr i=>exact hrG.lift i a x
end eA
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators
namespace PkT
def jA (f g: aA→ ℂ) : ℝ:=Qan (sC f g)
lemma vQ (f g: aA→ ℂ) : 0≤ jA f g:=QcR _
lemma qW (f g: aA→ ℂ) : jA f g^2=sC f g:=
  Qdi (sY f g)
lemma pK (f g: aA→ ℂ) {ε: ℝ} (hε: 0 < ε) :
    jA f g < ε ↔ sC f g < ε^2:=Real.sqrt_lt' hε
lemma bU (f g: aA→ ℂ) : jA f g=jA g f:=by
  simp only [jA,sC,norm_sub_rev]
lemma nV {α: Type*} [Qas α] {ν: Measure α} {f: α→ ℂ}
    (hf: MemLp f 2 ν) : ‖hf.toLp f‖^2=∫ x, ‖f x‖^2 ∂ν:=by
  calc
    _= inner ℝ (hf.toLp f) (hf.toLp f) :=(QeF _).symm
    _= ∫ x,inner ℝ (hf.toLp f x) (hf.toLp f x) ∂ν:=L2.inner_def _ _
    _= _:=by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx,QeF]
lemma uX {f g: aA→ ℂ}
    (hf: MemLp f 2 bA) (hg: MemLp g 2 bA) :
    sC f g=‖hf.toLp f-hg.toLp g‖^2:=by
  rw [← hf.toLp_sub hg,nV]
  rfl
lemma wC {f g: aA→ ℂ}
    (hf: MemLp f 2 bA) (hg: MemLp g 2 bA) :
    jA f g=‖hf.toLp f-hg.toLp g‖ :=by
  rw [jA,uX hf hg,Real.sqrt_sq (QaM _)]
lemma bE {f g h: aA→ ℂ}
    (hf: MemLp f 2 bA) (hg: MemLp g 2 bA) (hh: MemLp h 2 bA) :
    jA f h≤ jA f g+jA g h:=by
  rw [wC hf hh,wC hf hg,wC hg hh]
  simpa only [Qcb] using dist_triangle (hf.toLp f) (hg.toLp g) (hh.toLp h)
lemma wQ {ι: Type*} [QaG ι] {f g: ι→ aA→ ℂ}
    (hf: ∀ i,MemLp (f i) 2 bA) (hg: ∀ i,MemLp (g i) 2 bA) :
    jA (fun x=> ∑ i,f i x) (fun x=> ∑ i,g i x) ≤ ∑ i,jA (f i) (g i) :=by
  classical
  have hsum (a: ι→ aA→ ℂ) (ha: ∀ i,MemLp (a i) 2 bA) :
      (memLp_finsetSum Qdp (fun i _=>ha i)).toLp (fun x=> ∑ i,a i x) =
        ∑ i, (ha i).toLp (a i) :=by
    apply Lp.ext
    filter_upwards [(memLp_finsetSum Qdp (fun i _=>ha i)).coeFn_toLp,
      Lp.coeFn_fun_finsetSum Qdp (fun i=>(ha i).toLp (a i)),
      ae_all_iff.mpr (fun i=>(ha i).coeFn_toLp)] with x hx hy hz
    rw [hx,hy]
    exact Qbt rfl (fun i _=>(hz i).symm)
  rw [wC (memLp_finsetSum Qdp (fun i _=>hf i))
    (memLp_finsetSum Qdp (fun i _=>hg i)),hsum f hf,hsum g hg,← Qdn]
  simp_rw [wC (hf _) (hg _)]
  exact norm_sum_le Qdp (fun i=>(hf i).toLp (f i)-(hg i).toLp (g i))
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
lemma pQ (ψ: ℝ→ ℝ) (χ: ℝ→ Qaa→ ℝ)
    (m: ℤ) (H: Qaa→ Qaa)
    (A: Qaa × Qaa→ ℂ) (s: ℝ) (j: ℤ) (a: Qaa) (x: ℝ) :
    uB ψ (fun s a=>χ (-s) a) (-m) H (fun p=>conj (A p)) s j a x=
      conj (uB ψ χ m H A (-s) (-j) a x) :=by
  simp only [uB,wH,bJ,
    QbS,Qee,Qdu]
def sP {ι: Type*} (τ: ι→ ι) (S: ι→ Finset ℤ)
    (hs: ∀ i j,j ∈ S (τ i) ↔ -j ∈ S i) : cB S→ cB S:=
  fun i=> ⟨τ i.1,⟨-i.2.val,(hs i.1 (-i.2.val)).mpr (by simpa only [Qbs] using i.2.property)⟩⟩
lemma qU {ι: Type*} (F: eA ι)
    {τ: ι→ ι} (hr: F.Reflection τ)
    (ψ: Qaa→ ℝ) (ψ₀: ℝ→ ℝ) (χ: ι→ ℝ→ Qaa→ ℝ)
    (H: ℕ→ Qaa→ Qaa) (n: ℕ) (S: ι→ Finset ℤ)
    (hs: ∀ i j,j ∈ S (τ i) ↔ -j ∈ S i)
    (hχ: ∀ i s a,χ (τ i) s a= χ i (-s) a)
    (G: eA (cB S))
    (hGm: ∀ i,G.m i= i.2.val)
    (hGA: ∀ i,G.A i= uA ψ (χ i.1) (F.m i.1) H (F.A i.1) n i.2.val)
    (hGA₀: ∀ i,G.A₀ i= uB ψ₀ (χ i.1) (F.m i.1) (H n) (F.A i.1)
      ((i.2.val:ℝ)/n) i.2.val) :
    ∃ τG: cB S→ cB S,
      (∀ i, (τG i).1= τ i.1) ∧ G.Reflection τG:=by
  let τG:=sP τ S hs
  have hχ' i: χ (τ i) = fun s a=>χ i (-s) a:=funext (fun s=>funext (hχ i s))
  have hA i: F.A (τ i) = fun p=>conj (F.A i p) :=funext (hr.oH i)
  refine ⟨τG,fun _=>rfl,⟨?_,?_,?_⟩⟩
  · intro i
    simp only [hGm,τG,sP]
  · intro i p
    rw [hGA,hGA]
    change uA ψ (χ (τ i.1)) (F.m (τ i.1)) H (F.A (τ i.1)) n (-i.2.val) p= _
    rw [hχ',hr.index,hA,pU,Qbs]
  · intro i a x
    rw [hGA₀,hGA₀]
    change uB ψ₀ (χ (τ i.1)) (F.m (τ i.1)) (H n) (F.A (τ i.1))
      (((-i.2.val:ℤ):ℝ)/n) (-i.2.val) a x= _
    rw [hχ',hr.index,hA,pQ]
    simp only [Qcn,neg_div,Qbs]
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
open scoped Topology BigOperators
namespace PkT
structure yC where
  size: ℕ
  sign: Fin size→ ℤ
  domain: Fin size→ Set Cover
  dc: ∀ i,QaN (domain i)
  order: Fin size→ ℕ
namespace yC
def oI (Q: yC) (ε: ℝ) (F: dB) (V: ℝ→ ℝ)
    (G: dB) (W: ℝ→ ℝ) : Prop:=
  ∀ i x,x ∈ Q.domain i→ dist
    (QaD ℝ (Q.order i) (G.mapLift W (Q.sign i)) x)
    (QaD ℝ (Q.order i) (F.mapLift V (Q.sign i)) x) ≤ ε
lemma oI.mono {Q: yC} {ε η: ℝ} {F G: dB} {V W: ℝ→ ℝ}
    (h: Q.oI ε F V G W) (he: ε≤ η) : Q.oI η F V G W:=
  fun i x hx=>(h i x hx).trans he
lemma oI.trans {Q: yC} {ε η: ℝ} {F G H: dB}
    {V W U: ℝ→ ℝ} (h: Q.oI ε F V G W) (h' : Q.oI η G W H U) :
    Q.oI (ε+η) F V H U:=by
  intro i x hx
  exact (dist_triangle _ _ _).trans (by linarith [h i x hx,h' i x hx])
lemma ab (Q: yC) (F: dB) {V: ℝ→ ℝ}
    (g: yB V) (hV: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hJ: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) g.J₀) {ε: ℝ} (hε: 0 < ε) :
    ∀ᶠ n: ℕ in atTop,Q.oI ε F V (F.next g hV n) (fun a=>(1+g.J₀ a/n)/n) :=by
  have hj: ∀ᶠ n: ℕ in atTop, ∀ i: Fin Q.size, ∀ x ∈ Q.domain i,
      dist (QaD ℝ (Q.order i)
        (fun y=>F.backward (Q.sign i) (g.uD (Q.sign i:ℝ)
          ((n:ℝ)⁻¹,g.Δ n) (F.forward y))) x)
        (QaD ℝ (Q.order i) (F.mapLift V (Q.sign i)) x) < ε:=by
    apply eventually_all.2
    intro i
    simpa only [dB.mapLift,mM,QbI,dist_comm] using
      (Metric.tendstoUniformlyOn_iff.1 (g.tX hV hJ F.nM
        (F.cL (Q.sign i)) (Q.sign i:ℝ) (Q.dc i) (Q.order i))) ε hε
  filter_upwards [hj,eventually_gt_atTop 0] with n hn hnp
  intro i x hx
  rw [F.ub g hV hnp]
  exact (hn i x hx).le
end yC
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
theorem dX {ι: Type*} [QaG ι]
    (F: eA ι) {c: ℕ} (hc: 0 < c)
    (h0: ∀ x: ℝ, (c:ℝ)+F.V x ≠ 0)
    (χ: ι→ ℝ→ Qaa→ ℝ)
    (hχs: ∀ i,rB (χ i).uncurry)
    (hχc: ∀ i,Qak (χ i).uncurry)
    (hχ0: ∀ i a,χ i 0 a= 0)
    (hχb: ∀ i s a,0≤ χ i s a∧ χ i s a≤ 1)
    (hχW: ∀ i (C: Set ℝ) a s,cA C
      (fun x=>(F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0→ χ i s a= 1)
    {ε κ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) :
    ∃ δ: ℝ, ∃ fD: zB δ, ∃ L: ℝ, ∃ g: yB F.V,
      0 < δ∧ δ < 1/8∧ δ < κ∧ 0 < L∧ g.c= c∧
      g.J= zG fD L 0∧ g.J₀= gB fD L 0∧
      ∃ S: ℕ→ ι→ Finset ℤ,
        (∀ n,0 < n→ ∀ i j,j ∈ S n i ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0) ∧
        ∀ᶠ n: ℕ in atTop,0 < n∧
          ∃ G: eA (cB (S n)),
            G.bF∧ G.V= (fun x=>(1+g.J₀ x/n)/n) ∧
            (∀ i,G.m i= i.2.val) ∧
            (∀ i,G.A i= uA (vA fD) (χ i.1)
              (F.m i.1) g.H (F.A i.1) n i.2.val) ∧
            (∀ i,G.A₀ i= uB fD.ψ (χ i.1) (F.m i.1) (g.H n)
              (F.A i.1) ((i.2.val:ℝ)/n) i.2.val) ∧
            G.kC δ∧
            ∀ i, (∫ x: aA, ‖oA (F.m i) (F.A i) x-
              xD G i (rA (g.H n) x)‖^2 ∂bA) < ε∧
              (∫ z, |bD G i z-F.tA i z| ∂xA) < ε:=by
  classical
  obtain ⟨B,hB,hAB⟩ :=F.za
  have hden: 0 < 32*(B+1) :=by positivity
  obtain ⟨δ,hδ,hδall⟩ :=exists_between (QbG
    (QbG (by norm_num: (0:ℝ)<1/8) (QbA hε hden)) hκ)
  have hδhi:=hδall.trans_le (Qbu _ _)
  have hδκ:=hδall.trans_le (QbD _ _)
  have hδ' : δ < 1/8:=hδhi.trans_le (Qbu _ _)
  have hδB: 8*δ*B < ε/4:=by
    have hh:=(lt_div_iff₀ hden).mp (hδhi.trans_le (QbD _ _))
    nlinarith
  let fD:=ec δ hδ hδ'
  let Fc:=F.carrier (c:ℤ)
  have hXc i: Qac (χ i).uncurry:=(hχs i).continuous
  have hXW i s a: cA (Icc (Fc.l-Fc.R) (Fc.u+Fc.R))
      (fun x=>(Fc.m i:ℝ)*Fc.V x) (Fc.A₀ i a) s ≠ 0→ χ i s a= 1:=by
    simpa only [Fc,eA.carrier,QcW] using
      hχW i (Icc (F.l-F.R) (F.u+F.R)) a s
  have hzero i: 0 ∉ (fun x=>(Fc.m i:ℝ)*Fc.V x) '' Icc Fc.l Fc.u:=by
    rintro ⟨x,_hx,he⟩
    have hh: (F.m i:ℝ)*((c:ℝ)+F.V x) ≠ 0:=
      Qcx (by exact_mod_cast F.nonzero i) (h0 x)
    exact hh (by simpa only [Fc,eA.carrier,QcW] using he)
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,_hC,hrest⟩ :=
    lM Fc.nonzero Fc.tD Fc.two Fc.continuous_lift
      Fc.continuous_deriv Fc.iE Fc.fC Fc.lo Fc.uo Fc.lu Fc.oK
      Fc.periodic Fc.pB Fc.uC hzero Fc.aB Fc.pC
      (B:=fun _=>B) (fun _=>hB) hAB fD hδ hδ' hχs hXc hχc hχ0 hχb hXW
  have hsmall: 0 < ε/4:=by positivity
  have hCT i: ∀ᶠ L: ℝ in atTop,C i/L < ε/4:=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (Qdh hsmall)
  obtain ⟨L,hL,hCL⟩ :=((eventually_gt_atTop (0:ℝ)).and ((Filter.eventually_all).mpr hCT)).exists
  obtain ⟨hgeo,hgraph,hlimit,S,hSN,_hST,hTE,hgood⟩ :=hrest L hL 0
  let g: yB F.V:= {
    c:=c,pc:=hc, Δ:= Δ,H:=H,
    J:=zG fD L 0,J₀:=gB fD L 0,
    mc:=fun _=>rfl,xb:=sH fD L 0,
    ma:=hΔ,lb:=hΔt,oN:=hHc,
    tb:=by simpa only [Fc,eA.carrier,QcW] using hHe,
    eD:=hgeo,
    graph:=by simpa only [Fc,eA.carrier,QcW] using hgraph,
    yb:=by simpa only [Fc,eA.carrier,QcW] using hlimit }
  refine ⟨δ,fD,L,g,hδ,hδ',hδκ,hL,rfl,rfl,rfl,S,hTE,?_⟩
  filter_upwards [hgood (ε/4) hsmall] with n hn
  have hn0:=hn.1
  let Hl (n: ℕ) (x: ℝ) :=(n:ℝ)*((∫ t in 0..x,Fc.V t)+Δ n*x)
  have hHl n: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (Hl n) :=
    contDiff_const.mul ((mE Fc.pB).add (contDiff_const.mul Qbn))
  have hJs:=dE fD L 0
  have hJd x (hx: x ∈ Ioo δ (1-δ)) : 0 < Qad (gB fD L 0) x:=by
    rw [qM fD hδ L 0 hx]
    exact hL
  obtain ⟨G,hGm,hGA,hGA₀,hGV,hGo,hGl,hGu,hGmod⟩ :=aX
    F.m F.A H Hl χ (S n) (hSN n hn0) F.aB F.pC
    hχs hXc hHc hHl hHe fD hδ hδ' (yG fD L 0) hJs hJd hn0
  have heψ: ∀ x ∈ Ioc (0:ℝ) (0+1),vA fD (x:Qaa) = fD.ψ x:=by
    intro x hx
    rw [gI]
    exact kE ((Qau fD.ψ).trans
      (fD.lI.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
  have hsψ: Qam fD.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) :=by
    intro x hx
    have hh:=fD.lI hx
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  have hJinj: InjOn (gB fD L 0) (Ioo δ (1-δ)) :=by
    intro x hx y hy he
    rw [oF fD hδ L 0 ⟨hx.1.le,hx.2.le⟩,
      oF fD hδ L 0 ⟨hy.1.le,hy.2.le⟩] at he
    nlinarith
  have hGden (i: cB (S n)) : G.density i=
      qA (Ioo δ (1-δ)) (gB fD L 0) (vA fD)
        (χ i.1) (F.m i.1) H (F.A i.1) {i.2.val} n:=by
    apply aO G hGmod i (hGm i) (hGA i) ?_
      (sH fD L 0) hJs (fun _ _=>rfl) Qbg hJinj
      (fun x hx=>(hJd x hx).ne') (mC fD) fD.xG fD.eF
      heψ hsψ (hXc i.1) (hχs i.1) hHc hHl hHe (F.aB i.1)
      (F.pC i.1) hn0
    intro a
    obtain ⟨x,rfl⟩ :=Qef a
    change (G.V x:Qaa) = _
    rw [hGV]
    rfl
  have hgroup i: qA (Ioo δ (1-δ)) (gB fD L 0)
      (vA fD) (χ i) (F.m i) H (F.A i) (S n i) n= bD G i:=by
    have hh:=jI (m:=F.m i) hJs Qbg hJinj
      (fun x hx=>(hJd x hx).ne') fD.xG fD.eF heψ hsψ (hχs i)
      hHl hHe (F.pC i) hn0 (hSN n hn0 i) (fun _=>True)
    simp only [Finset.filter_true,ite_true] at hh
    rw [hh]
    unfold bD
    simp_rw [hGden]
  refine ⟨hn0,G,hGmod,hGV,hGm,hGA,hGA₀,⟨hGo,hGl,hGu,?_⟩,?_⟩
  · intro x hx
    rw [hGV]
    exact tL hn0 (hJd x hx)
  · intro i
    have hh:=hn.2 i
    dsimp only at hh
    rw [show Fc.m= F.m from rfl,show Fc.A= F.A from rfl] at hh
    have hv:=mV F G (vA fD) χ H n hGm hGA i
    have hde: (∫ z, |bD G i z-Fc.tA i z| ∂xA) =
        ∫ z, |bD G i z-F.tA i z| ∂xA:=by
      apply integral_congr_ae
      filter_upwards [F.cW (c:ℤ) i] with z hz
      rw [hz]
    change _∧ (∫ z, |bD G i z-F.tA i z| ∂xA) < ε
    rw [← hv] at hh
    refine ⟨hh.1.trans (by linarith),?_⟩
    have hds: (∫ z, |bD G i z-Fc.tA i z| ∂xA) < C i/L+4*δ*B+ε/4:=by
      change (∫ z, |bD G i z-dA (fun s=> ∫ a,
        cA (Icc (Fc.l-Fc.R) (Fc.u+Fc.R)) (fun x=>(Fc.m i:ℝ)*Fc.V x)
          (Fc.A₀ i a) s ∂Qaf) z| ∂xA) < _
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
structure vD {ι: Type*} (F: eA ι) where
  δ: ℝ
  fD: zB δ
  L: ℝ
  tY: 0 < δ
  yZ: δ < 1/8
  nc: 0 < L
  eD: yB F.V
  jc: eD.J₀= gB fD L 0
  n: ℕ
  positive: 0 < n
  χ: ι→ ℝ→ Qaa→ ℝ
  S: ι→ Finset ℤ
  indices: ∀ i j,j ∈ S i ↔ ∃ a,χ i ((j:ℝ)/n) a ≠ 0
  final: eA (cB S)
  qb: final.bF
  speed: final.V= (fun x=>(1+eD.J₀ x/n)/n)
  mode: ∀ i,final.m i= i.2.val
  oH: ∀ i,final.A i= uA (vA fD) (χ i.1)
    (F.m i.1) eD.H (F.A i.1) n i.2.val
  lift: ∀ i,final.A₀ i= uB fD.ψ (χ i.1) (F.m i.1) (eD.H n)
    (F.A i.1) ((i.2.val:ℝ)/n) i.2.val
  good: final.kC δ
namespace vD
variable {ι: Type*} {F: eA ι} (s: vD F)
def lE: QcH aA:=rA (s.eD.H s.n)
def rW (frame: dB) : dB:=
  frame.next s.eD F.pB s.n
lemma reflection {τ: ι→ ι} (hr: F.Reflection τ) (hτ: Involutive τ)
    (hχ: ∀ i x a,s.χ (τ i) x a= s.χ i (-x) a) :
    ∃ τG: cB s.S→ cB s.S,
      (∀ i, (τG i).1= τ i.1) ∧ Involutive τG∧ s.final.Reflection τG:=by
  have hs (i: ι) (j: ℤ) : j ∈ s.S (τ i) ↔ -j ∈ s.S i:=by
    rw [s.indices,s.indices]
    simp only [hχ,Qcn,neg_div]
  obtain ⟨τG,hparent,hrG⟩ :=qU F hr (vA s.fD)
    s.fD.ψ s.χ s.eD.H s.n s.S hs hχ s.final s.mode s.oH s.lift
  refine ⟨τG,hparent,?_,hrG⟩
  intro i
  have h₁: (τG (τG i)).1= i.1:=by rw [hparent,hparent,hτ]
  have h₂: (τG (τG i)).2.val= i.2.val:=by
    rw [← s.mode,hrG.index,hrG.index,Qbs,s.mode]
  have hext (a b: cB s.S) (hp: a.1= b.1) (hm: a.2.val= b.2.val) : a= b:=by
    rcases a with ⟨a,ja⟩
    rcases b with ⟨b,jb⟩
    dsimp only at hp hm
    subst b
    exact congrArg (Sigma.mk a) (QcB hm)
  exact hext _ _ h₁ h₂
end vD
theorem rU {ι: Type*} [QaG ι]
    (F: eA ι) {c: ℕ} (hc: 0 < c)
    (h0: ∀ x: ℝ, (c:ℝ)+F.V x ≠ 0)
    (χ: ι→ ℝ→ Qaa→ ℝ)
    (hχs: ∀ i,rB (χ i).uncurry)
    (hχc: ∀ i,Qak (χ i).uncurry)
    (hχ0: ∀ i a,χ i 0 a= 0)
    (hχb: ∀ i x a,0≤ χ i x a∧ χ i x a≤ 1)
    (hχW: ∀ i (C: Set ℝ) a x,cA C
      (fun t=>(F.m i:ℝ)*((c:ℝ)+F.V t)) (F.A₀ i a) x ≠ 0→ χ i x a= 1)
    (Q: yC) (frame: dB)
    {ε κ ζ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) (hζ: 0 < ζ) :
    ∃ s: vD F,s.χ= χ∧ s.eD.c= c∧ s.δ < κ∧
      Q.oI ζ frame F.V (s.rW frame) s.final.V∧
      ∀ i, (∫ x: aA, ‖oA (F.m i) (F.A i) x-
        xD s.final i (s.lE x)‖^2 ∂bA) < ε∧
        (∫ z, |bD s.final i z-F.tA i z| ∂xA) < ε:=by
  classical
  obtain ⟨δ,fD,L,g,hδ,hδ',hδκ,hL,hgc,_hgJ,hgJ₀,S,hS,hgood⟩ :=
    dX F hc h0 χ hχs hχc hχ0 hχb hχW hε hκ
  have hJs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) g.J₀:=by
    rw [hgJ₀]
    exact dE fD L 0
  obtain ⟨n,hn,hjet⟩ :=(hgood.and (Q.ab frame g F.pB hJs hζ)).exists
  obtain ⟨hnp,G,hGmod,hGV,hGm,hGA,hGA₀,hGgood,herr⟩ :=hn
  let s: vD F:= ⟨δ,fD,L,hδ,hδ',hL,g,hgJ₀,n,hnp,χ,S n,hS n hnp,
    G,hGmod,hGV,hGm,hGA,hGA₀,hGgood⟩
  refine ⟨s,rfl,hgc,hδκ,?_,herr⟩
  change Q.oI ζ frame F.V (frame.next g F.pB n) G.V
  rw [hGV]
  exact hjet
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
theorem tP {ι: Type*} [QaG ι]
    (F: eA ι) {τ: ι→ ι} (hr: F.Reflection τ) :
    ∃ c: ℕ,0 < c∧ (∀ x: ℝ, (c:ℝ)+F.V x ≠ 0) ∧
      ∃ χ: ι→ ℝ→ ℝ,
        (∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (χ i) ∧ Qak (χ i) ∧
          χ i 0=0∧ (∀ s,0≤ χ i s∧ χ i s≤ 1) ∧
          ∀ (C: Set ℝ) a s,cA C
            (fun x=>(F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0→ χ i s=1) ∧
        (∀ i j,F.m i ≠ F.m j→ Qce (Qam (χ i)) (Qam (χ j))) ∧
        (∀ i j,F.m i=F.m j→ χ i=χ j) ∧
        ∀ i s,χ (τ i) s=χ i (-s) :=by
  classical
  let m: Option ι→ ℤ:=fun i=>i.elim 1 F.m
  have hm (i: Option ι) : m i ≠ 0:=by
    cases i with
    | none=>norm_num [m]
    | some i=>exact F.nonzero i
  obtain ⟨c,hc,hc0,hsep⟩ :=xN m F.periodic.lift hm F.wJ
  let V: ℝ→ ℝ:=fun x=>(c:ℝ)+F.V x
  have h0 (x: ℝ) : V x ≠ 0:=by simpa [m,V] using hc0 none (x:Qaa)
  have hV: Qac V:=continuous_const.add F.pB.continuous
  let M:= ↥(range F.m)
  let: Finite M:=(finite_range F.m).to_subtype
  let a (i: ι) : M:= ⟨F.m i,mem_range_self i⟩
  let negM (k: M) : M:= ⟨-k.val,by
    obtain ⟨i,hi⟩ :=k.property
    exact ⟨τ i,by simp only [hr.index,hi]⟩⟩
  have hneg (i: ι) : a (τ i)=negM (a i) :=QcB (hr.index i)
  have hnn (k: M) : negM (negM k)=k:=QcB (Qbs _)
  let E (k: M) :=(fun x=>(k.val:ℝ)*V x) '' Icc F.l F.u
  have hEc k: QaN (E k) :=isCompact_Icc.image (continuous_const.mul hV)
  have hEd: Pairwise (Qce on E) :=by
    intro k l hkl
    obtain ⟨i,hi⟩ :=k.property
    obtain ⟨j,hj⟩ :=l.property
    apply Set.disjoint_left.mpr
    rintro s ⟨x,_hx,hx⟩ ⟨y,_hy,hy⟩
    have he: (F.m i:ℝ)*((c:ℝ)+F.V x)=(F.m j:ℝ)*((c:ℝ)+F.V y) :=by
      rw [hi,hj]; exact hx.trans hy.symm
    exact hkl (QcB (hi.symm.trans ((hsep (some i) (some j) (x:Qaa) (y:Qaa) he).trans hj)))
  have hEU k: E k ⊆ ({0}:Set ℝ)ᶜ:=by
    rintro s ⟨x,_hx,rfl⟩ hs
    obtain ⟨i,hi⟩ :=k.property
    exact Qcx (by rw [← hi]; exact_mod_cast F.nonzero i) (h0 x) hs
  obtain ⟨ξ,hξ,hξd⟩ :=jN E (fun _=>({0}:Set ℝ)ᶜ)
    hEc (fun _=>isOpen_compl_singleton) hEU hEd
  let χ: ι→ ℝ→ ℝ:=fun i s=>ξ (a i) s*ξ (negM (a i)) (-s)
  have hsub i: Qam (χ i) ⊆ Qam (ξ (a i)) :=tsupport_mul_subset_left
  have hre (k: M) {s: ℝ} (hs: s ∈ E k) : -s ∈ E (negM k) :=by
    obtain ⟨x,hx,rfl⟩ :=hs
    exact ⟨x,hx,by simp only [negM,Qcn,neg_mul]⟩
  refine ⟨c,hc,h0,χ,fun i=> ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact (hξ (a i)).1.mul ((hξ (negM (a i))).1.comp contDiff_id.neg)
  · exact (hξ (a i)).2.1.mul_right
  · by_contra hn
    exact (hξ (a i)).2.2.1 (hsub i (Qau (χ i) hn)) rfl
  · intro s
    exact ⟨QbN ((hξ (a i)).2.2.2.1 s).1 ((hξ (negM (a i))).2.2.2.1 (-s)).1,
      (mul_le_mul ((hξ (a i)).2.2.2.1 s).2 ((hξ (negM (a i))).2.2.2.1 (-s)).2
        ((hξ (negM (a i))).2.2.2.1 (-s)).1 zero_le_one).trans (by norm_num)⟩
  · intro C z s hs
    have he: s ∈ E (a i) :=bI
      ((F.fC i z).trans Ioc_subset_Icc_self) hs
    have h1:=((hξ (a i)).2.2.2.2 s he).self_of_nhds
    have h2:=((hξ (negM (a i))).2.2.2.2 (-s) (hre _ he)).self_of_nhds
    change ξ (a i) s=1 at h1
    change ξ (negM (a i)) (-s)=1 at h2
    simp only [χ,h1,h2,QaX]
  · intro i j hij
    exact (hξd (fun h=>hij (congrArg Subtype.val h))).mono (hsub i) (hsub j)
  · intro i j hij
    have he: a i=a j:=QcB hij
    simp only [χ,he]
  · intro i s
    simp only [χ,hneg,hnn,Qbs,QaT]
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
def vE {X: Type*} (F: X→ ℂ) (x: X) : ℝ≥0∞ :=
  Qap (‖F x‖ ^ 2)
lemma sM {X: Type*} [Qas X] {F: X→ ℂ}
    (hF: Qai F) : Qai (vE F) :=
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
lemma sF {A: Qaa × Qaa→ ℂ}
    (hA: MemLp A 2 nA) (m: ℤ) : MemLp (oA m A) 2 bA:=by
  have hbase: MemLp (fun x: aA=>A x.2) 2 bA:=
    hA.comp_measurePreserving measurePreserving_snd
  apply hbase.congr_norm
  · exact hbase.aestronglyMeasurable.mul
      (((Qaj m).continuous.comp Qaz).aestronglyMeasurable)
  · filter_upwards [] with x
    simp only [oA,Qay,QcF,QbB,QaE]
lemma tM {A B: Qaa × Qaa→ ℂ}
    (hA: MemLp A 2 nA) (hB: MemLp B 2 nA) (m k: ℤ) :
    (∫ x: aA,Qav ℂ (oA m A x)*oA k B x ∂bA) =
      if m= k then ∫ ua,Qav ℂ (A ua)*B ua ∂nA else 0:=by
  have hi: Integrable (fun x: aA=>
      Qav ℂ (oA m A x)*oA k B x) bA:=
    (sF hA m).star.integrable_mul (sF hB k)
  rw [MeasureTheory.integral_prod_symm _ hi]
  have he (ua: Qaa × Qaa) :
      (∫ θ: Qaa,Qav ℂ (oA m A (θ,ua))*oA k B (θ,ua)
        ∂Qaf) =
      (Qav ℂ (A ua)*B ua)*(if m= k then 1 else 0) :=by
    simp only [oA,QbS]
    have hr (θ: Qaa) :
        Qav ℂ (A ua)*Qav ℂ (Qaj m θ)*(B ua*Qaj k θ) =
        (Qav ℂ (A ua)*B ua)*(Qav ℂ (Qaj m θ)*Qaj k θ) :=by ring
    simp_rw [hr]
    rw [integral_const_mul,uG]
  simp_rw [he]
  split_ifs <;> simp
lemma xQ {X: Type*} [Qas X] {ν: Measure X}
    {A: X→ ℂ} (hA: MemLp A 2 ν) {ζ: X→ Qaa}
    (hζ: Qai ζ) (n: ℤ) :
    MemLp (fun x=>Qaj n (ζ x)*A x) 2 ν:=by
  apply hA.congr_norm
  · exact (((Qaj n).continuous.measurable.comp hζ).aestronglyMeasurable).mul
      hA.aestronglyMeasurable
  · filter_upwards [] with x
    simp only [Qay,QcF,QbB,QaX]
lemma iO {A: Qaa × Qaa→ ℂ}
    (hA: MemLp A 2 nA) {φ: Qaa→ Qaa} (hφ: Qai φ)
    (m n: ℤ) :
    (∫ x: aA,Qav ℂ (oA m A x)*
      oA m A (iC φ n x) ∂bA) =
    ∫ ua: Qaa × Qaa,
      Qaj n (m • φ ua.1)*(‖A ua‖^2: ℝ) ∂nA:=by
  let B: Qaa × Qaa→ ℂ:=
    fun ua=>Qaj n (m • φ ua.1)*A ua
  have hB: MemLp B 2 nA:=xQ hA
    ((hφ.comp Qba).const_smul m) n
  have he: ∀ x,oA m A (iC φ n x) = oA m B x:=by
    intro x
    rw [uJ]
    dsimp [oA,B]
    ring
  simp_rw [he]
  rw [tM hA hB,if_pos rfl]
  apply integral_congr_ae
  filter_upwards [] with ua
  dsimp only [B]
  rw [show Qav ℂ (A ua)*(Qaj n (m • φ ua.1)*A ua) =
    Qaj n (m • φ ua.1)*(Qav ℂ (A ua)*A ua) by ring,yI]
lemma sU {φ: Qaa→ Qaa} (hφ: Qai φ)
    {A: Qaa × Qaa→ ℂ} (hAm: Qai A)
    (hA: MemLp A 2 nA) (m n: ℤ) :
    (∫ z,Qaj n z ∂zA φ m A) =
      ∫ x: aA,Qav ℂ (oA m A x)*
        oA m A (iC φ n x) ∂bA:=by
  rw [iO hA hφ]
  unfold zA
  erw [integral_map ((hφ.comp Qba).const_smul m).aemeasurable
    (Qaj n).continuous.aestronglyMeasurable]
  erw [Qds
    (hAm.norm.pow_const 2).ennreal_ofReal (by filter_upwards [] with ua; finiteness)]
  apply integral_congr_ae
  filter_upwards [] with ua
  simp only [QbT,Pi.smul_apply]
  rw [Qbj (Qaq _),Complex.real_smul,QaT]
def uF (o: ℝ) (z: Qaa) : ℝ:=
  ((QdY 1 o) z).1
lemma yY (o: ℝ) (z: Qaa) :
    (uF o z: Qaa) = z:=by
  exact AddCircle.coe_equivIoc (p:=1) (a:=o) (y:=z)
lemma jO (n: ℤ) :
    (∫ z: Qaa,Qaj n z ∂Qaf) =
      if n= 0 then 1 else 0:=by
  have hh:=uG 0 n
  simpa only [fourier_zero,map_one,QaX,eq_comm] using hh
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace PkT
section FinitePacket
variable {ι: Type*} [QaG ι] [Qas ι] [QcX ι]
abbrev oE: Measure (ι × (Qaa × Qaa)) :=
  Measure.count.prod nA
def gA (m: ι→ ℤ) (A: ι→ Qaa × Qaa→ ℂ)
    (x: aA) : ℂ:= ∑ i,oA (m i) (A i) x
def xJ (φ: Qaa→ Qaa) (m: ι→ ℤ)
    (x: ι × (Qaa × Qaa)) : Qaa:=m x.1 • φ x.2.1
lemma dI {φ: Qaa→ Qaa} (hφ: Qai φ)
    (m: ι→ ℤ) : Qai (xJ φ m) :=
  Qdq (fun i=>(hφ.comp Qba).const_smul (m i))
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma gC {m: ι→ ℤ} {A: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,MemLp (A i) 2 nA) : MemLp (gA m A) 2 bA:=by
  exact memLp_finsetSum _ (fun i _=>sF (hA i) (m i))
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma eX (m: ι→ ℤ) (A B: ι→ Qaa × Qaa→ ℂ) :
    gA m (fun i x=>A i x-B i x) =
      fun x=>gA m A x-gA m B x:=by
  funext x
  simp only [gA,oA,sub_mul,Qdn]
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma nS {m: ι→ ℤ} (hm: Injective m)
    {A B: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,MemLp (A i) 2 nA) (hB: ∀ i,MemLp (B i) 2 nA) :
    (∫ x,conj (gA m A x)*gA m B x ∂bA) =
      ∑ i, ∫ x,conj (A i x)*B i x ∂nA:=by
  classical
  have hi i j: Integrable (fun x=>conj (oA (m i) (A i) x)*oA (m j) (B j) x) bA:=
    (sF (hA i) (m i)).star.integrable_mul (sF (hB j) (m j))
  simp only [gA,map_sum,Finset.sum_mul,Qdt]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hi j i))]
  simp_rw [integral_finsetSum _ (fun j _=>hi j _),tM (hA _) (hB _)]
  simp only [hm.eq_iff]
  simp
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma jZ {m: ι→ ℤ} (hm: Injective m)
    {A: ι→ Qaa × Qaa→ ℂ} (hA: ∀ i,MemLp (A i) 2 nA) :
    (∫ x, ‖gA m A x‖^2 ∂bA) =
      ∑ i, ∫ x, ‖A i x‖^2 ∂nA:=by
  have hh:=nS hm hA hA
  simp only [yI,integral_complex_ofReal,← Complex.ofReal_sum] at hh
  exact Complex.ofReal_injective hh
lemma wI {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 nA) :
    Integrable (fun x: ι × (Qaa × Qaa) => ‖A x.1 x.2‖^2) oE:=by
  refine (integrable_prod_iff ?_).2 ⟨?_,?_⟩
  · exact ((Qdq hAm).norm.pow_const 2).aestronglyMeasurable
  · exact Eventually.of_forall (fun i=>(hA i).integrable_norm_pow (by norm_num))
  · exact Integrable.of_finite
lemma oS {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 nA) :
    (∫ x: ι × (Qaa × Qaa), ‖A x.1 x.2‖^2 ∂oE) =
      ∑ i, ∫ x, ‖A i x‖^2 ∂nA:=by
  rw [integral_prod _ (wI hAm hA),integral_count]
lemma pE {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 nA) :
    MemLp (fun x: ι × (Qaa × Qaa) =>A x.1 x.2) 2 oE:=by
  exact (memLp_two_iff_integrable_sq_norm
    (Qdq hAm).aestronglyMeasurable).2
      (wI hAm hA)
end FinitePacket
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace PkT
lemma uP {f g: aA→ ℂ}
    (hf: MemLp f 2 bA) (hg: MemLp g 2 bA) :
    jA f g= (eLpNorm (fun x=>f x-g x) 2 bA).toReal:=by
  rw [wC hf hg,← hf.toLp_sub hg,Lp.norm_toLp]
  rfl
lemma db (m: ℤ) {A: Qaa × Qaa→ ℂ}
    (hA: AEStronglyMeasurable A nA) :
    eLpNorm (oA m A) 2 bA= eLpNorm A 2 nA:=by
  have hn (x: aA) : ‖oA m A x‖ = ‖A x.2‖ :=by
    simp only [oA,Qay,QcF,QbB,QaE]
  have hbase: AEStronglyMeasurable (fun point: aA=>A point.2) bA:=
    hA.comp_measurePreserving measurePreserving_snd
  have hpacket: AEStronglyMeasurable (oA m A) bA:=
    hbase.mul (((Qaj m).continuous.comp Qaz).aestronglyMeasurable)
  refine (eLpNorm_congr_norm_ae (Qbk hn)).trans ?_
  exact eLpNorm_comp_measurePreserving hA measurePreserving_snd
lemma kZ {A B: Qaa × Qaa→ ℂ}
    (hA: MemLp A 2 nA) (hB: MemLp B 2 nA) (m: ℤ) :
    jA (oA m A) (oA m B) = (eLpNorm (fun x=>A x-B x) 2 nA).toReal:=by
  rw [uP (sF hA m) (sF hB m)]
  have he: (fun x=>oA m A x-oA m B x) = oA m (fun x=>A x-B x) :=by
    funext x; simp only [oA,sub_mul]
  rw [he]
  exact congrArg Qec
    (db m (hA.aestronglyMeasurable.sub hB.aestronglyMeasurable))
lemma fX {A B: Qaa × Qaa→ ℂ}
    (hA: MemLp A 2 nA) (hB: MemLp B 2 nA) (m: ℤ) {ε: ℝ}
    (hε: 0 < ε) (hAB: eLpNorm (fun x=>A x-B x) 2 nA < Qap ε) :
    jA (oA m A) (oA m B) < ε:=by
  rw [kZ hA hB]
  exact (ENNReal.toReal_lt_toReal (hA.sub hB).eLpNorm_ne_top ENNReal.ofReal_ne_top).2 hAB |>.trans_eq
    (Qbj hε.le)
lemma lZ {f g h j: aA→ ℂ}
    (hf: MemLp f 2 bA) (hg: MemLp g 2 bA)
    (hh: MemLp h 2 bA) (hj: MemLp j 2 bA) :
    jA (fun x=>f x+h x) (fun x=>g x+j x) ≤ jA f g+jA h j:=by
  change jA (f+h) (g+j) ≤ _
  rw [wC (hf.add hh) (hg.add hj),hf.toLp_add hh,hg.toLp_add hj]
  rw [show hf.toLp f+hh.toLp h-(hg.toLp g+hj.toLp j) =
    (hf.toLp f-hg.toLp g)+(hh.toLp h-hj.toLp j) by abel]
  simpa only [wC hf hg,wC hh hj] using
    Qcy (hf.toLp f-hg.toLp g) (hh.toLp h-hj.toLp j)
lemma gX {ι: Type*} [QaG ι]
    {m: ι→ ℤ} {A B: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,MemLp (A i) 2 nA) (hB: ∀ i,MemLp (B i) 2 nA)
    {ε: ℝ} (hε: 0 < ε)
    (hAB: ∀ i,eLpNorm (fun x=>A i x-B i x) 2 nA <
      Qap (ε/(Qbd ι+1))) :
    jA (gA m A) (gA m B) < ε:=by
  have hc: (0:ℝ) < Qbd ι+1:=by positivity
  have he: 0 < ε/(Qbd ι+1) :=QbA hε hc
  calc
    _≤ ∑ i,jA (oA (m i) (A i)) (oA (m i) (B i)) :=
      wQ (fun i=>sF (hA i) _) (fun i=>sF (hB i) _)
    _≤ ∑ _i: ι,ε/(Qbd ι+1) :=QdI
      (fun i _=>(fX (hA i) (hB i) (m i) he (hAB i)).le)
    _ < ε:=by
      simp only [QdW,Finset.card_univ,nsmul_eq_mul]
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
namespace vD
variable {ι κ: Type*} {F: eA ι} (s: vD F)
def reindex (r: κ→ ι) : vD (F.reindex r) where
  δ:=s.δ
  fD:=s.fD
  L:=s.L
  tY:=s.tY
  yZ:=s.yZ
  nc:=s.nc
  eD:=s.eD
  jc:=s.jc
  n:=s.n
  positive:=s.positive
  χ:=fun k=>s.χ (r k)
  S:=fun k=>s.S (r k)
  indices:=fun k=>s.indices (r k)
  final:=s.final.reindex (fun p=> ⟨r p.1,p.2⟩)
  qb:= ⟨fun _k=>s.qb.1 _,fun _k=>s.qb.2 _⟩
  speed:=s.speed
  mode:=fun _k=>s.mode _
  oH:=fun _k=>s.oH _
  lift:=fun _k=>s.lift _
  good:=s.final.vb _ s.good
lemma fW (r: κ→ ι)
    (hd: Pairwise (fun i j: κ=>Qce (s.S (r i)) (s.S (r j)))) :
    Injective (s.reindex r).final.m:=by
  intro i j hij
  apply bX hd
  simpa only [(s.reindex r).mode] using hij
lemma tU [QaG ι] :
    gA s.final.m s.final.A= fun x=> ∑ i,xD s.final i x:=by
  funext x
  simp only [gA,xD,Fintype.sum_sigma]
lemma pS [QaG ι] {ε: ℝ} (hε: 0 < ε)
    (he: ∀ i,sC (oA (F.m i) (F.A i))
      (xD s.final i ∘ s.lE) < (ε/(Qbd ι+1))^2) :
    jA (gA F.m F.A)
      (gA s.final.m s.final.A ∘ s.lE) < ε:=by
  have hFc i: MemLp (oA (F.m i) (F.A i)) 2 bA:=
    (qD (F.aB i)).memLp_of_hasCompactSupport (Qao _)
  have hGc i: MemLp (xD s.final i ∘ s.lE) 2 bA:=
    ((eW s.final i).comp (kD (s.eD.oN s.n))).memLp_of_hasCompactSupport
      (Qao _)
  have hc: (0:ℝ) < Qbd ι+1:=by positivity
  have he' i: jA (oA (F.m i) (F.A i)) (xD s.final i ∘ s.lE) <
      ε/(Qbd ι+1) :=(pK _ _ (QbA hε hc)).2 (he i)
  rw [s.tU]
  calc
    _≤ ∑ i,jA (oA (F.m i) (F.A i)) (xD s.final i ∘ s.lE) :=
      wQ hFc hGc
    _≤ ∑ _i: ι,ε/(Qbd ι+1) :=QdI (fun i _=>(he' i).le)
    _ < ε:=by
      simp only [QdW,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc]
      apply (div_lt_iff₀ hc).2
      nlinarith
end vD
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
theorem hX {ι: Type*} [QaG ι]
    (F: eA ι) (τ: ι→ ι) (hτ: Involutive τ) (hr: F.Reflection τ)
    (Q: yC) (frame: dB)
    {ε κ ζ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) (hζ: 0 < ζ) :
    ∃ s: vD F,s.δ < κ∧
      Q.oI ζ frame F.V (s.rW frame) s.final.V∧
      (∀ i j,F.m i ≠ F.m j→ Qce (s.S i) (s.S j)) ∧
      (∀ i x a,s.χ (τ i) x a=s.χ i (-x) a) ∧
      (∃ σ,Involutive σ∧ s.final.Reflection σ∧ ∀ i, (σ i).1=τ i.1) ∧
      ∀ i,sC (oA (F.m i) (F.A i))
        (xD s.final i ∘ s.lE) < ε∧
        (∫ z, |bD s.final i z-F.tA i z| ∂xA) < ε:=by
  obtain ⟨c,hc,h0,χ,hχ,hd,_he,hrχ⟩ :=tP F hr
  obtain ⟨s,hsχ,_hsc,hsδ,hjet,hs⟩ :=rU F hc h0 (fun i x _=>χ i x)
    (fun i=>(hχ i).1.comp Qbh)
    (fun i=>kN (hχ i).2.1)
    (fun i _=>(hχ i).2.2.1) (fun i x _=>(hχ i).2.2.2.1 x)
    (fun i=>(hχ i).2.2.2.2) Q frame hε hκ hζ
  refine ⟨s,hsδ,hjet,?_,?_,?_,hs⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    obtain ⟨a,ha⟩ :=(s.indices i k).mp hki
    obtain ⟨b,hb⟩ :=(s.indices j k).mp hkj
    rw [hsχ] at ha hb
    exact Set.disjoint_left.mp (hd i j hij) (Qau _ ha) (Qau _ hb)
  · intro i x a
    simpa only [hsχ] using hrχ i x
  · obtain ⟨σ,hroot,hσ,hrσ⟩ :=s.reflection hr hτ (by simpa only [hsχ] using fun i x _=>hrχ i x)
    exact ⟨σ,hσ,hrσ,hroot⟩
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators
namespace PkT
namespace eA
lemma vX {ι κ: Type*} {F: eA ι} {G: eA κ}
    {i: ι} {j: κ} (hm: F.m i=G.m j) (hA: F.A i=G.A j) (hV: F.V=G.V) :
    F.tA i=ᵐ[Qaf] G.tA j:=by
  have hv: F.periodic.lift=G.periodic.lift:=by
    funext x
    obtain ⟨x,rfl⟩ :=Qef x
    exact QcC hV x
  have he: AddCircle.haarAddCircle.withDensity (fun z=>Qap (F.tA i z)) =
      AddCircle.haarAddCircle.withDensity (fun z=>Qap (G.tA j z)) :=by
    rw [← F.gE i,← G.gE j,hm,hA,hv]
  have h:=(withDensity_eq_iff_of_sigmaFinite
    (F.lD i).ennreal_ofReal.aemeasurable
    (G.lD j).ennreal_ofReal.aemeasurable).mp he
  filter_upwards [h] with z hz
  have hh:=congrArg Qec hz
  simpa only [Qbj (F.oD i z),
    Qbj (G.oD j z)] using hh
lemma qS {ι κ: Type*} (F: eA ι) (G: eA κ)
    {δ: ℝ} (hδ: 0≤ δ) (hgF: F.kC δ) (hgG: G.kC δ) (hV: G.V=F.V) (i: ι) :
    (F.append G hδ hgF hgG hV).tA (QaP i) =ᵐ[Qaf] F.tA i:=
  vX rfl rfl rfl
end eA
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma jL {ι: Type*} [QaG ι]
    {p q: ι→ Qaa→ ℝ} (hp: ∀ i,Integrable (p i) xA)
    (hq: ∀ i,Integrable (q i) xA) :
    (∫ z, |(∑ i,p i z)-(∑ i,q i z)| ∂xA) ≤
      ∑ i, ∫ z, |p i z-q i z| ∂xA:=by
  simp_rw [← Qdn]
  calc
    _≤ ∫ z, ∑ i, |p i z-q i z| ∂xA:=integral_mono
      ((integrable_finsetSum _ (fun i _=>(hp i).sub (hq i))).abs)
      (integrable_finsetSum _ (fun i _=>((hp i).sub (hq i)).abs))
      (fun z=>Qez _ _)
    _= _:=integral_finsetSum _ (fun i _=>((hp i).sub (hq i)).abs)
namespace vD
variable {ι: Type*} [QaG ι] {F: eA ι} (s: vD F)
lemma mb {ε: ℝ} (hε: 0 < ε)
    (he: ∀ i, (∫ z, |bD s.final i z-F.tA i z| ∂xA) <
      ε/(Qbd ι+1)) :
    (∫ z, |(∑ j,s.final.tA j z)-(∑ i,F.tA i z)| ∂xA) < ε:=by
  have heq (z: Qaa) : (∑ j,s.final.tA j z)=∑ i,bD s.final i z:=by
    simp only [s.final.xZ s.qb,bD,Fintype.sum_sigma]
  simp_rw [heq]
  calc
    _≤ ∑ i, ∫ z, |bD s.final i z-F.tA i z| ∂xA:=
      jL
        (fun i=>mR (lV s.final i)) F.bH
    _≤ ∑ _i: ι,ε/(Qbd ι+1) :=QdI (fun i _=>(he i).le)
    _ < ε:=by
      have hc: (0:ℝ) < Qbd ι+1:=by positivity
      simp only [QdW,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc]
      apply (div_lt_iff₀ hc).2
      nlinarith
end vD
theorem mZ {ι κ: Type*} [QaG ι] [QaG κ]
    (F: eA ι) (H: eA κ) (hmi: Injective F.m)
    {δ: ℝ} (hδ: 0≤ δ) (hgF: F.kC δ) (hgH: H.kC δ) (hV: H.V=F.V)
    (τ: ι→ ι) (σ: κ→ κ) (hτ: Involutive τ) (hσ: Involutive σ)
    (hrF: F.Reflection τ) (hrH: H.Reflection σ)
    (Q: yC) (frame: dB)
    {ε η ζ: ℝ} (hε: 0 < ε) (hη: 0 < η) (hζ: 0 < ζ) :
    ∃ s: vD (F.append H hδ hgF hgH hV),
      s.δ < η∧ Q.oI ζ frame F.V (s.rW frame) s.final.V∧
      Injective (s.reindex QaP).final.m∧
      (∃ τ',Involutive τ' ∧ (s.reindex QaP).final.Reflection τ') ∧
      (∃ σ',Involutive σ' ∧ (s.reindex QbH).final.Reflection σ') ∧
      jA (gA F.m F.A)
        (gA (s.reindex QaP).final.m (s.reindex QaP).final.A ∘ s.lE) < ε∧
      jA (gA H.m H.A)
        (gA (s.reindex QbH).final.m (s.reindex QbH).final.A ∘ s.lE) < ε∧
      (∫ z, |(∑ j, (s.reindex QaP).final.tA j z)-
        (∑ i,F.tA i z)| ∂xA) < ε:=by
  classical
  let U:=F.append H hδ hgF hgH hV
  let r: ι ⊕ κ→ ι ⊕ κ:=Sum.map τ σ
  have hr: U.Reflection r:=F.aU H hδ hgF hgH hV hrF hrH
  have hri: Involutive r:=by
    intro i; cases i with
    | inl i=>exact congrArg QaP (hτ i)
    | inr i=>exact congrArg QbH (hσ i)
  let a:=ε/(Qbd ι+1)
  let b:=ε/(Qbd κ+1)
  have ha: 0 < a:=QbA hε (by positivity)
  have hb: 0 < b:=QbA hε (by positivity)
  have he: 0 < min (min (a^2) (b^2)) a:=QbG (QbG (sq_pos_of_pos ha) (sq_pos_of_pos hb)) ha
  obtain ⟨s,hsδ,hjet,hd,hχ,_hr,hs⟩ :=hX U r hri hr Q frame he hη hζ
  refine ⟨s,hsδ,hjet,?_,?_,?_,?_,?_,?_⟩
  · apply s.fW
    intro i j hij
    exact hd (QaP i) (QaP j) (fun he=>hij (hmi he))
  · have hh: (U.reindex QaP).Reflection τ:=U.mS hr (fun _=>rfl)
    obtain ⟨τ',_,hi,hh'⟩ :=(s.reindex QaP).reflection hh hτ (fun i x a=>hχ (QaP i) x a)
    exact ⟨τ',hi,hh'⟩
  · have hh: (U.reindex QbH).Reflection σ:=U.mS hr (fun _=>rfl)
    obtain ⟨σ',_,hi,hh'⟩ :=(s.reindex QbH).reflection hh hσ (fun i x a=>hχ (QbH i) x a)
    exact ⟨σ',hi,hh'⟩
  · exact (s.reindex QaP).pS hε (fun i=>
      ((hs (QaP i)).1.trans_le ((Qbu _ _).trans (Qbu _ _))))
  · exact (s.reindex QbH).pS hε (fun i=>
      ((hs (QbH i)).1.trans_le ((Qbu _ _).trans (QbD _ _))))
  · have hh:=(s.reindex QaP).mb hε (fun i=>
      ((hs (QaP i)).2.trans_le (QbD _ _)))
    have heq: (fun z=> ∑ i, (U.reindex QaP).tA i z) =ᵐ[xA]
        (fun z=> ∑ i,F.tA i z) :=by
      filter_upwards [ae_all_iff.2 (fun i=>F.qS H hδ hgF hgH hV i)] with z hz
      exact Qbt rfl (fun i _=>hz i)
    rwa [integral_congr_ae (heq.mono (fun z hz=>congrArg (fun t=> |(∑ j, (s.reindex QaP).final.tA j z)-t|) hz))] at hh
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace PkT
section FinitePacket
variable {ι: Type*} [QaG ι] [Qas ι] [QcX ι]
def eC (φ: Qaa→ Qaa) (m: ι→ ℤ)
    (A: ι→ Qaa × Qaa→ ℂ) : Measure Qaa:=
  (oE.withDensity (vE (fun x=>A x.1 x.2))).map
    (xJ φ m)
lemma qE {φ: Qaa→ Qaa}
    (hφ: Qai φ) (m: ι→ ℤ) {A: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,Qai (A i)) :
    eC φ m A= ∑ i,zA φ (m i) (A i) :=by
  classical
  ext s hs
  have hz:=dI hφ m
  have hAm: Qai (fun x: ι × (Qaa × Qaa) =>A x.1 x.2) :=
    Qdq hA
  have he:=sM hAm
  rw [eC,Measure.map_apply hz hs,withDensity_apply _ (hz hs),
    ← lintegral_indicator (hz hs)]
  rw [lintegral_prod _ (he.indicator (hz hs)).aemeasurable,lintegral_count,tsum_fintype,
    Measure.finsetSum_apply]
  apply Qbt rfl
  intro i _
  have hzi: Qai (fun ua: Qaa × Qaa=>m i • φ ua.1) :=
    (hφ.comp Qba).const_smul (m i)
  rw [zA,Measure.map_apply hzi hs,withDensity_apply _ (hzi hs),
    ← lintegral_indicator (hzi hs)]
  apply lintegral_congr
  intro ua
  simp only [indicator_apply,mem_preimage,xJ,vE]
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma zZ (φ: Qaa→ Qaa) (m: ι→ ℤ)
    (A: ι→ Qaa × Qaa→ ℂ) (n: ℤ) (x: aA) :
    gA m A (iC φ n x) =
      gA m (fun i ua=>Qaj n (m i • φ ua.1) * A i ua) x:=by
  apply Qbt rfl
  intro i _
  rw [uJ]
  dsimp only [oA]
  ring
omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma oV {φ: Qaa→ Qaa} (hφ: Qai φ)
    {m: ι→ ℤ} (hm: Injective m) {A: ι→ Qaa × Qaa→ ℂ}
    (hA: ∀ i,MemLp (A i) 2 nA) (n: ℤ) :
    (∫ x,conj (gA m A x) * gA m A (iC φ n x)
      ∂bA) =
      ∑ i, ∫ ua,Qaj n (m i • φ ua.1) * (‖A i ua‖^2: ℝ) ∂nA:=by
  simp_rw [zZ]
  have hB: ∀ i,MemLp (fun ua=>Qaj n (m i • φ ua.1) * A i ua) 2 nA:=
    fun i=>xQ (hA i) ((hφ.comp Qba).const_smul (m i)) n
  rw [nS hm hA hB]
  apply Qbt rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with ua
  rw [show conj (A i ua) * (Qaj n (m i • φ ua.1) * A i ua) =
    Qaj n (m i • φ ua.1) * (conj (A i ua) * A i ua) by ring,yI]
lemma vP {m: ι→ ℤ} (hm: Injective m)
    {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 nA) :
    (∫ x: ι × (Qaa × Qaa), ‖A x.1 x.2‖^2 ∂oE) =
      ∫ x, ‖gA m A x‖^2 ∂bA:=by
  rw [oS hAm hA,jZ hm hA]
end FinitePacket
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace PkT
lemma wX {X: Type*} [Qas X] {μ: Measure X} {F: X→ ℂ}
    (hF: MemLp F 2 μ) : IsFiniteMeasure (μ.withDensity (vE F)) :=by
  apply isFiniteMeasure_withDensity
  have hf:=(hasFiniteIntegral_iff_norm _).1
    (hF.integrable_norm_pow (by norm_num: (2: ℕ) ≠ 0)).hasFiniteIntegral
  simpa only [vE,Qar,abs_pow,abs_norm] using hf.ne
lemma nR {φ: Qaa→ Qaa} (m: ℤ)
    {A: Qaa × Qaa→ ℂ} (hA: MemLp A 2 nA) :
    IsFiniteMeasure (zA φ m A) :=by
  let:=wX hA
  exact Measure.isFiniteMeasure_map (nA.withDensity (vE A)) _
section FinitePacket
variable {ι: Type*} [QaG ι] [Qas ι] [QcX ι]
lemma oR {φ: Qaa→ Qaa} (hφ: Qai φ)
    {m: ι→ ℤ} (hm: Injective m) {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 nA) (n: ℤ) :
    (∫ x,conj (gA m A x)*gA m A (iC φ n x)
      ∂bA) = ∫ z,Qaj n z ∂eC φ m A:=by
  rw [qE hφ m hAm,integral_finsetSum_measure]
  · rw [oV hφ hm hA n]
    apply Qbt rfl
    intro i _
    rw [sU hφ (hAm i) (hA i),iO (hA i) hφ]
  · intro i _
    let:=nR (φ:=φ) (m i) (hA i)
    exact (Qaj n).continuous.integrable_of_hasCompactSupport (Qao _)
lemma pV {φ: Qaa→ Qaa} (hφ: Qai φ)
    {m: ι→ ℤ} (hm: Injective m) {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 nA)
    (hflat: eC φ m A= xA) (n: ℤ) :
    (∫ x,conj (gA m A x)*gA m A (iC φ n x)
      ∂bA) = if n= 0 then 1 else 0:=by
  rw [oR hφ hm hAm hA,hflat]
  exact jO n
end FinitePacket
end PkT
end
end
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace PkT
variable {Ω: Type*} [Qas Ω] {μ: Measure Ω}
lemma nZ (f: Lp ℂ 2 μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2:=by
  have h:=congrArg (RCLike.re (K:= ℂ)) (L2.inner_def (𝕜:= ℂ) f f)
  rw [← integral_re (L2.integrable_inner (𝕜:= ℂ) f f)] at h
  simpa only [inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] using h.symm
lemma vL (f g: Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ :=by
  have h:=integral_mul_norm_le_Lp_mul_Lq (μ:=μ) (show (2: ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num))
    (f:=(f: Ω→ ℂ)) (g:=(g: Ω→ ℂ)) (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  simp_rw [← Real.sqrt_eq_rpow,Real.rpow_two] at h
  simpa only [nZ,Real.sqrt_sq (QaM _)] using h
lemma xX (f g: Lp ℂ 2 μ) :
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
        rw [sq_sub_sq,QaS,QaA (by positivity: 0≤ ‖f x‖ + ‖g x‖)]
        ring
      _≤ ‖f x-g x‖ * (‖f x‖ + ‖g x‖) :=QbY (abs_norm_sub_norm_le _ _) (by positivity)
      _= _:=by ring
  calc
    _≤ ∫ x, ‖f x‖ * ‖(f-g) x‖ + ‖g x‖ * ‖(f-g) x‖ ∂μ:=
      integral_mono_ae ((hiF.sub hiG).abs) ((hid f).add (hid g)) he
    _= (∫ x, ‖f x‖ * ‖(f-g) x‖ ∂μ) + (∫ x, ‖g x‖ * ‖(f-g) x‖ ∂μ) :=integral_add (hid f) (hid g)
    _≤ ‖f‖ * ‖f-g‖ + ‖g‖ * ‖f-g‖ :=Qbr (vL f (f-g)) (vL g (f-g))
    _= _:=by ring
end PkT
end
end
section
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal Topology BigOperators
namespace PkT
lemma wP {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {ζ: X→ Y} {F: X→ ℂ} {p r: Y→ ℝ}
    (hζ: Qai ζ) (hF: Qai F) (hp: Qai p) (hpn: ∀ y,0≤ p y)
    (hpush: (μ.withDensity (vE F)).map ζ=
      ν.withDensity (fun y=>Qap (p y))) (hr: Qai r) :
    (∫ y,p y*r y ∂ν) = ∫ x, ‖F x‖^2*r (ζ x) ∂μ:=by
  have hleft: (∫ y,r y ∂ν.withDensity (fun y=>Qap (p y))) =
      ∫ y,p y*r y ∂ν:=by
    rw [Qds hp.ennreal_ofReal
      (ae_of_all _ (fun _=>Qek))]
    simp only [Qbj (hpn _),QaC]
  rw [← hleft,← hpush,integral_map hζ.aemeasurable hr.aestronglyMeasurable,
    Qds (sM hF)
      (ae_of_all _ (fun _=>Qek))]
  simp only [vE,Qbj (Qaq _),QaC]
lemma rE {X: Type*} [Qas X] {μ: Measure X}
    {f g: X→ ℝ} (hf: Integrable f μ) (hg: Qai g) (hb: ∀ x, |g x| ≤ 1) :
    Integrable (fun x=>f x*g x) μ:=by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact .of_forall fun x=>by
    change ‖f x*g x‖ ≤ ‖f x‖
    rw [Qay,Qar (g x)]
    exact mul_le_of_le_one_right (QaM _) (hb x)
lemma pR {X Y: Type*} [Qas X] [Qas Y]
    {μ: Measure X} {ν: Measure Y} {ζ: X→ Y} {F G: X→ ℂ} {p q: Y→ ℝ}
    (hζ: Qai ζ) (hF: Qai F) (hG: Qai G)
    (hFl: MemLp F 2 μ) (hGl: MemLp G 2 μ)
    (hp: Qai p) (hq: Qai q) (hpi: Integrable p ν) (hqi: Integrable q ν)
    (hpn: ∀ y,0≤ p y) (hqn: ∀ y,0≤ q y)
    (hFp: (μ.withDensity (vE F)).map ζ=
      ν.withDensity (fun y=>Qap (p y)))
    (hGq: (μ.withDensity (vE G)).map ζ=
      ν.withDensity (fun y=>Qap (q y))) :
    (∫ y, |p y-q y| ∂ν) ≤ ∫ x, |‖F x‖^2-‖G x‖^2| ∂μ:=by
  let r: Y→ ℝ:=fun y=>if p y < q y then -1 else 1
  have hr: Qai r:=measurable_const.ite (measurableSet_lt hp hq) Qeb
  have hb (y) : |r y| ≤ 1:=by dsimp only [r]; split_ifs <;> norm_num
  have he (y) : |p y-q y| = p y*r y-q y*r y:=by
    dsimp only [r]
    split_ifs with h
    · rw [abs_of_neg (sub_neg.mpr h)]; ring
    · rw [QaA (sub_nonneg.mpr (Qdm h))]; ring
  have hFi: Integrable (fun x=> ‖F x‖^2) μ:=hFl.integrable_norm_pow (by norm_num)
  have hGi: Integrable (fun x=> ‖G x‖^2) μ:=hGl.integrable_norm_pow (by norm_num)
  have hfr:=rE hFi (hr.comp hζ) (fun x=>hb (ζ x))
  have hgr:=rE hGi (hr.comp hζ) (fun x=>hb (ζ x))
  calc
    _= (∫ y,p y*r y ∂ν)-(∫ y,q y*r y ∂ν) :=by
      simp_rw [he]
      exact integral_sub (rE hpi hr hb)
        (rE hqi hr hb)
    _= ∫ x, ‖F x‖^2*r (ζ x)-‖G x‖^2*r (ζ x) ∂μ:=by
      rw [wP hζ hF hp hpn hFp hr,
        wP hζ hG hq hqn hGq hr]
      exact (integral_sub hfr hgr).symm
    _≤ _:=by
      apply integral_mono (hfr.sub hgr) (hFi.sub hGi).abs
      intro x
      change ‖F x‖^2*r (ζ x)-‖G x‖^2*r (ζ x) ≤ |‖F x‖^2-‖G x‖^2|
      calc
        _= (‖F x‖^2-‖G x‖^2)*r (ζ x) :=by ring
        _≤ |(‖F x‖^2-‖G x‖^2)*r (ζ x)| :=Qbx _
        _≤ _:=by rw [QaS]; exact mul_le_of_le_one_right (QaF _) (hb _)
lemma qV {X: Type*} [Qas X] {μ: Measure X}
    {F G: X→ ℂ} (hf: MemLp F 2 μ) (hg: MemLp G 2 μ) :
    (∫ x, |‖F x‖^2-‖G x‖^2| ∂μ) ≤
      (‖hf.toLp F‖+‖hg.toLp G‖)*‖hf.toLp F-hg.toLp G‖ :=by
  have he: (∫ x, |‖F x‖^2-‖G x‖^2| ∂μ) =
      ∫ x, |‖hf.toLp F x‖^2-‖hg.toLp G x‖^2| ∂μ:=by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
  rw [he]
  exact xX _ _
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal
namespace PkT
section
variable {ι: Type*} [QaG ι] [Qas ι] [QcX ι]
lemma eG {m: ι→ ℤ} (hm: Injective m)
    {A: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hA: ∀ i,MemLp (A i) 2 nA) :
    ‖(pE hAm hA).toLp (fun p: ι × (Qaa × Qaa) =>A p.1 p.2)‖ =
      ‖(gC hA).toLp (gA m A)‖ :=by
  have hh:=vP hm hAm hA
  rw [← nV (pE hAm hA),← nV (gC hA)] at hh
  nlinarith [QaM ((pE hAm hA).toLp (fun p: ι × (Qaa × Qaa) =>A p.1 p.2)),
    QaM ((gC hA).toLp (gA m A))]
lemma rS {m: ι→ ℤ} (hm: Injective m)
    {A B: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hBm: ∀ i,Qai (B i))
    (hAl: ∀ i,MemLp (A i) 2 nA) (hBl: ∀ i,MemLp (B i) 2 nA) :
    ‖(pE hAm hAl).toLp (fun p: ι × (Qaa × Qaa) =>A p.1 p.2)-
      (pE hBm hBl).toLp (fun p: ι × (Qaa × Qaa) =>B p.1 p.2)‖ =
      jA (gA m A) (gA m B) :=by
  have hh:=eG hm (fun i=>(hAm i).sub (hBm i))
    (fun i=>(hAl i).sub (hBl i))
  rw [Lp.norm_toLp,Lp.norm_toLp] at hh
  change (eLpNorm (fun p: ι × (Qaa × Qaa) =>A p.1 p.2-B p.1 p.2) 2 oE).toReal=
    (eLpNorm (gA m (fun i p=>A i p-B i p)) 2 bA).toReal at hh
  rw [eX] at hh
  rw [← MemLp.toLp_sub,Lp.norm_toLp,
    uP (gC hAl) (gC hBl)]
  exact hh
theorem qQ {φ: Qaa→ Qaa}
    (hφ: Qai φ) {m: ι→ ℤ} (hm: Injective m)
    {A B: ι→ Qaa × Qaa→ ℂ}
    (hAm: ∀ i,Qai (A i)) (hBm: ∀ i,Qai (B i))
    (hAl: ∀ i,MemLp (A i) 2 nA) (hBl: ∀ i,MemLp (B i) 2 nA)
    {p q: Qaa→ ℝ} (hpm: Qai p) (hqm: Qai q)
    (hpi: Integrable p xA) (hqi: Integrable q xA)
    (hpn: ∀ z,0≤ p z) (hqn: ∀ z,0≤ q z)
    (hAp: eC φ m A= xA.withDensity (fun z=>Qap (p z)))
    (hBq: eC φ m B= xA.withDensity (fun z=>Qap (q z))) :
    (∫ z, |p z-q z| ∂xA) ≤
      (‖(gC hAl).toLp (gA m A)‖+
       ‖(gC hBl).toLp (gA m B)‖)*
        jA (gA m A) (gA m B) :=by
  have ha:=pE hAm hAl
  have hb:=pE hBm hBl
  have he:=rS hm hAm hBm hAl hBl
  calc
    _≤ ∫ x, |‖A x.1 x.2‖^2-‖B x.1 x.2‖^2| ∂oE:=
      pR (dI hφ m)
        (Qdq hAm) (Qdq hBm)
        ha hb hpm hqm hpi hqi hpn hqn hAp hBq
    _≤ _:=by
      have hh:=qV ha hb
      rw [eG hm hAm hAl,eG hm hBm hBl,he] at hh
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
namespace eA
variable {ι κ: Type*} [QaG ι] [QaG κ]
lemma jJ (F: eA ι) :
    (∑ i,zA (fun u=>(F.periodic.lift u:Qaa)) (F.m i) (F.A i)) =
      xA.withDensity (fun z=>Qap (∑ i,F.tA i z)) :=by
  simp_rw [F.gE]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>F.oD i _)]
  ext s hs
  rw [Measure.finsetSum_apply,withDensity_apply _ hs]
  simp_rw [withDensity_apply _ hs]
  rw [lintegral_finsetSum]
  intro i _
  exact (F.lD i).ennreal_ofReal
end eA
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace PkT
local instance: MeasureSpace Qaa:= ⟨Qaf⟩
local instance: IsProbabilityMeasure (volume: Measure Qaa) :=
  inferInstanceAs (IsProbabilityMeasure Qaf)
variable {d: Type*} [QaG d]
def fA (c: (d→ ℤ) →₀ ℂ) : C(QaV d,ℂ) :=
  c.sum (fun k a=>a • QaR k)
lemma jH (c: (d→ ℤ) →₀ ℂ) (x: QaV d) :
    fA c x= ∑ k ∈ c.support,c k * QaR k x:=by
  simp [fA,Qdr]
lemma uY (k: d→ ℤ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: d→ ℝ=>QaR k (fun i=>(x i: Qaa))) :=by
  change Qab ℝ _ (fun x: d→ ℝ=> ∏ i,Qaj (k i) (x i: Qaa))
  apply contDiff_prod
  intro i _
  simp only [QdT,QcG,div_one]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Qbe ℝ ℝ i))).cexp
lemma vO (c: (d→ ℤ) →₀ ℂ) :
    Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
      (fun x: d→ ℝ=>fA c (fun i=>(x i: Qaa))) :=by
  simp_rw [jH]
  exact Qdz (fun k _=>contDiff_const.mul (uY k))
theorem oZ {f: QaV d→ ℂ} (hf: MemLp f 2 volume)
    {ε: ℝ} (hε: 0 < ε) :
    ∃ c: (d→ ℤ) →₀ ℂ,
      eLpNorm (fun x=>f x-fA c x) 2 volume < Qap ε:=by
  classical
  have hd: hf.toLp f ∈ ((Qeg ℂ (range (UnitAddTorus.mFourierLp (d:=d) 2))).topologicalClosure: Set (Lp ℂ 2 (volume: Measure (QaV d)))) :=by
    rw [UnitAddTorus.span_mFourierLp_closure_eq_top (by norm_num: (2:ℝ≥0∞) ≠ ∞)]
    trivial
  change hf.toLp f ∈ closure (Qeg ℂ (range (UnitAddTorus.mFourierLp (d:=d) 2)) : Set (Lp ℂ 2 (volume: Measure (QaV d)))) at hd
  obtain ⟨g,hg,hfg⟩ :=Metric.mem_closure_iff.1 hd ε hε
  obtain ⟨c,hc⟩ :=Finsupp.mem_span_range_iff_exists_finsupp.1 hg
  have he: ContinuousMap.toLp (E:= ℂ) 2 volume ℂ (fA c) = g:=by
    rw [← hc,fA]
    simp [Qdr]
  have hae: (fun x=>f x-fA c x) =ᵐ[volume] (fun x=>(hf.toLp f-g) x) :=by
    filter_upwards [hf.coeFn_toLp,ContinuousMap.coeFn_toLp (p:=2) (𝕜:= ℂ) volume (fA c),
      Lp.coeFn_sub (hf.toLp f) g] with x hx hy hz
    rw [he] at hy
    simp only [hz,Pi.sub_apply,hx,hy]
  refine ⟨c,?_⟩
  rw [eLpNorm_congr_ae hae,← Lp.enorm_def,← ofReal_norm]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  simpa only [Qcb] using hfg
lemma rV {f: QaV d→ ℂ} (hf: Qac f)
    {ε: ℝ} (hε: 0 < ε) :
    ∃ c: (d→ ℤ) →₀ ℂ, ∀ x, ‖f x-fA c x‖ < ε:=by
  let F: C(QaV d,ℂ) := ⟨f,hf⟩
  have hd: F ∈ (Qeg ℂ (range (QaR (d:=d)))).topologicalClosure:=by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  change F ∈ closure (Qeg ℂ (range (QaR (d:=d))) : Set C(QaV d,ℂ)) at hd
  obtain ⟨g,hg,hfg⟩ :=Metric.mem_closure_iff.1 hd ε hε
  obtain ⟨c,hc⟩ :=Finsupp.mem_span_range_iff_exists_finsupp.1 hg
  refine ⟨c,?_⟩
  intro x
  have he: fA c= g:=hc
  rw [he]
  exact (ContinuousMap.norm_coe_le_norm (F-g) x).trans_lt (by simpa only [Qcb] using hfg)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace PkT
local instance: MeasureSpace Qaa:= ⟨Qaf⟩
def qR: QaV (Fin 2) ≃ᵐ (Qaa × Qaa) :=
  Qel (fun _: Fin 2=>Qaa)
lemma sV: Qac qR.symm:=by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Qaz
  · exact QaU
lemma dK: MeasurePreserving qR volume nA:=
  measurePreserving_piFinTwo (fun _: Fin 2=>xA)
lemma uU {f: Qaa × Qaa→ ℂ}
    (hf: MemLp f 2 nA) {ε: ℝ} (hε: 0 < ε) :
    ∃ g: Qaa × Qaa→ ℂ,Qac g∧
      Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>g (p.1,p.2)) ∧
      eLpNorm (fun p=>f p-g p) 2 nA < Qap ε:=by
  obtain ⟨c,hc⟩ :=oZ (hf.comp_measurePreserving dK) hε
  let g: Qaa × Qaa→ ℂ:=fA c ∘ qR.symm
  have hgc: Qac g:=(fA c).continuous.comp sV
  refine ⟨g,hgc,?_,?_⟩
  · have hd: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=> ![p.1,p.2]) :=by
      apply contDiff_pi.mpr
      intro i
      fin_cases i
      · exact Qbh
      · exact Qcj
    have he: (fun p: ℝ × ℝ=>g (p.1,p.2)) =
        (fun x: Fin 2→ ℝ=>fA c (fun i=>(x i: Qaa))) ∘
          (fun p: ℝ × ℝ=> ![p.1,p.2]) :=by
      funext p
      change fA c (qR.symm ((p.1:Qaa),(p.2:Qaa))) = _
      apply congrArg (fA c)
      ext i
      fin_cases i <;> rfl
    rw [he]
    exact (vO c).comp hd
  · have he: (fun p=>f p-g p) ∘ qR=
        fun x=>(f ∘ qR) x-fA c x:=by
      funext x
      simp [g,QbI]
    have heq:=eLpNorm_comp_measurePreserving
      (g:=fun p=>f p-g p) (p:=2)
      (hf.aestronglyMeasurable.sub hgc.aestronglyMeasurable) dK
    rw [he] at heq
    exact heq ▸ hc
lemma nb (o: ℝ) (u: Qaa) : uF o u ∈ Ioc o (o+1) :=
  ((QdY 1 o) u).property
lemma gW {χ: ℝ × Qaa→ ℝ} {o: ℝ}
    (hs: support χ ⊆ Ioo o (o+1) ×ˢ univ) (p: Qaa × Qaa) :
    tC χ p= χ (uF o p.1,p.2) :=by
  have hh:=jG hs (nb o p.1) p.2
  simpa only [yY] using hh
lemma oT {χ: ℝ × Qaa→ ℝ} {o: ℝ}
    (hs: support χ ⊆ Ioo o (o+1) ×ˢ univ) (hb: ∀ p,0≤ χ p∧ χ p≤ 1)
    (p: Qaa × Qaa) :
    0≤ tC χ p∧ tC χ p≤ 1:=by
  rw [gW hs p]
  exact hb _
lemma vU {χ: ℝ × Qaa→ ℝ} {o l u: ℝ}
    (hs: support χ ⊆ Ioo o (o+1) ×ˢ univ) (hol: o < l) (huo: u < o+1)
    (hχ: ∀ p ∈ Icc l u ×ˢ univ,χ p= 1)
    {f: Qaa × Qaa→ ℂ}
    (hf: support f ⊆ ((fun x: ℝ=>(x:Qaa)) '' Icc l u) ×ˢ univ) (p) :
    (tC χ p:ℂ)*f p= f p:=by
  by_cases hz: f p= 0
  · simp [hz]
  obtain ⟨x,hx,hxp⟩ :=(hf hz).1
  have hxI: x ∈ Ioc o (o+1) := ⟨hol.trans_le hx.1,hx.2.trans huo.le⟩
  have he: p= ((x:Qaa),p.2) :=Prod.ext hxp.symm rfl
  rw [he,jG hs hxI p.2,hχ _ ⟨hx,mem_univ _⟩]
  simp
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace PkT
structure lB where
  Index: Type
  finite: QaG Index
  data: eA Index
  neg: Index→ Index
  vY: Involutive neg
  qH: data.Reflection neg
instance  (x: lB) : QaG x.Index:=x.finite
namespace lB
variable (F: lB)
def vector: aA→ ℂ:=gA F.data.m F.data.A
def density: Qaa→ ℝ:=fun z=> ∑ i,F.data.tA i z
lemma qC: Qac F.vector:=
  Qbw _ (fun i _=>qD (F.data.aB i))
lemma kJ: MemLp F.vector 2 bA:=
  F.qC.memLp_of_hasCompactSupport (Qao _)
lemma density_nonneg (z: Qaa) : 0≤ F.density z:=
  Qed (fun i _=>F.data.oD i z)
lemma iF: Integrable F.density xA:=
  integrable_finsetSum _ (fun i _=>F.data.bH i)
def append (G: lB) {δ: ℝ} (hδ: 0≤ δ)
    (hF: F.data.kC δ) (hG: G.data.kC δ) (hV: G.data.V=F.data.V) : lB where
  Index:=F.Index ⊕ G.Index
  finite:=inferInstance
  data:=F.data.append G.data hδ hF hG hV
  neg:=Sum.map F.neg G.neg
  vY:=by intro i; cases i with
    | inl i=>exact congrArg QaP (F.vY i)
    | inr i=>exact congrArg QbH (G.vY i)
  qH:=F.data.aU G.data hδ hF hG hV F.qH G.qH
lemma ob (G: lB) {δ: ℝ} (hδ: 0≤ δ)
    (hF: F.data.kC δ) (hG: G.data.kC δ) (hV: G.data.V=F.data.V) :
    (F.append G hδ hF hG hV).vector= fun x=>F.vector x+G.vector x:=by
  funext x
  change (∑ i: F.Index ⊕ G.Index,oA (Sum.elim F.data.m G.data.m i) (Sum.elim F.data.A G.data.A i) x) = _
  rw [Fintype.sum_sum_type]
  rfl
end lB
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma fG (α: QcH aA) (hc: Qac α)
    (hm: MeasurePreserving α bA bA) (f g: aA→ ℂ) :
    jA (f ∘ α) (g ∘ α)=jA f g:=by
  unfold jA sC
  exact congrArg Qan (hm.integral_comp (hc.measurableEmbedding α.injective) (fun x=> ‖f x-g x‖^2))
lemma qI (f g h: aA→ ℂ) :
    jA (fun x=>f x+h x) (fun x=>g x+h x)=jA f g:=by
  unfold jA sC
  simp only [add_sub_add_right_eq_sub]
lemma xP {p q r: Qaa→ ℝ}
    (hp: Integrable p xA) (hq: Integrable q xA) (hr: Integrable r xA) :
    (∫ z, |p z-r z| ∂xA) ≤ (∫ z, |p z-q z| ∂xA)+(∫ z, |q z-r z| ∂xA) :=by
  calc
    _≤ ∫ z, |p z-q z|+|q z-r z| ∂xA:=
      integral_mono (hp.sub hr).abs (((hp.sub hq).abs).add ((hq.sub hr).abs))
        (fun z=>abs_sub_le (p z) (q z) (r z))
    _= _:=integral_add (hp.sub hq).abs (hq.sub hr).abs
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
local instance: MeasureSpace Qaa:= ⟨Qaf⟩
local instance: IsProbabilityMeasure (volume: Measure Qaa) :=
  inferInstanceAs (IsProbabilityMeasure Qaf)
variable {d: Type*} [QaG d]
lemma uM (c b: (d→ ℤ) →₀ ℂ) :
    fA (c+b) = fA c+fA b:=by
  unfold fA
  exact QeG (by intro k; exact zero_smul ℂ (QaR k)) (fun k a b=>add_smul a b (QaR k))
lemma wL (a: ℂ) (c: (d→ ℤ) →₀ ℂ) :
    fA (a • c) = a • fA c:=by
  unfold fA
  rw [Finsupp.sum_smul_index (h:=fun k (a: ℂ) =>a • QaR k) (fun k=>zero_smul ℂ (QaR k))]
  simp only [smul_smul,Qdr,Finset.smul_sum]
lemma pT (k: d→ ℤ) (a: ℂ) :
    fA (Qeh k a) = a • QaR k:=by
  unfold fA
  exact Finsupp.sum_single_index (h:=fun k (a: ℂ) =>a • QaR k) (zero_smul ℂ (QaR k))
def jF (c: (d→ ℤ) →₀ ℂ) : (d→ ℤ) →₀ ℂ:=
  Finsupp.mapDomain (fun k=> -k) (Finsupp.mapRange conj (map_zero _) c)
omit [Fintype d] in
lemma sS (c: (d→ ℤ) →₀ ℂ) (k: d→ ℤ) :
    jF c k= conj (c (-k)) :=by
  have h:=Finsupp.mapDomain_apply (neg_injective: Injective (fun k: d→ ℤ=> -k))
    (Finsupp.mapRange conj (map_zero _) c) (-k)
  simpa only [jF,Qbs,Finsupp.mapRange_apply] using h
lemma rQ (c: (d→ ℤ) →₀ ℂ) (x: QaV d) :
    fA (jF c) x= conj (fA c x) :=by
  simp only [fA,jF]
  rw [Finsupp.sum_mapDomain_index (h:=fun k (a: ℂ) =>a • QaR k) (fun k=>zero_smul ℂ (QaR k)) (fun k a b=>add_smul a b (QaR k))]
  rw [Finsupp.sum_mapRange_index (h:=fun k (a: ℂ) =>a • QaR (-k)) (fun k=>zero_smul ℂ (QaR (-k)))]
  simp only [Qdr,ContinuousMap.sum_apply,QeH,QaC,
    UnitAddTorus.mFourier_neg,map_sum,QbS]
lemma ia (k: d→ ℤ) :
    (∫ x: QaV d,QaR k x) = if k=0 then 1 else 0:=by
  have h:=orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d:=d)) (0:d→ ℤ) k
  simpa only [ContinuousMap.inner_toLp,UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,
    map_one,QaX,QaE,eq_comm] using h
lemma rR (c: (d→ ℤ) →₀ ℂ) :
    (∫ x: QaV d,fA c x) = c 0:=by
  classical
  simp only [jH]
  rw [integral_finsetSum _ (fun k _=>
    ((QaR k).continuous.integrable_of_hasCompactSupport (Qao _)).const_mul (c k))]
  simp only [integral_const_mul,ia,mul_ite,QaE,mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm
theorem qK {h: QaV d→ ℂ}
    (hh: Qac h) (hr: ∀ x,conj (h x) = h x)
    (hc: ∫ x,h x= 0) {ε: ℝ} (hε: 0 < ε) :
    ∃ c: (d→ ℤ) →₀ ℂ,c 0= 0∧ (∀ k,c (-k)=conj (c k)) ∧
      ∀ x, ‖h x-fA c x‖ < ε:=by
  classical
  obtain ⟨b,hb⟩ :=rV hh (show 0 < ε/4 by positivity)
  let r: (d→ ℤ) →₀ ℂ:=(1/2:ℂ) • (b+jF b)
  have hrk (k: d→ ℤ) : r (-k) = conj (r k) :=by
    simp only [r,Finsupp.smul_apply,Finsupp.add_apply,sS,
      Qbs,QaC,QbS,map_div₀,map_one,map_ofNat,map_add,Qey]
    congr 1
    exact QbU _ _
  have hrp (x: QaV d) : fA r x=
      (fA b x+conj (fA b x))/2:=by
    simp only [r,wL,uM,QeH,
      ContinuousMap.add_apply,QaC,rQ]
    ring
  have hdist (x: QaV d) : ‖h x-fA r x‖ < ε/4:=by
    rw [hrp]
    have he: h x-(fA b x+conj (fA b x))/2=
        ((h x-fA b x)+conj (h x-fA b x))/2:=by
      rw [map_sub,hr x]; ring
    rw [he,norm_div]
    have hn:=Qcy (h x-fA b x) (conj (h x-fA b x))
    simp only [Complex.norm_conj] at hn
    rw [Complex.norm_ofNat]
    linarith [hb x]
  have hint: Integrable h volume:=hh.integrable_of_hasCompactSupport (Qao _)
  have hrint: Integrable (fA r) volume:=
    (fA r).continuous.integrable_of_hasCompactSupport (Qao _)
  have hr0: ‖r 0‖ ≤ ε/4:=by
    have he: (∫ x,h x-fA r x) = -r 0:=by
      rw [integral_sub hint hrint,hc,rR,Qcz]
    have hbnd:=norm_integral_le_of_norm_le (μ:=(volume: Measure (QaV d))) (integrable_const (ε/4)) (.of_forall fun x=>(hdist x).le)
    simpa only [he,norm_neg,integral_const,probReal_univ,Qbp] using hbnd
  let c: (d→ ℤ) →₀ ℂ:=r-Qeh 0 (r 0)
  have hcapply (k: d→ ℤ) : c k= r k - if k=0 then r 0 else 0:=by
    simp only [c,Finsupp.sub_apply,Finsupp.single_apply,eq_comm]
  refine ⟨c,by simp [hcapply],?_,?_⟩
  · intro k
    by_cases hk: k=0
    · simp [hcapply,hk]
    · simp [hcapply,hk,hrk]
  · intro x
    have hep: fA c x= fA r x-r 0:=by
      have hec: c= r+(-1:ℂ) • Qeh 0 (r 0) :=by
        simp only [c,neg_one_smul,QbM]
      rw [hec,uM,wL (-1) (Qeh 0 (r 0)),pT]
      simp only [ContinuousMap.add_apply,QeH,QaC,
        UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,QaE,neg_one_mul,QbM]
    rw [hep,sub_sub_eq_add_sub]
    have he: h x+r 0-fA r x= (h x-fA r x)+r 0:=by ring
    rw [he]
    exact (Qcy _ _).trans_lt (by linarith [hdist x])
end PkT
end
end
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace PkT
def cF: aM ≃ᵐ aA:=
  (MeasurableEquiv.piFinSuccAbove (fun _: Fin 3=>Qaa) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Qaa)
      (Qel (fun _: Fin 2=>Qaa)))
lemma eb (x: aM) : cF x= (x 0,x 1,x 2) :=rfl
lemma yQ (x: aA) : cF.symm x= ![x.1,x.2.1,x.2.2] :=by
  apply cF.injective
  simp only [MeasurableEquiv.apply_symm_apply,eb,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl
lemma qT: MeasurePreserving cF μ bA:=by
  exact ((MeasurePreserving.id Qaf).prod
    (measurePreserving_piFinTwo (fun _: Fin 2=>Qaf))).comp
      (measurePreserving_piFinSuccAbove (fun _: Fin 3=>Qaf) 0)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace ENNReal
namespace PkT
lemma wY {X: Type*} [Qas X] {μ: Measure X}
    [IsProbabilityMeasure μ] {f: X→ ℂ} (hf: MemLp f 2 μ) :
    (∫ x, ‖f x-∫ y,f y ∂μ‖^2 ∂μ) =
      (∫ x, ‖f x‖^2 ∂μ)-‖∫ y,f y ∂μ‖^2:=by
  have hi:=hf.integrable (by norm_num: (1:ℝ≥0∞) ≤ 2)
  have hinner: (∫ x,inner ℝ (f x) (∫ y,f y ∂μ) ∂μ) = ‖∫ y,f y ∂μ‖^2:=by
    calc
      _= ∫ x,inner ℝ (∫ y,f y ∂μ) (f x) ∂μ:=integral_congr_ae
        (.of_forall fun x=>real_inner_comm _ _)
      _= inner ℝ (∫ y,f y ∂μ) (∫ y,f y ∂μ) :=integral_inner hi _
      _= _:=QeF _
  simp_rw [norm_sub_sq_real]
  have hn: Integrable (fun x=> ‖f x‖^2) μ:=hf.integrable_norm_pow (by norm_num)
  have hh: Integrable (fun x=>2*inner ℝ (f x) (∫ y,f y ∂μ)) μ:=
    (hi.inner_const (𝕜:= ℝ) (∫ y,f y ∂μ)).const_mul 2
  have ha:=integral_add (hn.sub hh) (integrable_const (μ:=μ) (‖∫ y,f y ∂μ‖^2))
  dsimp only [Pi.sub_apply] at ha
  rw [ha,integral_sub hn hh,integral_const,probReal_univ,Qbp,integral_const_mul,hinner]
  ring
lemma iW {X: Type*} [Qas X] {μ: Measure X}
    [IsProbabilityMeasure μ] {f: X→ ℂ} (hf: MemLp f 2 μ) :
    (∫ x, ‖f x-∫ y,f y ∂μ‖^2 ∂μ) ≤ ∫ x, ‖f x‖^2 ∂μ:=by
  rw [wY hf]
  exact sub_le_self _ (Qaq _)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace PkT
local instance: MeasureSpace Qaa:= ⟨Qaf⟩
abbrev bB:=Fin 3→ ℤ
def iD (k: bB) (x: aA) : ℂ:=
  Qaj (k 0) x.1 * Qaj (k 1) x.2.1 * Qaj (k 2) x.2.2
lemma ka (k: bB) (x: aA) :
    QaR k (cF.symm x) = iD k x:=by
  change (∏ i,Qaj (k i) (cF.symm x i)) = _
  simp only [Fin.prod_univ_three,yQ,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,iD]
  rfl
def lA (c: bB →₀ ℂ) (x: aA) : ℂ:=
  c.sum (fun k a=>a*iD k x)
lemma zQ (c: bB →₀ ℂ) : lA c= fA c ∘ cF.symm:=by
  funext x
  simp only [lA,jH,QbT,Qdr,ka]
lemma pZ: Qac cF:=by
  change Qac (fun x: aM=>(x 0,x 1,x 2))
  fun_prop
lemma tV: Qac cF.symm:=by
  simp only [show (cF.symm: aA→ aM) = fun x=> ![x.1,x.2.1,x.2.2] from funext yQ]
  exact continuous_pi (fun i=>by fin_cases i <;> fun_prop)
lemma rT (k: bB) : Qac (iD k) :=by
  unfold iD
  fun_prop
lemma mB (c: bB →₀ ℂ) : Qac (lA c) :=by
  rw [zQ]
  exact (fA c).continuous.comp tV
lemma tS {h: aA→ ℂ} (hh: Qac h)
    (hr: ∀ x,conj (h x) = h x) (hc: ∫ x,h x ∂bA= 0)
    {ε: ℝ} (hε: 0 < ε) :
    ∃ c: bB →₀ ℂ,c 0=0∧ (∀ k,c (-k)=conj (c k)) ∧
      ∀ x, ‖h x-lA c x‖ < ε:=by
  have hm: (volume: Measure (QaV (Fin 3))) = μ:=rfl
  have hcen: ∫ x: QaV (Fin 3),h (cF x) = 0:=by
    rw [hm,qT.integral_comp cF.measurableEmbedding,hc]
  obtain ⟨c,hc0,hcr,hcε⟩ :=qK
    (hh.comp pZ) (fun x=>hr (cF x)) hcen hε
  refine ⟨c,hc0,hcr,fun x=> ?_⟩
  simpa only [zQ,comp_apply,cF.apply_symm_apply] using hcε (cF.symm x)
def lC (c: bB →₀ ℂ) : bB →₀ ℂ:=
  c.filter (fun k=>k 0 ≠ 0)
def xC (c: bB →₀ ℂ) : bB →₀ ℂ:=
  c.filter (fun k=>k 0= 0∧ k 1 ≠ 0)
def zC (c: bB →₀ ℂ) : bB →₀ ℂ:=
  c.filter (fun k=>k 0= 0∧ k 1= 0)
lemma wb (c: bB →₀ ℂ) :
    lC c + xC c + zC c= c:=by
  classical
  ext k
  simp only [lC,xC,zC,Finsupp.add_apply,QeI]
  by_cases h0: k 0=0 <;> by_cases h1: k 1=0 <;> simp [h0,h1]
lemma aa {c: bB →₀ ℂ} (hc: c 0=0) {k: bB}
    (hk: k ∈ (zC c).support) : k 2 ≠ 0:=by
  classical
  have hh:=Finsupp.mem_support_iff.1 hk
  simp only [zC,QeI] at hh
  split_ifs at hh with h
  · intro hk2
    have he: k=0:=by ext i; fin_cases i <;> simp [h.1,h.2,hk2]
    exact hh (by simpa [he] using hc)
  · exact False.elim (hh rfl)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
def pb {ι: Type*} (m: ι→ ℤ) (hm: ∀ i,m i ≠ 0)
    (C: ι→ Qaa × Qaa→ ℂ)
    (hCc: ∀ i,Qac (C i))
    (hCs: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>C i (p.1,p.2)))
    (χ: ι→ ℝ × Qaa→ ℝ) (hχs: ∀ i,rB (χ i))
    (hχc: ∀ i,Qak (χ i))
    (o l u R: ℝ) (hχo: ∀ i,support (χ i) ⊆ Ioo o (o+1) ×ˢ univ)
    (hχI: ∀ i,support (χ i) ⊆ Ioc l u ×ˢ univ)
    (hlo: o≤ l) (huo: u≤ o+1) (hlu: l≤ u) (hR: 0 < R)
    (V: ℝ→ ℝ) (hVp: Periodic V 1)
    (hVs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVd: ∀ x ∈ Icc (l-2*R) (u+2*R),0 < Qad V x) : eA ι where
  m:=m
  nonzero:=hm
  A:=fun i p=>(tC (χ i) p:ℂ)*C i p
  A₀:=fun i a x=>(χ i (x,a):ℂ)*C i ((x:Qaa),a)
  o:=o
  l:=l
  u:=u
  R:=R
  lo:=hlo
  uo:=huo
  lu:=hlu
  oK:=hR
  tD:=fun i a x hx=>by rw [jG (hχo i) hx]
  two:=by
    intro i a
    have hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
        ((fun p: ℝ × Qaa=>(χ i p:ℂ)*C i (p.1,p.2)) ∘ rC) :=
      (Complex.ofRealCLM.contDiff.comp (hχs i)).mul (hCs i)
    exact ((nE hs).1 a).of_le (WithTop.coe_le_coe.mpr (Qbv: (2:ℕ∞) ≤ ⊤))
  continuous_lift:=by
    intro i
    exact ((Complex.continuous_ofReal.comp (hχs i).continuous).mul
      ((hCc i).comp (QuotientAddGroup.continuous_mk.prodMap QaI))).comp Qcm
  continuous_deriv:=by
    intro i
    have hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞)
        ((fun p: ℝ × Qaa=>(χ i p:ℂ)*C i (p.1,p.2)) ∘ rC) :=
      (Complex.ofRealCLM.contDiff.comp (hχs i)).mul (hCs i)
    exact (nE hs).2.2.comp Qcm
  iE:=fun i=>(Complex.ofRealCLM.contDiff.comp (hχs i)).mul (hCs i)
  fC:=by
    intro i a x hx
    exact (hχI i (show χ i (x,a) ≠ 0 from fun hz=>hx (by simp [hz]))).1
  aB:=fun i=>(Complex.continuous_ofReal.comp
    (kI (hχs i) (hχc i))).mul (hCc i)
  pC:=fun i=>(Complex.ofRealCLM.contDiff.comp
    (aK (hχs i) (hχc i))).mul (hCs i)
  V:=V
  periodic:=hVp
  pB:=hVs
  uC:=hVd
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
lemma jW {f: ℝ→ ℝ} (hf: Qak f) :
    Qak (fun p: ℝ × Qaa=>f p.1) :=by
  apply (hf.prod QbP).of_isClosed_subset (Qcc _)
  apply Qcp _ (hf.isClosed.prod isClosed_univ)
  intro p hp
  exact ⟨Qau f hp,mem_univ _⟩
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace PkT
lemma rJ {δ t: ℝ} (ht: 0 < t) (hδ: 0≤ δ)
    (hu: δ+t < 1/2) {b: ℝ→ ℝ} (hbc: Qac b) (_hbs: Qak b)
    (hb: ∀ x,0≤ b x∧ b x≤ 1)
    (hone: ∀ x ∈ Icc (δ+t) (1-δ-t),b x= 1) :
    (∫ x in Ioo (0:ℝ) 1, (1-b x)^2) ≤ 2*δ+2*t:=by
  have hbint: IntegrableOn (fun x: ℝ=>b x^2) (Ioo (0:ℝ) 1) :=
    (hbc.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlower: 1-2*δ-2*t≤ ∫ x in Ioo (0:ℝ) 1,b x^2:=by
    calc
      _= ∫ x in Icc (δ+t) (1-δ-t), (1:ℝ) :=by
        simp only [integral_const,Measure.restrict_apply_univ,QaC,QaE,
          Measure.real,Real.volume_Icc,Qbj (by linarith: 0≤ 1-δ-t-(δ+t))]
        ring
      _= ∫ x in Icc (δ+t) (1-δ-t),b x^2:=by
        apply setIntegral_congr_fun QcN
        intro x hx
        dsimp only
        rw [hone x hx,one_pow]
      _≤ ∫ x in Ioo (0:ℝ) 1,b x^2:=by
        apply setIntegral_mono_set hbint (.of_forall fun _=>Qaq _)
        exact .of_forall fun x hx=> ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hi: IntegrableOn (fun _: ℝ=>(1:ℝ)) (Ioo (0:ℝ) 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc
    _≤ ∫ x in Ioo (0:ℝ) 1,1-b x^2:=by
      apply setIntegral_mono_on
        ((continuous_const.sub hbc).pow 2 |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hi.sub hbint) measurableSet_Ioo
      intro x _
      change (1-b x)^2≤ 1-b x^2
      nlinarith [(hb x).1,(hb x).2]
    _= 1-∫ x in Ioo (0:ℝ) 1,b x^2:=by rw [integral_sub hi hbint]; simp
    _≤ _:=by linarith
theorem kW {δ t: ℝ} (hδ: 0≤ δ) (ht: 0 < t)
    (hu: δ+t < 1/2) :
    ∃ χ: ℝ→ ℝ,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) χ∧ Qak χ∧
      Qam χ ⊆ Ioo δ (1-δ) ∧ (∀ x,0≤ χ x∧ χ x≤ 1) ∧
      (∀ x ∈ Icc (δ+t) (1-δ-t),χ x= 1) ∧
      (∫ x in Ioo (0:ℝ) 1, (1-χ x)^2) ≤ 2*δ+2*t:=by
  let b: ContDiffBump (1/2:ℝ) := ⟨1/2-δ-t,1/2-δ-t/2,by linarith,by linarith⟩
  have hs: Qam (b: ℝ→ ℝ) ⊆ Ioo δ (1-δ) :=by
    intro x hx
    rw [b.tsupport_eq] at hx
    change |x-1/2| ≤ 1/2-δ-t/2 at hx
    have hh:=abs_le.mp hx
    constructor <;> linarith
  have hone: ∀ x ∈ Icc (δ+t) (1-δ-t),b x= 1:=by
    intro x hx
    apply b.one_of_mem_closedBall
    change |x-1/2| ≤ 1/2-δ-t
    rw [Qby]
    constructor <;> linarith [hx.1,hx.2]
  refine ⟨b,b.contDiff,b.hasCompactSupport,hs,fun x=> ⟨b.nonneg,b.le_one⟩,hone,?_⟩
  exact rJ ht hδ hu b.continuous b.hasCompactSupport
    (fun _=> ⟨b.nonneg,b.le_one⟩) hone
lemma sJ {χ: ℝ→ ℝ}
    (_hc: Qak χ) (hs: support χ ⊆ Ioo (0:ℝ) 1)
    (_hb: ∀ x,0≤ χ x∧ χ x≤ 1) :
    (∫ x, (1-(dC χ).lift x)^2 ∂Qaf) =
      ∫ x in Ioo (0:ℝ) 1, (1-χ x)^2:=by
  have he:=QdM 1 0
    (fun x: Qaa=>(1-(dC χ).lift x)^2)
  simp only [QaY,QcO,ENNReal.ofReal_one,Qbp] at he
  rw [← he,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change (1-dF χ x)^2= (1-χ x)^2
  rw [kE hs ⟨hx.1.le,hx.2.le⟩]
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma cH (χ: ℝ→ ℝ) (p: Qaa × Qaa) :
    tC (fun q=>χ q.1) p= (dC χ).lift p.1:=by
  rcases p with ⟨p,q⟩
  obtain ⟨x,hx⟩ :=Qep p
  subst p
  rfl
theorem lJ {ι: Type*}
    (m: ι→ ℤ) (hm: ∀ i,m i ≠ 0)
    (C: ι→ Qaa × Qaa→ ℂ)
    (hCc: ∀ i,Qac (C i))
    (hCs: ∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>C i (p.1,p.2)))
    {χ: ℝ→ ℝ} (hχs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) χ)
    (hχc: Qak χ) {δ: ℝ} (hδ: 0≤ δ) (hd: δ < 1/2)
    (hχI: Qam χ ⊆ Ioo δ (1-δ))
    (V: ℝ→ ℝ) (hVp: Periodic V 1)
    (hVs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVd: ∀ x ∈ Ioo δ (1-δ),0 < Qad V x) :
    ∃ F: eA ι,F.m=m∧ F.V=V∧ F.kC δ∧
      (∀ i p,F.A i p= ((dC χ).lift p.1:ℂ)*C i p) ∧
      ∀ i a x,F.A₀ i a x= (χ x:ℂ)*C i ((x:Qaa),a) :=by
  obtain ⟨l,u,R,hdl,hlu,hud,hR,hKI,hbuffer⟩ :=xH
    hχc (by linarith: δ < 1-δ) hχI
  have hs: rB (fun p: ℝ × Qaa=>χ p.1) :=hχs.comp Qbh
  have hc: Qak (fun p: ℝ × Qaa=>χ p.1) :=jW hχc
  have hso: support (fun p: ℝ × Qaa=>χ p.1) ⊆ Ioo (0:ℝ) (0+1) ×ˢ univ:=by
    intro p hp
    have h:=hχI (Qau χ hp)
    exact ⟨⟨hδ.trans_lt h.1,by linarith [h.2]⟩,mem_univ _⟩
  have hsi: support (fun p: ℝ × Qaa=>χ p.1) ⊆ Ioc l u ×ˢ univ:=
    fun p hp=> ⟨hKI (Qau χ hp),mem_univ _⟩
  let F:=pb m hm C hCc hCs (fun _ p=>χ p.1) (fun _=>hs) (fun _=>hc)
    0 l u R (fun _=>hso) (fun _=>hsi) (hδ.trans hdl.le) (by linarith) hlu.le hR
    V hVp hVs (fun x hx=>hVd x (hbuffer hx))
  refine ⟨F,rfl,rfl,⟨rfl,hdl,hud,hVd⟩,?_,fun _ _ _=>rfl⟩
  intro i p
  change (tC (fun q=>χ q.1) p:ℂ)*C i p= _
  rw [cH]
lemma dL {ι: Type*} (F: eA ι)
    {τ: ι→ ι} {m: ι→ ℤ} {C: ι→ Qaa × Qaa→ ℂ}
    {χ: ℝ→ ℝ} (hm: F.m=m) (hmi: ∀ i,m (τ i) = -m i)
    (hc: ∀ i p,C (τ i) p= conj (C i p))
    (hA: ∀ i p,F.A i p= ((dC χ).lift p.1:ℂ)*C i p)
    (hA₀: ∀ i a x,F.A₀ i a x= (χ x:ℂ)*C i ((x:Qaa),a)) :
    F.Reflection τ:=by
  constructor
  · simpa only [hm] using hmi
  · intro i p; rw [hA,hA,hc]; simp only [QbS,Qee]
  · intro i a x; rw [hA₀,hA₀,hc]; simp only [QbS,Qee]
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate
namespace PkT
lemma yH {c: bB →₀ ℂ} (hc: ∀ k,c (-k)=conj (c k))
    (P: bB→ Prop) [DecidablePred P] (hP: ∀ k,P (-k) ↔ P k) :
    ∀ k, (c.filter P) (-k)=conj ((c.filter P) k) :=by
  intro k
  simp only [QeI,hP,hc,apply_ite,map_zero]
  split_ifs <;> rfl
lemma xL {c: bB →₀ ℂ} (hc: ∀ k,c (-k)=conj (c k)) :
    ∀ k,lC c (-k)=conj (lC c k) :=
  yH hc _ (fun _=>by simp)
lemma lW {c: bB →₀ ℂ} (hc: ∀ k,c (-k)=conj (c k)) :
    ∀ k,xC c (-k)=conj (xC c k) :=
  yH hc _ (fun _=>by simp)
lemma yX {c: bB →₀ ℂ} (hc: ∀ k,c (-k)=conj (c k)) :
    ∀ k,zC c (-k)=conj (zC c k) :=
  yH hc _ (fun _=>by simp)
def gG {c: bB →₀ ℂ} (hc: ∀ k,c (-k)=conj (c k)) :
    ↥c.support→ ↥c.support:=fun k=> ⟨-k.val,by
      rw [Finsupp.mem_support_iff,hc]
      exact (map_ne_zero (Qav ℂ)).mpr (Finsupp.mem_support_iff.mp k.property)⟩
lemma tJ {c: bB →₀ ℂ} (hc: ∀ k,c (-k)=conj (c k)) :
    Involutive (gG hc) :=fun _=>QcB (Qbs _)
theorem xI (c: bB →₀ ℂ)
    (hc: ∀ k,c (-k)=conj (c k)) (a b d: Fin 3)
    (hn: ∀ k ∈ c.support,k a ≠ 0)
    {χ: ℝ→ ℝ} (hχs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) χ)
    (hχc: Qak χ) {δ: ℝ} (hδ: 0≤ δ) (hd: δ < 1/2)
    (hχI: Qam χ ⊆ Ioo δ (1-δ))
    (V: ℝ→ ℝ) (hVp: Periodic V 1)
    (hVs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVd: ∀ x ∈ Ioo δ (1-δ),0 < Qad V x) :
    ∃ F: eA ↥c.support,F.V=V∧ F.kC δ∧
      F.Reflection (gG hc) ∧
      (∀ k,F.m k=k.val a) ∧
      ∀ x,gA F.m F.A x= ((dC χ).lift x.2.1:ℂ)*
        ∑ k ∈ c.support,c k*(Qaj (k a) x.1*Qaj (k b) x.2.1*Qaj (k d) x.2.2) :=by
  let C: ↥c.support→ Qaa × Qaa→ ℂ:=
    fun k ua=>c k.val*Qaj (k.val b) ua.1*Qaj (k.val d) ua.2
  have hCc k: Qac (C k) :=by dsimp [C]; fun_prop
  have hCs k: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>C k (p.1,p.2)) :=
    (contDiff_const.mul ((yF (k.val b)).comp Qbh)).mul
      ((yF (k.val d)).comp Qcj)
  obtain ⟨F,hFm,hFV,hFg,hFA,hFA₀⟩ :=lJ
    (fun k: ↥c.support=>k.val a) (fun k=>hn k.val k.property) C hCc hCs
    hχs hχc hδ hd hχI V hVp hVs hVd
  have hCr k p: C (gG hc k) p=conj (C k p) :=by
    simp only [C,gG,hc,Pi.neg_apply,Qdu,QbS]
  have hFr:=dL F hFm (fun _=>rfl) hCr hFA hFA₀
  refine ⟨F,hFV,hFg,hFr,fun _=>QcC hFm _,?_⟩
  intro x
  simp only [gA,oA,hFA,hFm,C]
  rw [Qdt]
  change (∑ k ∈ c.support.attach, _) = _
  refine (Qbt rfl (fun k _=> ?_)).trans
    (Finset.sum_attach c.support (fun k=>((dC χ).lift x.2.1:ℂ)*
      (c k*(Qaj (k a) x.1*Qaj (k b) x.2.1*Qaj (k d) x.2.2))))
  ring
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace PkT
lemma mW (c: bB →₀ ℂ) (p: bB→ Prop)
    [DecidablePred p] (x: aA) :
    lA (c.filter p) x= ∑ k ∈ c.support,if p k then c k*iD k x else 0:=by
  classical
  simp only [lA,Qdr,Finsupp.support_filter,Finset.sum_filter]
  apply Qbt rfl
  intro k _
  by_cases h: p k <;> simp [h]
lemma bO (k: bB) (ua: Qaa × Qaa) :
    (∫ θ,iD k (θ,ua) ∂xA) =
      if k 0=0 then Qaj (k 1) ua.1*Qaj (k 2) ua.2 else 0:=by
  simp only [iD,integral_mul_const,jO]
  split_ifs <;> simp_all
lemma sR (c: bB →₀ ℂ) (x: aA) :
    lA (lC c) x=
      lA c x-∫ θ,lA c (θ,x.2) ∂xA:=by
  classical
  have hsplit: ∀ k, (if k 0≠0 then c k*iD k x else 0) =
      c k*iD k x-c k*(if k 0=0 then Qaj (k 1) x.2.1*Qaj (k 2) x.2.2 else 0) :=by
    intro k
    by_cases hk: k 0=0
    · simp [hk,iD]
    · simp [hk]
  rw [lC,mW]
  simp_rw [hsplit]
  rw [Qdn]
  congr 1
  change _= ∫ θ, ∑ k ∈ c.support,c k*iD k (θ,x.2) ∂xA
  rw [integral_finsetSum]
  · apply Qbt rfl
    intro k _
    rw [integral_const_mul,bO]
  · intro k _
    exact (continuous_const.mul ((rT k).comp
      (continuous_id.prodMk Qbi))).integrable_of_hasCompactSupport
        (Qao _)
lemma sQ (c: bB →₀ ℂ) {B: ℝ} (_hB: 0≤ B)
    (hc: ∀ x, ‖lA c x‖ ≤ B) (ua: Qaa × Qaa) :
    (∫ θ, ‖lA (lC c) (θ,ua)‖^2 ∂xA) ≤ B^2:=by
  have hcont: Qac (fun θ=>lA c (θ,ua)) :=
    (mB c).comp (continuous_id.prodMk Qbi)
  simp_rw [sR]
  have hf:=hcont.memLp_of_hasCompactSupport (p:=2) (μ:=xA) (Qao _)
  refine (iW hf).trans ?_
  have he: (∫ θ: Qaa,B^2 ∂xA) = B^2:=by simp
  rw [← he]
  apply integral_mono (hcont.norm.pow 2 |>.integrable_of_hasCompactSupport
    (Qao _)) (integrable_const _)
  intro θ
  exact pow_le_pow_left₀ (QaM _) (hc (θ,ua)) 2
lemma uS (c: bB →₀ ℂ) {B: ℝ} (hB: 0≤ B)
    (hc: ∀ x, ‖lA c x‖ ≤ B) {χ: Qaa→ ℝ} (hχ: Qac χ) :
    (∫ x: aA, ‖lA (lC c) x-
      (χ x.2.1:ℂ)*lA (lC c) x‖^2 ∂bA) ≤
      B^2 * ∫ u, (1-χ u)^2 ∂xA:=by
  let f:=lA (lC c)
  have hfc: Qac f:=mB _
  have he (x: aA) : ‖f x-(χ x.2.1:ℂ)*f x‖^2= (1-χ x.2.1)^2*‖f x‖^2:=by
    rw [show f x-(χ x.2.1:ℂ)*f x= ((1-χ x.2.1:ℝ):ℂ)*f x by push_cast; ring,
      Qay,QbK,Qar,QbL,sq_abs]
  change (∫ x: aA, ‖f x-(χ x.2.1:ℂ)*f x‖^2 ∂bA) ≤ _
  simp_rw [he]
  have hi: Integrable (fun x: aA=>(1-χ x.2.1)^2*‖f x‖^2) bA:=
    (((continuous_const.sub (hχ.comp (continuous_fst.comp QaU))).pow 2).mul
      (hfc.norm.pow 2)).integrable_of_hasCompactSupport (Qao _)
  rw [integral_prod_symm _ hi]
  simp_rw [integral_const_mul]
  calc
    _≤ ∫ ua, (1-χ ua.1)^2*B^2 ∂nA:=by
      apply integral_mono (by simpa only [integral_const_mul] using hi.integral_prod_right)
        ((((continuous_const.sub (hχ.comp Qaz)).pow 2).mul Qbi).integrable_of_hasCompactSupport
          (Qao _))
      intro ua
      exact Qaw (sQ c hB hc ua) (Qaq _)
    _= _:=by
      rw [integral_prod]
      · simp only [integral_const,probReal_univ,Qbp]
        rw [integral_mul_const,QaT]
      · exact (((continuous_const.sub (hχ.comp Qaz)).pow 2).mul Qbi).integrable_of_hasCompactSupport
          (Qao _)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma pN {δ: ℝ} (fD: zB δ)
    (hδ: 0 < δ) (hd: δ < 1/8) :
    (∫ a, (1-vA fD a)^2 ∂xA) ≤ 4*δ:=by
  have hs: support fD.ψ ⊆ Ioo (0:ℝ) 1:=fun x hx=>by
    have hh:=fD.lI (Qau _ hx)
    exact ⟨hδ.trans hh.1,by linarith [hh.2]⟩
  change (∫ a, (1-(dC fD.ψ).lift a)^2 ∂xA) ≤ _
  rw [sJ fD.eF hs (fun x=> ⟨fD.oa x,fD.pa x⟩)]
  have hh:=rJ hδ hδ.le (by linarith: δ+δ < 1/2)
    fD.xG.continuous fD.eF (fun x=> ⟨fD.oa x,fD.pa x⟩)
    (by simpa only [two_mul,sub_sub] using fD.ψ_one)
  linarith
lemma sT {f: aA→ ℂ} (hf: Qac f)
    {B: ℝ} (_hB: 0≤ B) (hb: ∀ x, ‖f x‖ ≤ B)
    {χ: Qaa→ ℝ} (hχ: Qac χ) :
    sC f (fun x=>(χ x.2.1:ℂ)*f x) ≤
      B^2*(∫ u, (1-χ u)^2 ∂xA) :=by
  have he (x: aA) : ‖f x-(χ x.2.1:ℂ)*f x‖^2= (1-χ x.2.1)^2*‖f x‖^2:=by
    rw [show f x-(χ x.2.1:ℂ)*f x= ((1-χ x.2.1:ℝ):ℂ)*f x by push_cast; ring,
      Qay,QbK,Qar,QbL,sq_abs]
  unfold sC
  simp_rw [he]
  calc
    _≤ ∫ x: aA, (1-χ x.2.1)^2*B^2 ∂bA:=by
      apply integral_mono
        (((continuous_const.sub (hχ.comp (continuous_fst.comp QaU))).pow 2).mul (hf.norm.pow 2)
          |>.integrable_of_hasCompactSupport (Qao _))
        (((continuous_const.sub (hχ.comp (continuous_fst.comp QaU))).pow 2).mul Qbi
          |>.integrable_of_hasCompactSupport (Qao _))
      intro x
      exact Qaw (pow_le_pow_left₀ (QaM _) (hb x) 2) (Qaq _)
    _= _:=by
      rw [integral_prod]
      · simp only [integral_const,probReal_univ,Qbp]
        rw [integral_prod]
        · simp only [integral_const,probReal_univ,Qbp]
          rw [integral_mul_const,QaT]
        · exact (((continuous_const.sub (hχ.comp Qaz)).pow 2).mul Qbi).integrable_of_hasCompactSupport (Qao _)
      · exact (((continuous_const.sub (hχ.comp (continuous_fst.comp QaU))).pow 2).mul Qbi).integrable_of_hasCompactSupport (Qao _)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
def jE (c: bB →₀ ℂ) (a b d: Fin 3) (x: aA) : ℂ:=
  ∑ k ∈ c.support,c k*(Qaj (k a) x.1*Qaj (k b) x.2.1*Qaj (k d) x.2.2)
def yP (c: bB →₀ ℂ) : ℝ:= ∑ k ∈ c.support, ‖c k‖
lemma qZ (c: bB →₀ ℂ) : 0≤ yP c:=
  Qed (fun _ _=>QaM _)
lemma yL (c: bB →₀ ℂ) (a b d: Fin 3) :
    Qac (jE c a b d) :=by
  unfold jE
  apply Qbw
  intro k _
  fun_prop
lemma zX (c: bB →₀ ℂ) (a b d: Fin 3) (x: aA) :
    ‖jE c a b d x‖ ≤ yP c:=by
  apply (norm_sum_le _ _).trans_eq
  simp only [Qay,QcF,QbB,QaE,yP]
lemma aY {c: bB →₀ ℂ} {k: bB}
    (hk: k ∈ (lC c).support) : k 0 ≠ 0:=by
  have hh:=Finsupp.mem_support_iff.mp hk
  intro hn
  exact hh (by simp [lC,hn])
lemma rZ (c: bB →₀ ℂ) (x: aA) :
    lA c x=lA (lC c) x+
      lA (xC c) x+lA (zC c) x:=by
  have hs:=congrArg (fun q=>lA q x) (wb c)
  unfold lA at hs
  rw [QeG (by simp) (by intros; ring),
    QeG (by simp) (by intros; ring)] at hs
  exact hs.symm
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma fB {f: aA→ ℂ} (hf: Qac f) : MemLp f 2 bA:=
  hf.memLp_of_hasCompactSupport (Qao _)
lemma rotatedTensor_chart {d: bB →₀ ℂ} {a b w: Fin 3} (h: ∀ k ∈ d.support,k w=0)
    (G: Qaa→ Qaa) : jE d a b w ∘ rA G=jE d w a b:=by
  funext x
  apply Qbt rfl
  intro k hk
  simp only [QbT,rA,rH,uR,Qdw,Equiv.coe_fn_mk,
    h k hk,fourier_zero,QaX,QaE]
theorem exists_slow_step (F H: lB) (hmi: Injective F.data.m)
    {δ: ℝ} (hδ: 0≤ δ) (hgF: F.data.kC δ) (hgH: H.data.kC δ) (hV: H.data.V=F.data.V)
    (β: QcH aA) (hβc: Qac β) (hβm: MeasurePreserving β bA bA)
    (d: bB →₀ ℂ) (hd: ∀ k,d (-k)=conj (d k)) (a b w: Fin 3) (hn: ∀ k ∈ d.support,k a ≠ 0)
    {T: aA→ ℂ} (hT: ∀ G,jE d a b w ∘ rA G ∘ β=T)
    (Q: yC) (frame: dB)
    {ε κ ζ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) (hζ: 0 < ζ) :
    ∃ F' H' : lB, ∃ G: Qaa→ Qaa, ∃ frame' : dB,
      Qac G∧ frame'.lE=frame.lE.trans (rA G) ∧ H'.data.V=F'.data.V∧ Injective F'.data.m∧
      (∃ δ' : ℝ,0 < δ' ∧ δ' < 1/8∧ δ' < κ∧ F'.data.kC δ' ∧ H'.data.kC δ') ∧
      Q.oI ζ frame F.data.V frame' F'.data.V∧
      jA (F.vector ∘ β) (F'.vector ∘ (β.trans (rA G))) < ε∧
      jA (fun x=>H.vector (β x)+T x) (H'.vector ∘ (β.trans (rA G))) < ε∧
      (∫ z, |F'.density z-F.density z| ∂xA) < ε:=by
  classical
  let B:=yP d
  have hB: 0≤ B:=qZ d
  obtain ⟨s,hsδ,hjet,hmi',⟨τ',hτ',hrF'⟩,⟨σ',hσ',hrH'⟩,hF',hH',hp⟩ :=
    mZ F.data H.data hmi hδ hgF hgH hV F.neg H.neg F.vY H.vY
      F.qH H.qH Q frame (QcD hε) (QbG hκ (by positivity: 0 < (ε/2)^2/(4*(B^2+1)))) hζ
  let F' : lB:= ⟨_,inferInstance,(s.reindex QaP).final,τ',hτ',hrF'⟩
  let H₁: lB:= ⟨_,inferInstance,(s.reindex QbH).final,σ',hσ',hrH'⟩
  obtain ⟨P,hPV,hPg,hPr,_,hPv⟩ :=xI d hd a b w hn s.fD.xG
    s.fD.eF s.tY.le (by linarith [s.yZ]) s.fD.lI s.final.V s.final.periodic
    s.final.pB s.good.2.2.2
  let P' : lB:= ⟨↥d.support,inferInstance,P,gG hd,tJ hd,hPr⟩
  have hH₁g: H₁.data.kC s.δ:=(s.reindex QbH).good
  let H' :=H₁.append P' s.tY.le hH₁g hPg hPV
  have hχc:=kD (s.eD.oN s.n)
  have hχm:=cC (s.eD.oN s.n).measurable
  refine ⟨F',H',s.eD.H s.n,s.rW frame,s.eD.oN s.n,rfl,rfl,hmi',
    ⟨s.δ,s.tY,s.yZ,hsδ.trans_le (Qbu _ _),(s.reindex QaP).good,
      H₁.data.zb P'.data s.tY.le hH₁g hPg hPV⟩,hjet,?_,?_,hp.trans (half_lt_self hε)⟩
  · change jA (F.vector ∘ β) ((F'.vector ∘ rA (s.eD.H s.n)) ∘ β) < ε
    rw [fG β hβc hβm]
    exact hF'.trans (half_lt_self hε)
  · have hv:=H₁.ob P' s.tY.le hH₁g hPg hPV
    change H'.vector= _ at hv
    rw [← hT (s.eD.H s.n),hv]
    have hPe: sC (jE d a b w) P'.vector≤ 4*s.δ*B^2:=by
      rw [show P'.vector= fun x=>(vA s.fD x.2.1:ℂ)*jE d a b w x from funext hPv]
      apply (sT (yL d a b w) hB
        (zX d a b w) (mC s.fD)).trans
      nlinarith [Qaw (pN s.fD s.tY s.yZ) (Qaq B)]
    have hη:=(lt_div_iff₀ (by positivity: (0:ℝ) < 4*(B^2+1))).1 (hsδ.trans_le (QbD _ _))
    have hP: jA (jE d a b w ∘ rA (s.eD.H s.n) ∘ β)
        (P'.vector ∘ (β.trans (rA (s.eD.H s.n)))) < ε/2:=by
      change jA (jE d a b w ∘ (β.trans (rA (s.eD.H s.n)))) _ < _
      rw [fG (β.trans (rA (s.eD.H s.n))) (hχc.comp hβc) (hχm.comp hβm),pK _ _ (QcD hε)]
      nlinarith [s.tY,Qaq B]
    have hH: jA (H.vector ∘ β) ((H₁.vector ∘ rA (s.eD.H s.n)) ∘ β) < ε/2:=by
      rw [fG β hβc hβm]; exact hH'
    have hh:=lZ (fB (H.qC.comp hβc))
      (fB ((H₁.qC.comp hχc).comp hβc))
      (fB ((yL d a b w).comp (hχc.comp hβc)))
      (fB (P'.qC.comp (hχc.comp hβc)))
    exact (hh.trans_lt (QcY hH hP)).trans_eq (by ring)
theorem tT (F H: lB) (hmi: Injective F.data.m)
    {δ: ℝ} (hδ: 0≤ δ) (hgF: F.data.kC δ) (hgH: H.data.kC δ) (hV: H.data.V=F.data.V)
    (c: bB →₀ ℂ) (hc0: c 0=0) (hcr: ∀ k,c (-k)=conj (c k))
    (Q: yC) (frame: dB)
    {ε κ ζ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) (hζ: 0 < ζ) :
    ∃ F' H' : lB, ∃ α: QcH aA, ∃ frame' : dB,
      Qac α∧ MeasurePreserving α bA bA∧
      frame'.lE=frame.lE.trans α∧ H'.data.V=F'.data.V∧ Injective F'.data.m∧
      (∃ δ' : ℝ,0 < δ' ∧ δ' < 1/8∧ δ' < κ∧ F'.data.kC δ' ∧ H'.data.kC δ') ∧
      Q.oI ζ frame F.data.V frame' F'.data.V∧
      jA F.vector (F'.vector ∘ α) < ε∧
      jA (fun x=>H.vector x+lA (xC c) x+lA (zC c) x)
        (H'.vector ∘ α) < ε∧
      (∫ z, |F'.density z-F.density z| ∂xA) < ε:=by
  obtain ⟨F₁,H₁,G,f₁,hG,hf₁,hV₁,hi₁,⟨δ₁,hδ₁,-,-,hg₁,hh₁⟩,hj₁,hF₁,hH₁,hp₁⟩ :=
    exists_slow_step F H hmi hδ hgF hgH hV (Equiv.refl _) QaI (MeasurePreserving.id _)
      (xC c) (lW hcr) 1 2 0 (fun k hk=>by simp [xC] at hk; exact hk.2.2)
      (T:=lA (xC c)) (fun G=>rotatedTensor_chart (fun k hk=>by simp [xC] at hk; exact hk.2.1) G) Q frame (QcD hε) hκ (QcD hζ)
  have hc:=kD hG
  have hm:=cC hG.measurable
  obtain ⟨F₂,H₂,J,f₂,hJ,hf₂,hV₂,hi₂,hg₂,hj₂,hF₂,hH₂,hp₂⟩ :=
    exists_slow_step F₁ H₁ hi₁ hδ₁.le hg₁ hh₁ hV₁ (rA G) hc hm
      (zC c) (yX hcr) 2 0 1 (fun _=>aa hc0)
      (T:=lA (zC c)) (fun J=>by
        rw [← Function.comp_assoc,rotatedTensor_chart (fun k hk=>by simp [zC] at hk; exact hk.2.2) J]
        exact rotatedTensor_chart (fun k hk=>by simp [zC] at hk; exact hk.2.1) G) Q f₁ (QcD hε) hκ (QcD hζ)
  have hpc:=fB (mB (zC c))
  refine ⟨F₂,H₂,(rA G).trans (rA J),f₂,(kD hJ).comp hc,
    (cC hJ.measurable).comp hm,by rw [hf₂,hf₁,Equiv.trans_assoc],hV₂,hi₂,hg₂,
    (hj₁.trans hj₂).mono (by linarith),?_,?_,?_⟩
  · exact ((bE F.kJ (fB (F₁.qC.comp hc))
      (fB (F₂.qC.comp ((kD hJ).comp hc)))).trans_lt
      (QcY hF₁ hF₂)).trans_eq (by ring)
  · have h1: jA (fun x=>H.vector x+lA (xC c) x+lA (zC c) x)
        (fun x=>(H₁.vector ∘ rA G) x+lA (zC c) x) < ε/2:=by
      exact (qI (fun x=>H.vector x+lA (xC c) x) _ _).trans_lt hH₁
    exact ((bE (fB ((H.qC.add
      (mB _)).add (mB _)))
      (fB ((H₁.qC.comp hc).add (mB _)))
      (fB (H₂.qC.comp ((kD hJ).comp hc)))).trans_lt
      (QcY h1 hH₂)).trans_eq (by ring)
  · exact ((xP F₂.iF F₁.iF F.iF).trans_lt
      (QcY hp₂ hp₁)).trans_eq (by ring)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
lemma uT {f g: aA→ ℂ} (hf: Qac f) (hg: Qac g)
    {e: ℝ} (he: 0≤ e) (h: ∀ x, ‖f x-g x‖ ≤ e) : jA f g≤ e:=by
  have hh: jA f g^2≤ e^2:=by
    rw [qW,sC]
    calc
      _≤ ∫ _x: aA,e^2 ∂bA:=
        integral_mono (((hf.sub hg).norm.pow 2).integrable_of_hasCompactSupport
          (Qao _)) (integrable_const _)
          (fun x=>pow_le_pow_left₀ (QaM _) (h x) 2)
      _= _:=by simp
  nlinarith [vQ f g]
lemma ba {δ e t: ℝ} (hδ: 0≤ δ) (hd: δ < 1/2)
    (he: 0 < e) (hem: e≤ 1/8) (ht: 0 < t) (htm: t≤ e^2) :
    (1+e)^2*(2*δ+2*t) < (Qan (2*δ)+5*e)^2:=by
  have hs: 0≤ Qan (2*δ) :=QcR _
  have hss: (Qan (2*δ))^2=2*δ:=Qdi (by positivity)
  have hs1: Qan (2*δ) ≤ 1:=(Real.sqrt_le_iff).2 ⟨by norm_num,by linarith⟩
  have he2: e^2≤ e/8:=by nlinarith
  have hm: (1+e)*(Qan (2*δ)+2*e) < Qan (2*δ)+5*e:=by
    have hh:=Qaw hs1 he.le
    nlinarith
  have hn: 0≤ (1+e)*(Qan (2*δ)+2*e) :=by positivity
  have hb: 2*δ+2*t≤ (Qan (2*δ)+2*e)^2:=by
    nlinarith [QbN hs he.le]
  have hmul:=Qaw hb (Qaq (1+e))
  have hsq:=sq_lt_sq₀ hn (by positivity: 0≤ Qan (2*δ)+5*e) |>.2 hm
  rw [QbL] at hsq
  exact hmul.trans_lt hsq
theorem vT {h: aA→ ℂ} (hh: Qac h)
    (hr: ∀ x,conj (h x)=h x) (hc: ∫ x,h x ∂bA=0) (hb: ∀ x, ‖h x‖ ≤ 1)
    {δ: ℝ} (hδ: 0≤ δ) (hd: δ < 1/2)
    (V: ℝ→ ℝ) (hp: Periodic V 1) (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hv: ∀ x ∈ Ioo δ (1-δ),0 < Qad V x)
    {ε: ℝ} (hε: 0 < ε) :
    ∃ c: bB →₀ ℂ,c 0=0∧ (∀ k,c (-k)=conj (c k)) ∧
      ∃ H: lB,H.data.V=V∧ H.data.kC δ∧
      jA h (fun x=>H.vector x+lA (xC c) x+lA (zC c) x)
        < Qan (2*δ)+ε:=by
  classical
  let e:=min (ε/8) (1/8)
  have he: 0 < e:=QbG (by positivity) (by norm_num)
  have hem: e≤ 1/8:=QbD _ _
  have heε: 8*e≤ ε:=by have:=Qbu (ε/8) (1/8); dsimp [e]; linarith
  obtain ⟨c,hc0,hcr,hce⟩ :=tS hh hr hc he
  let t:=min (e^2) ((1/2-δ)/2)
  have ht: 0 < t:=QbG (sq_pos_of_pos he) (by linarith)
  have hdt: δ+t < 1/2:=by have:=QbD (e^2) ((1/2-δ)/2); dsimp [t]; linarith
  obtain ⟨χ,hχs,hχc,hχI,hχb,_hχ1,hχe⟩ :=kW hδ ht hdt
  obtain ⟨P,hPV,hPg,hPr,_hPm,hPv⟩ :=xI (lC c)
    (xL hcr) 0 1 2 (fun _=>aY)
    hχs hχc hδ hd hχI V hp hs hv
  let H: lB:= ⟨_,inferInstance,P,gG (xL hcr),
    tJ _,hPr⟩
  refine ⟨c,hc0,hcr,H,hPV,hPg,?_⟩
  have hχsupp: support χ ⊆ Ioo (0:ℝ) 1:=fun x hx=>by
    have hx:=hχI (Qau _ hx)
    exact ⟨hδ.trans_lt hx.1,by linarith [hx.2]⟩
  have hχcont: Qac ((dC χ).lift) :=
    cD (by simpa only [Periodic.lift_coe] using (nG hχs hχc).continuous)
  have hHv: H.vector= fun x=>((dC χ).lift x.2.1:ℂ)*lA (lC c) x:=by
    funext x
    exact hPv x
  have hcb (x: aA) : ‖lA c x‖ ≤ 1+e:=by
    have ht:=norm_le_norm_add_norm_sub (h x) (lA c x)
    linarith [hb x,hce x]
  have hA: jA (lA (lC c)) H.vector < Qan (2*δ)+5*e:=by
    apply (pK _ _ (by positivity)).2
    rw [hHv]
    have htE:=uS c (by positivity: 0≤ 1+e) hcb hχcont
    have hl:=sJ hχc hχsupp hχb
    rw [hl] at htE
    exact htE.trans_lt ((Qaw hχe (Qaq (1+e))).trans_lt
      (ba hδ hd he hem ht (Qbu _ _)))
  have hpoly: jA h (lA c) ≤ e:=uT hh
    (mB c) he.le (fun x=>(hce x).le)
  let K:=fun x=>H.vector x+lA (xC c) x+lA (zC c) x
  have hKc: Qac K:=(H.qC.add (mB _)).add (mB _)
  have hAK: jA (lA c) K= jA (lA (lC c)) H.vector:=by
    have hcFun:=funext (rZ c)
    rw [hcFun]
    change jA (fun x=>(lA (lC c) x+lA (xC c) x)+lA (zC c) x)
      (fun x=>(H.vector x+lA (xC c) x)+lA (zC c) x) = _
    rw [qI,qI]
  have hsum:=bE (fB hh) (fB (mB c))
    (fB hKc)
  rw [hAK] at hsum
  have hh' :=hsum.trans_lt (add_lt_add_of_le_of_lt hpoly hA)
  exact hh'.trans_le (by dsimp [e] at *; linarith)
end PkT
end
end
end OAI
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace PkT
structure vC where
  Index: Type
  finite: QaG Index
  m: Index→ ℤ
  injective: Injective m
  nonzero: ∀ i,m i ≠ 0
  A: Index→ Qaa × Qaa→ ℂ
  measurable: ∀ i,Qai (A i)
  memLp: ∀ i,MemLp (A i) 2 nA
instance  (x: vC) : QaG x.Index:=x.finite
namespace vC
variable (F: vC)
def vector:=gA F.m F.A
def spectrum (φ: Qaa→ Qaa) : Measure Qaa:=
  ∑ i,zA φ (F.m i) (F.A i)
def Reflection (τ: F.Index→ F.Index) : Prop:=
  Involutive τ∧ (∀ i,F.m (τ i) = -F.m i) ∧ ∀ i ua,F.A (τ i) ua= conj (F.A i ua)
def Supported (l u: ℝ) : Prop:=
  ∀ i,support (F.A i) ⊆ ((fun x: ℝ=>(x: Qaa)) '' Icc l u) ×ˢ univ
lemma kJ: MemLp F.vector 2 bA:=gC F.memLp
lemma spectrum_eq [Qas F.Index] [QcX F.Index]
    {φ: Qaa→ Qaa} (hφ: Qai φ) :
    F.spectrum φ= eC φ F.m F.A:=
  (qE hφ F.m F.measurable).symm
lemma bc {φ: Qaa→ Qaa} (hφ: Qai φ)
    (hflat: F.spectrum φ= xA) (n: ℤ) :
    (∫ x,conj (F.vector x)*F.vector (iC φ n x) ∂bA) =
      if n= 0 then 1 else 0:=by
  let: Qas F.Index:= ⊤
  let: QcX F.Index:= ⟨fun _=>trivial⟩
  exact pV hφ F.injective F.measurable F.memLp
    ((F.spectrum_eq hφ).symm.trans hflat) n
end vC
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace PkT
lemma tR (F: vC)
    {τ: F.Index→ F.Index} (hr: F.Reflection τ) {ε: ℝ} (hε: 0 < ε) :
    ∃ g: F.Index→ Qaa × Qaa→ ℂ,
      (∀ i,Qac (g i)) ∧
      (∀ i,Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) (fun p: ℝ × ℝ=>g i (p.1,p.2))) ∧
      (∀ i p,g (τ i) p= conj (g i p)) ∧
      ∀ i,eLpNorm (fun p=>F.A i p-g i p) 2 nA < Qap ε:=by
  classical
  choose a hac has hae using fun i=>uU (F.memLp i) hε
  let g:=fun i=>if 0 < F.m i then a i else fun p=>conj (a (τ i) p)
  have hneg (i: F.Index) (hi: ¬ 0 < F.m i) : 0 < F.m (τ i) :=by
    rw [hr.2.1]
    have hn:=F.nonzero i
    omega
  refine ⟨g,?_,?_,?_,?_⟩
  · intro i
    dsimp only [g]
    split_ifs
    · exact hac i
    · exact Complex.continuous_conj.comp (hac (τ i))
  · intro i
    dsimp only [g]
    split_ifs
    · exact has i
    · exact Complex.conjCLE.contDiff.comp (has (τ i))
  · intro i p
    by_cases hi: 0 < F.m i
    · have hti: ¬ 0 < F.m (τ i) :=by rw [hr.2.1]; omega
      simp [g,hi,hti,hr.1 i]
    · simp [g,hi,hneg i hi]
  · intro i
    by_cases hi: 0 < F.m i
    · simpa only [g,hi,↓reduceIte,if_true] using hae i
    · have he: (fun p=>F.A i p-g i p) = fun p=>conj (F.A (τ i) p-a (τ i) p) :=by
        funext p
        simp [g,hi,map_sub,hr.2.2]
      rw [he]
      have hn: eLpNorm (fun p=>conj (F.A (τ i) p-a (τ i) p)) 2 nA=
          eLpNorm (fun p=>F.A (τ i) p-a (τ i) p) 2 nA:=
        eLpNorm_star
      rw [hn]
      exact hae (τ i)
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace PkT
theorem wO (F: vC)
    {τ: F.Index→ F.Index} (hr: F.Reflection τ)
    {δ l u: ℝ} (hδ: 0≤ δ) (hd: δ < 1/2) (hdl: δ < l) (hud: u < 1-δ)
    (hsupp: F.Supported l u)
    (V: ℝ→ ℝ) (hVp: Periodic V 1)
    (hVs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hVd: ∀ x ∈ Ioo δ (1-δ),0 < Qad V x)
    {ε: ℝ} (hε: 0 < ε) :
    ∃ G: eA F.Index,G.m=F.m∧ G.V=V∧ G.kC δ∧
      G.Reflection τ∧ jA F.vector (gA G.m G.A) < ε:=by
  classical
  obtain ⟨χ,hχs,hχc,hχI,hχb,hχ1⟩ :=eO isCompact_Icc Qbg
    (show Icc l u ⊆ Ioo δ (1-δ) from fun x hx=> ⟨hdl.trans_le hx.1,hx.2.trans_lt hud⟩)
  have hχsupp: support (fun p: ℝ × Qaa=>χ p.1) ⊆ Ioo (0:ℝ) (0+1) ×ˢ univ:=by
    intro p hp
    have h:=hχI (Qau χ hp)
    exact ⟨⟨hδ.trans_lt h.1,by linarith [h.2]⟩,mem_univ _⟩
  have hχone: ∀ p ∈ Icc l u ×ˢ (univ: Set Qaa),χ p.1= 1:=
    fun p hp=>(hχ1 p.1 hp.1).self_of_nhds
  have hc: (0:ℝ) < Qbd F.Index+1:=by positivity
  obtain ⟨C,hCc,hCs,hCr,hCe⟩ :=tR F hr (QbA hε hc)
  obtain ⟨G,hGm,hGV,hGd,hGA,hGA₀⟩ :=lJ F.m F.nonzero C
    hCc hCs hχs hχc hδ hd hχI V hVp hVs hVd
  have hGr: G.Reflection τ:=dL G hGm hr.2.1 hCr hGA hGA₀
  refine ⟨G,hGm,hGV,hGd,hGr,?_⟩
  have hGl i: MemLp (G.A i) 2 nA:=(G.aB i).memLp_of_hasCompactSupport
    (Qao _)
  have hge i: eLpNorm (fun p=>F.A i p-G.A i p) 2 nA <
      Qap (ε/(Qbd F.Index+1)) :=by
    apply Qbc
      (eLpNorm_mono ?_)
      (hCe i)
    intro p
    have he:=vU hχsupp (hδ.trans_lt hdl) (by linarith: u < 0+1)
      hχone (hsupp i) p
    rw [cH] at he
    have hb:=oT hχsupp (fun p=>hχb p.1) p
    rw [cH] at hb
    calc
      _= ‖((dC χ).lift p.1:ℂ)*(F.A i p-C i p)‖ :=by
        rw [hGA,QbJ,he]
      _≤ _:=by
        rw [Qay,QbK,Qar,QaA hb.1]
        exact QdU (QaM _) hb.2
  rw [hGm]
  exact gX F.memLp hGl hε hge
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace PkT
lemma eL {f: aA→ ℂ} (hf: MemLp f 2 bA) :
    jA f 0= ‖hf.toLp f‖ :=by
  rw [wC hf MemLp.zero]
  simp
namespace vC
variable (F: vC)
lemma gb {φ: Qaa→ Qaa} (hφ: Qai φ)
    (hflat: F.spectrum φ=xA) : jA F.vector 0=1:=by
  have hm:=F.bc hφ hflat 0
  have hi: (∫ x, ‖F.vector x‖^2 ∂bA)=1:=by
    have he: (fun x=>conj (F.vector x)*F.vector (iC φ 0 x)) =
        fun x=>((‖F.vector x‖^2:ℝ):ℂ) :=by
      funext x
      simp only [iC,zero_smul,QbW]
      exact yI (F.vector x)
    rw [he,integral_complex_ofReal] at hm
    simp only [ite_true] at hm
    exact_mod_cast hm
  have hd: jA F.vector 0^2=1:=by
    rw [qW,sC]
    simpa only [Pi.zero_apply,QaL] using hi
  nlinarith [vQ F.vector 0]
lemma nW (G: eA F.Index) (hm: G.m=F.m)
    {φ: Qaa→ Qaa} (hφ: Qai φ)
    (hφG: φ=fun u=>(G.periodic.lift u:Qaa)) (hflat: F.spectrum φ=xA) :
    (∫ z, |(∑ i,G.tA i z)-1| ∂xA) ≤
      (jA (gA G.m G.A) 0+1)*
        jA F.vector (gA G.m G.A) :=by
  let: Qas F.Index:= ⊤
  let: QcX F.Index:= ⟨fun _=>trivial⟩
  have hGl i: MemLp (G.A i) 2 nA:=(G.aB i).memLp_of_hasCompactSupport
    (Qao _)
  have hGp: eC φ F.m G.A=
      xA.withDensity (fun z=>Qap (∑ i,G.tA i z)) :=by
    rw [← hm,hφG]
    have hψ: Qai (fun u=>(G.periodic.lift u:Qaa)) :=
      AddCircle.measurable_mk'.comp G.wJ.measurable
    exact (qE hψ G.m (fun i=>(G.aB i).measurable)).trans
      G.jJ
  have hFp: eC φ F.m F.A=
      xA.withDensity (fun _=>Qap (1:ℝ)) :=by
    rw [← F.spectrum_eq hφ,hflat]
    simp
  have he:=qQ hφ F.injective
    (fun i=>(G.aB i).measurable) F.measurable hGl F.memLp
    (QeC _ (fun i _=>G.lD i)) Qeb
    (integrable_finsetSum _ (fun i _=>G.bH i)) (integrable_const _)
    (fun z=>Qed (fun i _=>G.oD i z)) (fun _=>zero_le_one)
    hGp hFp
  rw [← eL (gC hGl),
    ← eL (gC F.memLp)] at he
  change (∫ z, |(∑ i,G.tA i z)-1| ∂xA) ≤
      (jA (gA F.m G.A) 0+jA F.vector 0)*
        jA (gA F.m G.A) F.vector at he
  rw [F.gb hφ hflat,bU _ F.vector] at he
  simpa only [hm] using he
end vC
end PkT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace PkT
theorem xY (F: vC)
    {τ: F.Index→ F.Index} (hr: F.Reflection τ)
    {δ l u: ℝ} (hδ: 0≤ δ) (hd: δ < 1/2) (hdl: δ < l) (hud: u < 1-δ)
    (hsupp: F.Supported l u)
    (V: ℝ→ ℝ) (hp: Periodic V 1) (hs: Qab ℝ ((⊤:ℕ∞):Qae ℕ∞) V)
    (hv: ∀ x ∈ Ioo δ (1-δ),0 < Qad V x)
    (hflat: F.spectrum (fun z=>(hp.lift z:Qaa))=xA)
    {h: aA→ ℂ} (hh: Qac h) (hrh: ∀ x,conj (h x)=h x)
    (hch: ∫ x,h x ∂bA=0) (hbh: ∀ x, ‖h x‖ ≤ 1)
    (Q: yC) (frame: dB)
    {ε κ ζ: ℝ} (hε: 0 < ε) (hκ: 0 < κ) (hζ: 0 < ζ) :
    ∃ G H: lB, ∃ α: QcH aA, ∃ frame' : dB,
      Qac α∧ MeasurePreserving α bA bA∧
      frame'.lE=frame.lE.trans α∧ H.data.V=G.data.V∧ Injective G.data.m∧
      (∃ δ' : ℝ,0 < δ' ∧ δ' < 1/8∧ δ' < κ∧ G.data.kC δ' ∧ H.data.kC δ') ∧
      Q.oI ζ frame V frame' G.data.V∧
      jA F.vector (G.vector ∘ α) < ε∧
      jA h (H.vector ∘ α) < Qan (2*δ)+ε∧
      (∫ z, |G.density z-1| ∂xA) < ε:=by
  classical
  let e:=min (ε/16) (1/16)
  have he: 0 < e:=QbG (by positivity) (by norm_num)
  have he1: e < 1:=(QbD _ _).trans_lt (by norm_num)
  have heε: 16*e≤ ε:=by have:=Qbu (ε/16) (1/16); dsimp [e]; linarith
  obtain ⟨P,hPm,hPV,hPg,hPr,hPe⟩ :=wO F hr hδ hd hdl hud hsupp V hp hs hv he
  let P' : lB:= ⟨F.Index,F.finite,P,τ,hr.1,hPr⟩
  have hPi: Injective P'.data.m:=hPm ▸ F.injective
  have hφ: Qai (fun z=>(hp.lift z:Qaa)) :=
    AddCircle.measurable_mk'.comp (cD (by simpa only [Periodic.lift_coe] using hs.continuous)).measurable
  have hnorm:=F.gb hφ hflat
  have hPnorm: jA P'.vector 0 < 1+e:=by
    have ht:=bE P'.kJ F.kJ MemLp.zero
    rw [bU P'.vector F.vector,hnorm] at ht
    change jA F.vector P'.vector < e at hPe
    linarith
  have hpD: (∫ z, |P'.density z-1| ∂xA) < 3*e:=by
    have hdens:=F.nW P hPm hφ (by
      funext z
      obtain ⟨z,rfl⟩ :=Qef z
      exact congrArg (fun t: ℝ=>(t:Qaa)) (QcC hPV z).symm) hflat
    change (∫ z, |P'.density z-1| ∂xA) ≤
      (jA P'.vector 0+1)*jA F.vector P'.vector at hdens
    have hne: jA P'.vector 0+1 < 3:=by linarith
    have hbd:=Qaw hPe.le (by have:=QcR (sC P'.vector 0); dsimp [jA]; linarith: 0≤ jA P'.vector 0+1)
    exact hdens.trans hbd |>.trans_lt (mul_lt_mul_of_pos_right hne he)
  obtain ⟨c,hc0,hcr,H₀,hHV,hHg,hHe⟩ :=vT hh hrh hch hbh hδ hd V hp hs hv he
  obtain ⟨G,H,α,frame',hαc,hαm,hfr,hHV',hGi,hgood,hjet,hPF,hHH,hpd⟩ :=
    tT P' H₀ hPi hδ hPg hHg (hHV.trans hPV.symm)
      c hc0 hcr Q frame he hκ hζ
  refine ⟨G,H,α,frame',hαc,hαm,hfr,hHV',hGi,hgood,?_,?_,?_,?_⟩
  · simpa only [show P'.data.V=V from hPV] using hjet
  · exact ((bE F.kJ P'.kJ
      (fB (G.qC.comp hαc))).trans_lt
      (QcY hPe hPF)).trans_le (by linarith)
  · have ht:=bE (fB hh)
      (fB ((H₀.qC.add (mB (xC c))).add (mB (zC c))))
      (fB (H.qC.comp hαc))
    exact (ht.trans_lt (QcY hHe hHH)).trans_le (by linarith)
  · exact ((xP G.iF P'.iF (integrable_const _)).trans_lt
      (QcY hpd hpD)).trans_le (by linarith)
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
lemma zL (x y: ℝ) : dist (x:Qaa) (y:Qaa) ≤ dist x y:=by
  rw [Qcb,Qcb,← Qcf]
  exact QuotientAddGroup.norm_mk_le_norm
lemma bY (x y: Cover) : dist (aD x) (aD y) ≤ dist x y:=by
  change max (dist (x 0:Qaa) (y 0:Qaa))
    (max (dist (x 1:Qaa) (y 1:Qaa)) (dist (x 2:Qaa) (y 2:Qaa))) ≤ _
  exact max_le ((zL _ _).trans (dist_le_pi_dist x y 0))
    (max_le ((zL _ _).trans (dist_le_pi_dist x y 1))
      ((zL _ _).trans (dist_le_pi_dist x y 2)))
def vF (z: aA) : Cover:=
  ![uF 0 z.1,uF 0 z.2.1,uF 0 z.2.2]
lemma cY (z: aA) : aD (vF z)=z:=by
  change ((uF 0 z.1:Qaa),(uF 0 z.2.1:Qaa),(uF 0 z.2.2:Qaa))=z
  simp only [yY]
lemma ca (z: aA) : ‖vF z‖ ≤ 1:=by
  apply pi_norm_le_iff_of_nonneg zero_le_one |>.2
  intro i
  have h (w: Qaa) : ‖uF 0 w‖ ≤ 1:=by
    have hw:=((QdY 1 0) w).2
    change 0 < uF 0 w∧ uF 0 w≤ 0+1 at hw
    simpa only [Qar,QaB hw.1,QaY] using hw.2
  fin_cases i <;> exact h _
end PkT
end
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace PkT
def zE (N: ℕ) : Finset (ℤ × ℕ) :=
  (Qcw (-(N:ℤ)) N).product (Finset.range (N+1))
def eK (N: ℕ) : yC where
  size:=Qbd ↥(zE N)
  sign i:=((QcE ↥(zE N)).symm i).val.1
  order i:=((QcE ↥(zE N)).symm i).val.2
  domain _:=Metric.closedBall (0:Cover) (N+1)
  dc _:=isCompact_closedBall _ _
lemma dY {N: ℕ} {k: ℤ} {d: ℕ} :
    (k,d) ∈ zE N ↔ k.natAbs≤ N∧ d≤ N:=by
  simp only [zE,Finset.product_eq_sprod,Finset.mem_product,QcL,Finset.mem_range]
  omega
lemma oW {N: ℕ} {ε: ℝ} {F G: dB} {V W: ℝ→ ℝ} :
    (eK N).oI ε F V G W ↔
      ∀ k: ℤ,k.natAbs≤ N→ ∀ d: ℕ,d≤ N→ ∀ x: Cover, ‖x‖ ≤ (N:ℝ)+1 →
        dist (QaD ℝ d (G.mapLift W k) x)
          (QaD ℝ d (F.mapLift V k) x) ≤ ε:=by
  constructor
  · intro h k hk d hd x hx
    let j: ↥(zE N) := ⟨(k,d),dY.mpr ⟨hk,hd⟩⟩
    let P (q: ℤ × ℕ) : Prop:= ∀ y: Cover, ‖y‖ ≤ (N:ℝ)+1 →
      dist (QaD ℝ q.2 (G.mapLift W q.1) y)
        (QaD ℝ q.2 (F.mapLift V q.1) y) ≤ ε
    have hh: P (((QcE ↥(zE N)).symm
        ((QcE ↥(zE N)) j)).val) :=by
      intro y hy
      exact h _ y (by simpa only [eK,QcV,Qca] using hy)
    have he: ((QcE ↥(zE N)).symm
        ((QcE ↥(zE N)) j)).val= (k,d) :=
      congrArg Subtype.val ((QcE ↥(zE N)).symm_apply_apply j)
    exact (Eq.mp (congrArg P he) hh) x hx
  · intro h i x hx
    let j:=(QcE ↥(zE N)).symm i
    have hj:=dY.mp j.property
    exact h j.val.1 hj.1 j.val.2 hj.2 x
      (by simpa only [eK,QcV,Qca] using hx)
end PkT
end
end
end OAI
open MeasureTheory Function Set OAI.PkT
open scoped ContDiff ComplexConjugate
noncomputable section
namespace LocalPrep
def angle {V: ℝ→ ℝ} (p: Periodic V 1) (z: Qaa) : Qaa:=(p.lift z:Qaa)
private theorem graph (F: dB) {V: ℝ→ ℝ} (p: Periodic V 1) (k: ℤ) (x: Cover) :
 aD (F.mapLift V k x) = F.lE.symm (iC (angle p) k (F.lE (aD x))) :=by
  rw [dB.mapLift,QbT,QbT,F.oM]
  rw [← F.qN]
  congr 1
  change (((F.forward x 0+(k:ℝ)*V (F.forward x 1):ℝ):Qaa),
    (F.forward x 1:Qaa),(F.forward x 2:Qaa)) = _
  change (((F.forward x 0+(k:ℝ)*V (F.forward x 1):ℝ):Qaa),
    (F.forward x 1:Qaa),(F.forward x 2:Qaa)) =
    ((F.forward x 0:Qaa)+k • (V (F.forward x 1):Qaa),
      (F.forward x 1:Qaa),(F.forward x 2:Qaa))
  simp only [QbV,← QcM,Qdb]


theorem close {F G: dB} {V W: ℝ→ ℝ} (p: Periodic V 1) (q: Periodic W 1) {N: ℕ} {ε: ℝ}
 (hj: (eK N).oI ε F V G W) {k: ℤ} (hk: k.natAbs≤ N) (z: aA) :
 dist (G.lE.symm (iC (angle q) k (G.lE z))) (F.lE.symm (iC (angle p) k (F.lE z))) ≤ ε:=by
  have hx: ‖vF z‖ ≤ (N:ℝ)+1:=
    (ca z).trans (le_add_of_nonneg_left (QbC N))
  have hh:=oW.mp hj k hk 0 (Nat.zero_le _) (vF z) hx
  have h0 (F: Cover→ Cover) :
      (continuousMultilinearCurryFin0 ℝ Cover Cover) (QaD ℝ 0 F (vF z)) =
        F (vF z) :=by simp
  have hd:=(continuousMultilinearCurryFin0 ℝ Cover Cover).dist_map
    (QaD ℝ 0 (G.mapLift W k) (vF z))
    (QaD ℝ 0 (F.mapLift V k) (vF z))
  rw [h0,h0] at hd
  rw [← hd] at hh
  have he:=(bY _ _).trans hh
  simpa only [graph G q,graph F p,cY] using he
end LocalPrep
end
open OAI.PkT MeasureTheory Function Set
open scoped ContDiff ComplexConjugate
namespace PairCut
noncomputable section
theorem first: OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1.H1:=by
 classical
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1.H1]
 intro I fi m A s inj ⟨nz,inv,idx,amp⟩ d l u hd hd' hl hu hA V p hV hv hf h hr hc hb N e he
 let F: vC:= ⟨I,fi,m,inj,nz,A,fun i=>(hA i).1,fun i=>(hA i).2.1⟩
 obtain ⟨G,H,α,P,hα,hμ,hP,hHV,hGi,⟨a,ha,ha8,hae,hG,hH⟩,hjet,h₁,h₂,h₃⟩ :=xY F (τ:=s) ⟨inv,idx,amp⟩ hd hd' hl hu (fun i=>(hA i).2.2) V p hV hv hf h.continuous hr hc hb (eK N) dB.ident he he he
 have pp (J: lB) (hg: J.data.kC a) : ∃ l u r:ℝ,a<l∧l≤u∧u<1-a∧0<r∧(∀ x∈Icc (l-2*r) (u+2*r),0<Qad J.data.V x)∧∀ i,Qac (J.data.A i)∧Qab ℝ ∞ (fun x:ℝ×ℝ=>J.data.A i (x.1,x.2))∧(∀ a (x:ℝ),x∈Ioc 0 1→J.data.A i (x,a)=J.data.A₀ i a x)∧(∀ a,Qab ℝ 2 (J.data.A₀ i a))∧Qac (J.data.A₀ i).uncurry∧Qac (fun y:Qaa×ℝ=>Qad (J.data.A₀ i y.1) y.2)∧Qab ℝ ∞ (fun y:ℝ×ℝ=>J.data.A₀ i y.2 y.1)∧(∀ a,support (J.data.A₀ i a) ⊆ Ioc l u)∧∀ a x,J.data.A₀ (J.neg i) a x=conj (J.data.A₀ i a x) :=by
   let P:=J.data
   exact ⟨P.l,P.u,P.R,hg.2.1,P.lu,hg.2.2.1,P.oK,P.uC,fun i=>⟨P.aB i,P.pC i,fun a x hx=>P.tD i a x (by simpa [P,hg.1] using hx),P.two i,P.continuous_lift i,P.continuous_deriv i,P.iE i,P.fC i,J.qH.lift i⟩⟩
 refine ⟨G.data.V,G.data.periodic,a,α,G.vector,H.vector,G.density,ha,QbG hae ha8,G.data.pB,hG.2.2.2,?_,?_,hα,hμ,?_,?_,h₂,h₃⟩
 · refine ⟨G.Index,G.finite,G.data.m,G.data.A,G.neg,G.data.A₀,⟨G.data.nonzero,G.vY,G.qH.index,G.qH.oH⟩,pp G hG,?_,fun _=>⟨hGi,G.iF,G.density_nonneg,G.data.jJ⟩⟩
   funext x; simp [lB.vector,gA,oA]
 · refine ⟨H.Index,H.finite,H.data.m,H.data.A,H.neg,H.data.A₀,⟨H.data.nonzero,H.vY,H.qH.index,H.qH.oH⟩,hHV ▸ pp H hH,?_,by simp⟩
   funext x; simp [lB.vector,gA,oA]
 · intro k hk z
   simpa only [LocalPrep.angle,iC,hP,dB.ident,Equiv.refl_trans,Equiv.refl_symm,Equiv.refl_apply] using LocalPrep.close p G.data.periodic hjet hk z
 · simpa [jA,sC,vC.vector,F,gA,oA] using h₁
end
end PairCut
open OAI.PkT MeasureTheory Function Set
open scoped ContDiff ComplexConjugate
theorem OMA.solution : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1.H1 := PairCut.first

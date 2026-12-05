import OMAStatements.S_mo_267752
import Mathlib

/-!
# Anticoncentration for multilinear polynomials in independent standard Gaussians

First condition successively on the variables of a maximal monomial and center each
Gaussian interval. For optimality of the uniform exponent, use squarefree polynomials
converging in distribution to a Gaussian power and compute their second moments.

Original question: https://mathoverflow.net/q/267752 .
The dimension-free Carbery–Wright inequality (Theorem 8) gives the complementary
upper estimate. The squarefree approximation uses the classical Gaussian
multilinearization idea of Daniel Kane and of Ghazi, Kamath and Raghavendra.
This file formalizes the conditioning argument and the optimality construction.
-/

section

namespace FelixGauss

open MeasureTheory ProbabilityTheory Set

private theorem density_order {x y : ℝ} (h : x^2 ≤ y^2) :
    gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)

theorem gaussian_centered_Icc (s r : ℝ) (hr : 0 ≤ r) :
    gaussianReal 0 1 (Icc (s-r) (s+r)) ≤ gaussianReal 0 1 (Icc (-r) r) := by
  let f := gaussianPDFReal 0 1
  have hc : Continuous f := by unfold f gaussianPDFReal; fun_prop
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hc.intervalIntegrable _ _
  have ht (a b c : ℝ) : IntervalIntegrable (fun x => f (x+c)) volume a b :=
    (hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, gaussianReal_apply_eq_integral _ one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  change (∫ x in Icc (s-r) (s+r), f x) ≤ ∫ x in Icc (-r) r, f x
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show s-r ≤ s+r by linarith),
    ← intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
  have he := intervalIntegral.integral_interval_sub_interval_comm'
    (hi (s-r) (s+r)) (hi (-r) r) (hi (s-r) (-r))
  have hstrip : (∫ x in 0..s, f (x+r)) ≤ ∫ x in 0..s, f (x+ -r) := by
    rcases le_total 0 s with hs | hs
    · apply intervalIntegral.integral_mono_on hs (ht _ _ _) (ht _ _ _)
      intro x hx
      apply density_order
      nlinarith [mul_nonneg hr hx.1]
    · rw [intervalIntegral.integral_symm s 0, intervalIntegral.integral_symm s 0]
      apply neg_le_neg
      apply intervalIntegral.integral_mono_on hs (ht _ _ _) (ht _ _ _)
      intro x hx
      apply density_order
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hx.2]
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right] at hstrip
  simp only [zero_add, ← sub_eq_add_neg, zero_sub] at hstrip
  linarith

theorem affine_center (a b u : ℝ) (hu : 0 ≤ u) :
    gaussianReal 0 1 {x : ℝ | |a*x+b| ≤ u} ≤ gaussianReal 0 1 {x : ℝ | |a*x| ≤ u} := by
  by_cases ha : a = 0
  · subst a
    apply measure_mono
    intro x _
    simpa using hu
  have h : 0 < |a| := abs_pos.mpr ha
  have key (z : ℝ) : {x : ℝ | |a*x+z| ≤ u} = Icc (-z/a-u/|a|) (-z/a+u/|a|) := by
    ext x
    change |a*x+z| ≤ u ↔ _ ≤ x ∧ x ≤ _
    have hz : a*x+z = a*(x-(-z/a)) := by field_simp; ring
    rw [hz, abs_mul, ← le_div_iff₀' h, abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hzero : {x : ℝ | |a*x| ≤ u} = Icc (-(u/|a|)) (u/|a|) := by simpa using key 0
  rw [key, hzero]
  exact gaussian_centered_Icc _ _ (div_nonneg hu h.le)

end FelixGauss

end

section

open Set MeasureTheory ProbabilityTheory
open OMA.S_mo_267752
open scoped ENNReal

namespace FelixGaussian

private def retain {n : ℕ} (I : Finset (Fin n)) (c : Coeff n) : Coeff n :=
  fun J => if I ⊆ J then c J else 0

private def CenterBound :=
  ∀ (a b u : ℝ), 0 < u →
    gaussianReal 0 1 {s : ℝ | |a*s+b| ≤ u} ≤ gaussianReal 0 1 {s : ℝ | |a*s| ≤ u}

private theorem update_decomp {n : ℕ} (i : Fin n) (c : Coeff n) (x : Fin n → ℝ) :
    ∃ a b : ℝ, ∀ s : ℝ,
      value c (Function.update x i s) = a*s+b ∧
      value (retain {i} c) (Function.update x i s) = a*s := by
  let a := ∑ J : Finset (Fin n), if i ∈ J then c J * ∏ j ∈ J \ {i}, x j else 0
  let b := ∑ J : Finset (Fin n), if i ∈ J then 0 else c J * ∏ j ∈ J, x j
  refine ⟨a,b,fun s => ?_⟩
  constructor
  · simp only [value, a, b, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J _
    by_cases h : i ∈ J
    · rw [Finset.prod_update_of_mem h]; simp [h]; ring
    · rw [Finset.prod_update_of_notMem h]; simp [h]
  · simp only [value, a, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro J _
    by_cases h : i ∈ J
    · rw [Finset.prod_update_of_mem h]; simp [retain,h]; ring
    · simp [retain,h]

private theorem measurable_value {n : ℕ} (c : Coeff n) : Measurable (value c) := by
  unfold value
  fun_prop

private theorem one_step (hc : CenterBound) {n : ℕ} (i : Fin n) (c : Coeff n) (t u : ℝ)
    (hu : 0 < u) : smallBall (value c) t u ≤ smallBall (value (retain {i} c)) 0 u := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance
    let : IsProbabilityMeasure (gauss (n+1)) := by unfold gauss; infer_instance
    let μ := gaussianReal 0 1
    let T := {x | |value c x - t| ≤ u}
    let U := {x | |value (retain {i} c) x - 0| ≤ u}
    have hT : MeasurableSet T := measurableSet_le ((measurable_value c).sub_const t).abs measurable_const
    have hU : MeasurableSet U := measurableSet_le ((measurable_value _).sub_const 0).abs measurable_const
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
    have hm : MeasurePreserving e (μ.prod (gauss n)) (gauss (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm
    change ((gauss (n+1)) T).toReal ≤ ((gauss (n+1)) U).toReal
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← hm.measure_preimage hT.nullMeasurableSet, ← hm.measure_preimage hU.nullMeasurableSet,
      Measure.prod_apply_symm (e.measurable hT), Measure.prod_apply_symm (e.measurable hU)]
    apply lintegral_mono
    intro x
    obtain ⟨a,b,H⟩ := update_decomp i c (i.insertNth 0 x)
    have H' (s : ℝ) := H s
    simp only [Fin.update_insertNth] at H'
    change μ {s : ℝ | |value c (i.insertNth s x) - t| ≤ u} ≤
      μ {s : ℝ | |value (retain {i} c) (i.insertNth s x) - 0| ≤ u}
    simpa only [fun s => (H' s).1, fun s => (H' s).2, sub_zero, ← add_sub_assoc] using hc a (b-t) u hu

private lemma combined {n : ℕ} (I J : Finset (Fin n)) (c : Coeff n) :
    retain I (retain J c) = retain (I ∪ J) c := by
  funext L
  by_cases h : I ⊆ L <;> by_cases h' : J ⊆ L <;> simp [retain,Finset.union_subset_iff,h,h']

private theorem iter (hc : CenterBound) {n : ℕ} (J : Finset (Fin n)) (c : Coeff n) (t u : ℝ)
    (hu : 0 < u) : smallBall (value c) t u ≤
      smallBall (value (retain J c)) (if J = ∅ then t else 0) u := by
  induction J using Finset.induction_on with
  | empty => simp; rfl
  | @insert i J hi ih =>
    apply ih.trans
    rw [if_neg (Finset.insert_ne_empty _ _)]
    simpa only [combined, Finset.singleton_union] using one_step hc i (retain J c) (if J = ∅ then t else 0) u hu

theorem maximal_monomial_centering
    (hc : ∀ (a b u : ℝ), 0 < u →
      gaussianReal 0 1 {s : ℝ | |a*s+b| ≤ u} ≤ gaussianReal 0 1 {s : ℝ | |a*s| ≤ u})
    (n : ℕ) (c : Coeff n) (I : Finset (Fin n)) (hi : I.Nonempty)
    (hd : degreeLE c I.card) (t u : ℝ) (hu : 0 < u) :
    smallBall (value c) t u ≤ smallBall (fun x => c I * ∏ j ∈ I, x j) 0 u := by
  have eq : value (retain I c) = fun x => c I * ∏ j ∈ I, x j := by
    funext x
    unfold value
    rw [Finset.sum_eq_single I]
    · simp [retain]
    · intro J _ hji
      by_cases h : I ⊆ J
      · have hj : I.card < J.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hji⟩)
        simp [retain,h,hd J hj]
      · simp [retain,h]
    · simp
  simpa [hi.ne_empty, eq] using iter hc I c t u hu

end FelixGaussian

end

section

namespace FelixGauss

open MeasureTheory ProbabilityTheory OMA.S_mo_267752

private def factor {n : ℕ} (I J : Finset (Fin n)) (i : Fin n) (x : ℝ) : ℝ :=
  (if i ∈ I then x else 1) * (if i ∈ J then x else 1)

private theorem factor_prod {n : ℕ} (I J : Finset (Fin n)) (x : Fin n → ℝ) :
    (∏ i ∈ I, x i) * (∏ i ∈ J, x i) = ∏ i, factor I J i (x i) := by
  simp only [factor, Finset.prod_mul_distrib, Fintype.prod_ite_mem]

private theorem int_factor {n : ℕ} (I J : Finset (Fin n)) (i : Fin n) :
    Integrable (factor I J i) (gaussianReal 0 1) := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  have h2 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := h1.integrable (by norm_num)
  change Integrable (fun x => factor I J i x) _
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;>
    simp only [factor, hi, hj, if_true, if_false, one_mul, mul_one, ← sq]
  all_goals first | exact h1.integrable_sq | exact h2 | exact integrable_const _

private theorem mean_factor {n : ℕ} (I J : Finset (Fin n)) (i : Fin n) :
    (∫ x, factor I J i x ∂gaussianReal 0 1) = if (i ∈ I ↔ i ∈ J) then 1 else 0 := by
  have hs := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hs
  simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hs
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [factor, hi, hj, ← sq, hs]

private theorem mono_pair {n : ℕ} (I J : Finset (Fin n)) :
    Integrable (fun x : Fin n → ℝ => (∏ i ∈ I, x i)*(∏ i ∈ J, x i)) (gauss n) ∧
    (∫ x, (∏ i ∈ I, x i)*(∏ i ∈ J, x i) ∂gauss n) = if I = J then 1 else 0 := by
  simp only [factor_prod]
  refine ⟨Integrable.fintype_prod (int_factor I J), ?_⟩
  simp only [gauss, integral_fintype_prod_eq_prod, mean_factor]
  by_cases he : I = J
  · simp [he]
  · obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ I ↔ i ∈ J) := by
      by_contra! h
      exact he (Finset.ext h)
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem norm_sq_eq (n : ℕ) (c : Coeff n) :
    (∫ x, (value c x)^2 ∂gauss n) = ∑ I : Finset (Fin n), (c I)^2 := by
  let term (I J : Finset (Fin n)) (x : Fin n → ℝ) :=
    (c I * c J) * ((∏ i ∈ I, x i) * (∏ i ∈ J, x i))
  have it (I J : Finset (Fin n)) : Integrable (term I J) (gauss n) :=
    (mono_pair I J).1.const_mul _
  have mt (I J : Finset (Fin n)) : (∫ x, term I J x ∂gauss n) =
      if I = J then c I ^ 2 else 0 := by
    simp only [term, integral_const_mul, (mono_pair I J).2]
    split_ifs with h <;> simp_all [sq]
  have h (x : Fin n → ℝ) : value c x ^ 2 = ∑ I, ∑ J, term I J x := by
    simp only [value, sq, Finset.sum_mul, Finset.mul_sum, term]
    apply Finset.sum_congr rfl
    intro I _
    apply Finset.sum_congr rfl
    intro J _
    ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun I _ => integrable_finsetSum _ fun J _ => it I J)]
  simp_rw [integral_finsetSum _ (fun J _ => it _ J), mt]
  simp

end FelixGauss

end

section

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_267752
open scoped Topology BigOperators

namespace FelixGaussian

noncomputable def psData (d n : ℕ) (x : Fin n → ℝ) (i : Fin (d+1)) : ℝ :=
  if i.val = 0 then 0 else ∑ j : Fin n, (x j / Real.sqrt n) ^ i.val

private noncomputable abbrev world := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
private abbrev coord (j : ℕ) (x : ℕ → ℝ) := x j

private theorem coord_law (j : ℕ) : HasLaw (coord j) (gaussianReal 0 1) world :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) j).hasLaw

private theorem coord_ind : iIndepFun coord world :=
  iIndepFun_infinitePi (X := fun _ : ℕ => id) fun _ => measurable_id

private theorem coord_sq : ∫ x, (coord 0 x)^2 ∂world = 1 := by
  have he := (coord_law 0).integral_comp (f := fun x : ℝ => x^2) (by fun_prop)
  have hv := variance_eq_sub (IsGaussian.memLp_two_id (μ := gaussianReal 0 1))
  exact he.trans (by simpa [Pi.pow_apply] using hv.symm)

private theorem sums_law (r : ℕ) :
    ∀ᵐ x ∂world, Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, coord j x ^ r) / n)
      atTop (𝓝 (∫ x, (coord 0 x)^r ∂world)) := by
  have hi : Integrable (fun x : ℝ => x ^ r) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (r : ENNReal) (by simp)).integrable_norm_pow'
    exact h.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by simp)
  have hm := measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) 0
  apply strong_law_ae_real (fun j x => coord j x ^ r) ((hm.integrable_comp (g := fun x : ℝ => x^r) (by fun_prop)).mpr hi)
  · exact fun i j hij => (coord_ind.comp (fun _ (u : ℝ) => u^r) (by fun_prop)).indepFun hij
  · intro j
    exact ((coord_law j).identDistrib (coord_law 0)).comp (by fun_prop : Measurable fun u : ℝ => u^r)

private noncomputable def remData (d n : ℕ) (x : ℕ → ℝ) (i : Fin (d+1)) : ℝ :=
  if i.val ≤ 1 then 0 else ∑ j ∈ Finset.range n, (x j / Real.sqrt n) ^ i.val

private theorem rem_tendsto (d : ℕ) : ∀ᵐ x ∂world,
    Tendsto (fun n => remData d n x) atTop
      (𝓝 (fun i : Fin (d+1) => if i.val=2 then (1:ℝ) else 0)) := by
  filter_upwards [ae_all_iff.mpr sums_law] with x hx
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hlow : i.val ≤ 1
  · simp [remData,hlow,show i.val ≠ 2 by omega]
  by_cases heq : i.val = 2
  · have h := hx 2
    rw [coord_sq] at h
    simpa [remData, hlow, heq, div_pow, Real.sq_sqrt, ← Finset.sum_div] using h
  · obtain ⟨s,hs⟩ : ∃ s, i.val = s+1+2 := ⟨i.val-3,by omega⟩
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have h := (hx i.val).mul (hinv.pow (s+1))
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero] at h
    change Tendsto _ atTop (𝓝 (if i.val = 2 then (1:ℝ) else 0))
    rw [if_neg heq]
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [remData,if_neg hlow,div_pow,← Finset.sum_div, coord]
    rw [show Real.sqrt n ^ i.val = Real.sqrt n ^ (s+1) * n by
      rw [hs,pow_add,Real.sq_sqrt hp.le]]
    simp only [inv_pow]
    ring

private theorem all_gauss {n : ℕ} :
    HasLaw (fun (x : ℕ → ℝ) (j : Fin n) => x j.val) (gauss n) world :=
  iIndepFun.hasLaw_pi (fun j : Fin n => coord_law j.val) (coord_ind.precomp Fin.val_injective)

variable (d : ℕ) in
theorem psData_tendsto [∀ n, IsProbabilityMeasure (gauss n)] :
    TendstoInDistribution (fun n => psData d n) atTop
      (fun (z : ℝ) (i : Fin (d+1)) => if i.val=1 then z else if i.val=2 then 1 else 0)
      gauss (gaussianReal 0 1) := by
  let Y := fun (n : ℕ) (x : ℕ → ℝ) => (Real.sqrt n)⁻¹ * ∑ j ∈ Finset.range n, coord j x
  have hy : TendstoInDistribution Y atTop id (fun _ => world) (gaussianReal 0 1) := by
    apply tendstoInDistribution_inv_sqrt_mul_sum HasLaw.id _ _ coord_ind
      (fun j => (coord_law j).identDistrib (coord_law 0))
    · simpa using (coord_law 0).integral_comp (f := id) (by fun_prop)
    · exact coord_sq
  let L := fun p : ℝ × (Fin (d+1) → ℝ) => fun i : Fin (d+1) => if i.val=1 then p.1 else p.2 i
  have hm (n : ℕ) : Measurable (remData d n) := by
    apply measurable_pi_lambda
    intro i
    unfold remData
    split <;> fun_prop
  have hj := hy.continuous_comp_prodMk_of_tendstoInMeasure_const (g := L)
    (by apply continuous_pi; intro i; dsimp [L]; split <;> fun_prop)
    (tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) (rem_tendsto d))
    (fun n => (hm n).aemeasurable)
  have hp (n : ℕ) : Measurable (psData d n) := by
    apply measurable_pi_lambda
    intro i
    unfold psData
    split <;> fun_prop
  refine ⟨fun n => (hp n).aemeasurable, hj.aemeasurable_limit, ?_⟩
  apply hj.tendsto.congr
  intro n
  symm
  apply Subtype.ext
  change (gauss n).map (psData d n) = world.map _
  rw [← (all_gauss (n := n)).map_eq, Measure.map_map (hp n) (by fun_prop)]
  congr 1
  funext x i
  dsimp [L,Y, Function.comp_def]
  by_cases hi : i.val=1
  · simp [psData, hi, div_eq_inv_mul, Finset.mul_sum]
    exact Fin.sum_univ_eq_sum_range (fun j => (Real.sqrt n)⁻¹ * x j) n
  · by_cases hz : i.val = 0
    · simp [psData, remData, hz]
    · simp [psData, remData, hi, hz, show ¬i.val ≤ 1 by omega]
      exact Fin.sum_univ_eq_sum_range (fun j => (x j / Real.sqrt n)^i.val) n

end FelixGaussian

end

section

open Finset Polynomial
open OMA.S_mo_267752

namespace FelixGaussian

private noncomputable def momentElem (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (-1 : ℝ)^(k+2) / (k+1) *
      ∑ i : Fin (k+1), (-1 : ℝ)^i.val * momentElem p i.val * p (k+1-i.val)
termination_by k => k

private theorem momentElem_zero (p : ℕ → ℝ) : momentElem p 0 = 1 := by rw [momentElem]
private theorem momentElem_succ (p : ℕ → ℝ) (k : ℕ) :
    momentElem p (k+1) = (-1 : ℝ)^(k+2) / (k+1) *
      ∑ i : Fin (k+1), (-1 : ℝ)^i.val * momentElem p i.val * p (k+1-i.val) := by
  rw [momentElem]

private theorem momentElem_continuous {Y : Type} [TopologicalSpace Y] (p : Y → ℕ → ℝ)
    (hp : ∀ j, Continuous (fun y => p y j)) (k : ℕ) :
    Continuous (fun y => momentElem (p y) k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa only [momentElem_zero] using (continuous_const : Continuous (fun _ : Y => (1 : ℝ)))
    | succ k =>
      simp only [momentElem_succ]
      apply continuous_const.mul
      apply continuous_finsetSum
      intro i _
      exact (continuous_const.mul (ih _ i.isLt)).mul (hp _)

private def elementary {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard k, ∏ j ∈ I, x j

private theorem elementary_succ {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    elementary x (k+1) = (-1 : ℝ)^(k+2) / (k+1) *
      ∑ i : Fin (k+1), (-1 : ℝ)^i.val * elementary x i.val * ∑ j, x j^(k+1-i.val) := by
  classical
  have ht := congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ (k+1))
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, map_prod,
    MvPolynomial.esymm, MvPolynomial.psum, MvPolynomial.eval_X] at ht
  rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ] at ht
  simp only [lt_self_iff_false, if_false, add_zero] at ht
  rw [sum_congr rfl (fun i hi => if_pos (mem_range.mp hi)), ← Fin.sum_univ_eq_sum_range] at ht
  change ((k+1:ℕ) : ℝ) * elementary x (k+1) = (-1:ℝ)^((k+1)+1) * _ at ht
  push_cast at ht
  field_simp
  rw [mul_comm (elementary x (k+1))]
  exact ht

private theorem momentElem_eq {n : ℕ} (x : Fin n → ℝ) (d : ℕ)
    (p : ℕ → ℝ) (hp : ∀ j, 0 < j → j ≤ d → p j = ∑ i, x i^j) :
    ∀ k ≤ d, momentElem p k = elementary x k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp [momentElem_zero, elementary]
    | succ k =>
      rw [momentElem_succ, elementary_succ]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih _ i.isLt (by omega), hp _ (by have := i.isLt; omega) (by omega)]


private def limData (z : ℝ) (i : ℕ) : ℝ :=
  if i=1 then z else if i=2 then 1 else 0

private theorem moment_lim_two (z : ℝ) (k : ℕ) :
    momentElem (limData z) (k+2) =
      (momentElem (limData z) (k+1)*z - momentElem (limData z) k)/(k+2) := by
  rw [momentElem_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hz (i : Fin k) : limData z (k+1+1-i.val) = 0 := by
    have := i.isLt
    simp [limData, show k+1+1-i.val ≠ 1 by omega, show k+1+1-i.val ≠ 2 by omega]
  simp only [hz, mul_zero, sum_const_zero, zero_add]
  have h1 : k+1+1-(k+1)=1 := by omega
  have h2 : k+1+1-k=2 := by omega
  simp only [h1,h2,limData, OfNat.ofNat_ne_one, if_false, if_true, mul_one, Nat.cast_add,
    Nat.cast_one]
  have hs : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  field_simp
  simp only [pow_succ] at *
  nlinarith [hs, congrArg (fun p : ℝ => p * momentElem (limData z) k) hs,
    congrArg (fun p : ℝ => p * momentElem (limData z) (k+1) * z) hs]

private noncomputable def limPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k+2 => C ((k+2 : ℝ)⁻¹) * (limPoly (k+1) * X - limPoly k)

private theorem eval_limPoly (z : ℝ) (k : ℕ) :
    momentElem (limData z) k = (limPoly k).eval z := by
  induction k using Nat.twoStepInduction with
  | zero => simp [momentElem_zero,limPoly]
  | one => norm_num [momentElem_succ, momentElem_zero, limData, limPoly]
  | more k h1 h2 =>
    rw [moment_lim_two, h1, h2]
    simp [limPoly, div_eq_inv_mul]

private theorem deg_limPoly (k : ℕ) : (limPoly k).degree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [limPoly]
  | one => simp [limPoly]
  | more k ih ih' =>
    rw [limPoly, degree_C_mul (by positivity), degree_sub_eq_left_of_degree_lt]
    · rw [degree_mul, degree_X, ih']
      exact_mod_cast (show k+1+1=k+2 by omega)
    · simp only [degree_mul, degree_X, ih, ih']
      exact_mod_cast (show k < k+1+1 by omega)


private theorem weights (d : ℕ) : ∃ W : Fin (d+1) → ℝ,
    W (Fin.last d) ≠ 0 ∧ ∑ i : Fin (d+1), W i • limPoly i.val = (X : ℝ[X])^d := by
  classical
  let s : Polynomial.Sequence ℝ := ⟨limPoly,deg_limPoly⟩
  have hspan := s.span_degreeLT (m := d+1) (fun i _ => isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (s.ne_zero i)))
  have hr : Set.range (fun i : Fin (d+1) => limPoly i.val) = s '' Set.Iio (d+1) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have hmem : (X : ℝ[X])^d ∈ Submodule.span ℝ (Set.range (fun i : Fin (d+1) => limPoly i.val)) := by
    rw [hr,hspan,Polynomial.mem_degreeLT, degree_X_pow]
    exact_mod_cast Nat.lt_succ_self d
  obtain ⟨W,hW⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine ⟨W, ?_, hW⟩
  intro hzero
  have he := congrArg (fun p : ℝ[X] => p.coeff d) hW
  simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_X_pow, if_true] at he
  have hsum : (∑ i : Fin (d+1), W i * (limPoly i.val).coeff d) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hlast : i = Fin.last d
    · simp [hlast,hzero]
    · have hi : i.val < d := by
        have hne : i.val ≠ d := fun h => hlast (Fin.ext h)
        omega
      rw [coeff_eq_zero_of_degree_lt (by rw [deg_limPoly]; exact_mod_cast hi), mul_zero]
  linarith

private theorem momentElem_congr (p q : ℕ → ℝ) (d : ℕ) (hp : ∀ j ≤ d, p j = q j) :
    ∀ k ≤ d, momentElem p k = momentElem q k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp only [momentElem_zero]
    | succ k =>
      rw [momentElem_succ,momentElem_succ]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih _ i.isLt (by omega),hp _ (by omega)]

private def extend {d : ℕ} (q : Fin (d+1) → ℝ) (j : ℕ) : ℝ :=
  if h : j < d+1 then q ⟨j,h⟩ else 0

private theorem weighted_value (d n : ℕ) (W : Fin (d+1) → ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin (d+1), W i * elementary (fun j => x j / Real.sqrt n) i.val =
    value (fun I : Finset (Fin n) => extend W I.card / (Real.sqrt n)^I.card) x := by
  classical
  simp only [elementary, powersetCard_eq_filter, powerset_univ, sum_filter, mul_sum, value]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  by_cases h : I.card < d+1
  · rw [sum_eq_single (⟨I.card,h⟩ : Fin (d+1))]
    · simp [extend,h,prod_div_distrib,div_mul_eq_mul_div,mul_div_assoc]
    · intro j _ hj
      have hne : I.card ≠ j.val := fun hval => hj (Fin.ext hval.symm)
      simp [hne]
    · simp
  · have hzero (j : Fin (d+1)) : I.card ≠ j.val := fun e => h (e ▸ j.isLt)
    simp [hzero,extend,h]

theorem approx_weights (d : ℕ) : ∃ w : ℕ → ℝ, (∀ k, d < k → w k = 0) ∧ w d ≠ 0 ∧
    ∃ F : (Fin (d+1) → ℝ) → ℝ, Continuous F ∧
      (∀ (n : ℕ) (x : Fin n → ℝ),
        F (fun i => if i.val=0 then 0 else ∑ j, (x j / Real.sqrt n)^i.val) =
          value (fun I : Finset (Fin n) => w I.card / (Real.sqrt n)^I.card) x) ∧
      ∀ z : ℝ, F (fun i => if i.val=1 then z else if i.val=2 then 1 else 0) = z^d := by
  obtain ⟨W,hw,hrep⟩ := weights d
  refine ⟨extend W,fun k hk => by simp [extend,show ¬k<d+1 by omega], ?_,
    fun q => ∑ i : Fin (d+1), W i * momentElem (extend q) i.val, ?_, ?_, ?_⟩
  · rw [extend, dif_pos (Nat.lt_succ_self d)]
    exact hw
  · apply continuous_finsetSum
    intro i _
    apply continuous_const.mul
    apply momentElem_continuous
    intro j
    by_cases h : j < d+1
    · simpa [extend,h] using (continuous_apply (⟨j,h⟩ : Fin (d+1)) : Continuous _)
    · simp [extend,h,continuous_const]
  · intro n x
    rw [← weighted_value d n W x]
    apply sum_congr rfl
    intro i _
    congr 1
    apply momentElem_eq _ d _ _ _ (by omega)
    intro j hj hjd
    simp [extend,show j < d+1 by omega,hj.ne']
  · intro z
    have h (i : Fin (d+1)) :
        momentElem (extend (fun i : Fin (d+1) => if i.val=1 then z else if i.val=2 then 1 else 0)) i.val
          = (limPoly i.val).eval z := by
      rw [← eval_limPoly]
      apply momentElem_congr _ _ d _ _ (by omega)
      intro j hj
      simp [extend,limData,show j < d+1 by omega]
    simp only [h]
    have he := congrArg (Polynomial.eval z) hrep
    simpa only [eval_finsetSum,eval_smul,smul_eq_mul,eval_pow,eval_X] using he

theorem approx_degree {d n : ℕ} (hn : d ≤ n) (hnpos : 0<n) (w : ℕ → ℝ)
    (hw : ∀ k, d<k → w k=0) (hd : w d ≠ 0) :
    degreeExactly (fun I : Finset (Fin n) => w I.card/(Real.sqrt n)^I.card) d := by
  classical
  refine ⟨fun I hI => by simp [hw _ hI], ?_⟩
  let I := (univ : Finset (Fin d)).map (Fin.castLEEmb hn)
  have hI : I.card = d := by simp [I]
  refine ⟨I,hI,?_⟩
  change w I.card / (Real.sqrt n)^I.card ≠ 0
  rw [hI]
  exact div_ne_zero hd (pow_ne_zero _ (by positivity))

end FelixGaussian

end

section

open Filter Set MeasureTheory ProbabilityTheory OMA.S_mo_267752
open scoped Topology

namespace FelixGaussian

theorem moment_limit (d : ℕ) (w : ℕ → ℝ) (hw : ∀ k, d < k → w k = 0) (hd : w d ≠ 0) :
    ∃ H : ℝ, 0 < H ∧ Tendsto (fun n : ℕ =>
      ∫ x, (value (fun I : Finset (Fin n) => w I.card / (Real.sqrt n)^I.card) x)^2 ∂gauss n)
        atTop (𝓝 H) := by
  let H := ∑ k ∈ Finset.range (d+1), (w k)^2 / k.factorial
  have hpos : 0 < H := by
    apply Finset.sum_pos'
    · intro k _; positivity
    · exact ⟨d,Finset.mem_range.mpr (by omega),div_pos (sq_pos_of_ne_zero hd) (by positivity)⟩
  refine ⟨H,hpos,?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    field_simp
  have hchoose (k : ℕ) : Tendsto
      (fun n : ℕ => (n.choose k : ℝ) * (n : ℝ)⁻¹ ^ k * (w k)^2)
      atTop (𝓝 ((w k)^2 / k.factorial)) := by
    simpa [mul_comm,div_eq_mul_inv] using
      (tendsto_choose_mul_pow_atTop (p := fun n : ℕ => (n : ℝ)⁻¹) k hn).mul_const ((w k)^2)
  apply (tendsto_finsetSum (Finset.range (d+1)) fun k _ => hchoose k).congr'
  filter_upwards [eventually_ge_atTop d] with n hn'
  rw [FelixGauss.norm_sq_eq]
  have hb := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n)))
    (fun k => (w k / (Real.sqrt n)^k)^2)
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  rw [hb]
  let f := fun k : ℕ => (n.choose k : ℝ) * (w k / (Real.sqrt n)^k)^2
  trans ∑ k ∈ Finset.range (d+1), f k
  · apply Finset.sum_congr rfl
    intro k _
    dsimp [f]
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    have hk' : d < k := by simp [Finset.mem_range] at hk; omega
    simp [f,hw k hk']

end FelixGaussian

end

section

open Set Filter MeasureTheory ProbabilityTheory
open OMA.S_mo_267752
open scoped ENNReal Topology

namespace FelixGaussian

private noncomputable def m : ℝ := gaussianPDFReal 0 1 1

private theorem mpos : 0 < m := gaussianPDFReal_pos 0 1 1 one_ne_zero

private theorem interval_lower {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ENNReal.ofReal (m*x) ≤ gaussianReal 0 1 (Ioo 0 x) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have h1 (y : ℝ) (hy : y ∈ Ioo 0 x) : m ≤ gaussianPDFReal 0 1 y := by
    unfold m gaussianPDFReal
    have hy1 := hy.2.le.trans hx1
    gcongr
    norm_num
    linarith [hy.1]
  have H := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioo
    (s := Ioo 0 x) (c := m) (by simp [Real.volume_Ioo]) h1 (integrable_gaussianPDFReal 0 1).integrableOn
  simpa [measureReal_def, Real.volume_Ioo, hx.le] using H

private theorem choose_threshold (d : ℕ) (hd : 0 < d) (L β K δ : ℝ)
    (hL : 0 < L) (hβ : 1/(d:ℝ) < β) (_hK : 0 < K) (hδ : 0 < δ) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ L*x^d < δ ∧ K*(L*x^d)^β < m*x := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : 0 < (d:ℝ)*β-1 := by apply sub_pos.mpr; simpa [mul_comm] using (div_lt_iff₀ hd').mp hβ
  have hlim : Tendsto (fun x : ℝ => (K*L^β) * x^((d:ℝ)*β-1)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow he.ne'] using (Real.continuousAt_rpow_const 0 ((d:ℝ)*β-1) (Or.inr he.le)).tendsto.const_mul (K*L^β)
  have hlim' : Tendsto (fun x : ℝ => L*x^d) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hd.ne'] using (continuous_const.mul (continuous_id.pow d)).tendsto (0:ℝ) (f := fun x : ℝ => L * x^d)
  have hall : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < 1 ∧ L*x^d < δ ∧ (K*L^β)*x^((d:ℝ)*β-1) < m := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      (hlim'.eventually (gt_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds,
      (hlim.eventually (gt_mem_nhds mpos)).filter_mono nhdsWithin_le_nhds] with x h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨x,hx,hx1,hsmall,hpow⟩ := hall.exists
  refine ⟨x,hx,hx1,hsmall,?_⟩
  calc
    K*(L*x^d)^β = (K*L^β)*x^((d:ℝ)*β) := by rw [Real.mul_rpow hL.le (by positivity), ← Real.rpow_natCast_mul hx.le]; ring
    _ = ((K*L^β)*x^((d:ℝ)*β-1))*x := by rw [mul_assoc (K*L^β), ← Real.rpow_add_one hx.ne']; ring_nf
    _ < _ := mul_lt_mul_of_pos_right hpow hx

local instance gaussProb (n : ℕ) : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance


private lemma scaled_value {n : ℕ} (a : ℝ) (c : Coeff n) (x : Fin n → ℝ) :
    value (fun I => a*c I) x = a*value c x := by
  simp only [value, Finset.mul_sum, mul_assoc]

private lemma scaled_degree {n d : ℕ} {c : Coeff n} {a : ℝ} (hc : degreeExactly c d)
    (ha : a ≠ 0) : degreeExactly (fun I => a*c I) d := by
  obtain ⟨h, I, hI, hv⟩ := hc
  exact ⟨fun J hJ => by simp [h J hJ], I,hI,mul_ne_zero ha hv⟩

/-- Weak convergence of the raw polynomials and a strictly positive limiting second
moment suffice, even when the input dimensions vary. -/
theorem sharp_of_unnormalized (d : ℕ) (hd : 1 ≤ d) (N : ℕ → ℕ) (c : (i : ℕ) → Coeff (N i))
    (H : ℝ) (hH : 0 < H)
    (hn : ∀ᶠ i in atTop, degreeExactly (c i) d)
    (hsecond : Tendsto (fun i => ∫ x, (value (c i) x)^2 ∂gauss (N i)) atTop (𝓝 H))
    (hl : TendstoInDistribution (fun i => value (c i)) atTop (fun x : ℝ => x^d)
      (fun i => gauss (N i)) (gaussianReal 0 1))
    (β K δ : ℝ) (hβ : 1/(d:ℝ) < β) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : Coeff n) (u : ℝ), degreeExactly c d ∧
      (∫ x, (value c x)^2 ∂gauss n) = 1 ∧ 0 < u ∧ u < δ ∧ K*u^β < smallBall (value c) 0 u := by
  let L := (Real.sqrt (H / 2))⁻¹
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨x,hx,hx1,hδ',hsmall⟩ := choose_threshold d hd L β K δ hL hβ hK hδ
  let u := L*x^d
  have hu : 0 < u := by dsimp [u]; positivity
  let B := Ioo (-(x^d)) (x^d)
  have hmass : ENNReal.ofReal (K*u^β) < (gaussianReal 0 1).map (fun y : ℝ => y^d) B := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioo]
    apply ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hsmall).trans_le
    apply (interval_lower hx hx1.le).trans
    apply measure_mono
    intro y hy
    change -(x^d) < y^d ∧ y^d < x^d
    exact ⟨(neg_lt_zero.mpr (pow_pos hx d)).trans (pow_pos hy.1 _), pow_lt_pow_left₀ hy.2 hy.1.le (by omega)⟩
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl.tendsto (G := B) isOpen_Ioo
  have hfreq := eventually_lt_of_lt_liminf (hmass.trans_le hh)
  obtain ⟨i,⟨hi,hi'⟩,hE⟩ := ((hn.and hfreq).and (hsecond.eventually (lt_mem_nhds (half_lt_self hH)))).exists
  let E := ∫ x, (value (c i) x)^2 ∂gauss (N i)
  have hE' : H/2 < E := hE
  have he : 0 < E := (half_pos hH).trans hE'
  let a := (Real.sqrt E)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hal : a ≤ L := inv_anti₀ (Real.sqrt_pos.2 (half_pos hH)) (Real.sqrt_le_sqrt hE'.le)
  refine ⟨N i,fun J => a*c i J,u,scaled_degree hi ha.ne',?_,hu,hδ',?_⟩
  · simp_rw [scaled_value, mul_pow]
    rw [integral_const_mul]
    change ((Real.sqrt E)⁻¹)^2 * E = 1
    rw [inv_pow, Real.sq_sqrt he.le, inv_mul_cancel₀ he.ne']
  · have hme : Measurable (value (c i)) := by unfold value; fun_prop
    change ENNReal.ofReal (K*u^β) < (gauss (N i)).map (value (c i)) B at hi'
    rw [Measure.map_apply hme measurableSet_Ioo] at hi'
    have Hle : (value (c i)) ⁻¹' B ⊆ {z | |value (fun J => a*c i J) z - 0| ≤ u} := by
      intro z hz
      change |value (fun J => a*c i J) z - 0| ≤ L*x^d
      rw [sub_zero, scaled_value, abs_mul, abs_of_pos ha]
      exact mul_le_mul hal ((abs_lt.mpr hz).le) (abs_nonneg _) hL.le
    have hw := hi'.trans_le (measure_mono Hle)
    change K*u^β < ((gauss (N i)) _).toReal
    simpa [ENNReal.toReal_ofReal (show 0 ≤ K*u^β by positivity)] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hw

end FelixGaussian

end

section

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_267752 FelixGaussian
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_267752.main := by
  constructor
  · intro n c I hi _ hd t u hu
    exact maximal_monomial_centering (fun a b t ht => FelixGauss.affine_center a b t ht.le) n c I hi hd t u hu
  · intro d hd
    let prob (n : ℕ) : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance
    obtain ⟨w,hw,hw',F,hF,hraw,hlim⟩ := approx_weights d
    let c := fun (n : ℕ) (I : Finset (Fin n)) => w I.card / (Real.sqrt n)^I.card
    have hg : ∀ᶠ n in atTop, degreeExactly (c n) d := by
      filter_upwards [eventually_ge_atTop d] with n hn
      exact approx_degree hn (by omega) w hw hw'
    obtain ⟨H,hH,hsec⟩ := moment_limit d w hw hw'
    have hcomp := TendstoInDistribution.continuous_comp hF (psData_tendsto d)
    have hraw' (n : ℕ) (x : Fin n → ℝ) : F (psData d n x) = value (c n) x := hraw n x
    have hcomp' : TendstoInDistribution (fun n => value (c n)) atTop (fun z : ℝ => z^d)
        gauss (gaussianReal 0 1) := by
      simpa only [Function.comp_def, hraw',hlim] using hcomp
    exact sharp_of_unnormalized d hd id c H hH hg hsec hcomp'

end

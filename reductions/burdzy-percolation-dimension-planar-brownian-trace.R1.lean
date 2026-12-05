import OMAStatements.S_burdzy_percolation_dimension_planar_brownian_trace
import Mathlib

/-!
This reduction uses the finite-dimensional Brownian law and independent increments
on adjacent dyadic time intervals. A positive-measure rational-time event yielding
a sufficiently small-dimensional arc then occurs in at least one interval almost surely.
The path observation uses closure because continuous Brownian paths have compact traces.
-/
namespace OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1

open OMA.S_burdzy_percolation_dimension_planar_brownian_trace
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

private theorem dimension_of_projection {A : Set Plane} (hA : IsPreconnected A)
    {f : Plane → ℝ} (hf : LipschitzWith 1 f) {x y : Plane}
    (hx : x ∈ A) (hy : y ∈ A) (hne : f x ≠ f y) : 1 ≤ dimH A := by
  have hconn := (hA.image f hf.continuous.continuousOn).ordConnected
  have ha : min (f x) (f y) ∈ f '' A := by
    rcases le_total (f x) (f y) with h | h
    · rw [min_eq_left h]; exact mem_image_of_mem f hx
    · rw [min_eq_right h]; exact mem_image_of_mem f hy
  have hb : max (f x) (f y) ∈ f '' A := by
    rcases le_total (f x) (f y) with h | h
    · rw [max_eq_right h]; exact mem_image_of_mem f hy
    · rw [max_eq_left h]; exact mem_image_of_mem f hx
  have hlt : min (f x) (f y) < max (f x) (f y) := by
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h.le, h]
  have hdim : dimH (Ioo (min (f x) (f y)) (max (f x) (f y))) = 1 := by
    simpa only [isOpen_Ioo.interior_eq, Module.finrank_self, Nat.cast_one] using
      (Real.dimH_of_nonempty_interior (s := Ioo (min (f x) (f y)) (max (f x) (f y)))
       (by simpa only [isOpen_Ioo.interior_eq] using nonempty_Ioo.mpr hlt))
  rw [← hdim]
  exact (dimH_mono (Ioo_subset_Icc_self.trans (hconn.out ha hb))).trans (hf.dimH_image_le A)

private theorem percolationDim_lower (B : Set Plane) : 1 ≤ percolationDim B := by
  rw [percolationDim]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let u : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let v : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  have hu : u ≠ v := by
    intro h
    have := congrArg Subtype.val h
    norm_num [u, v] at this
  have hne : γ u ≠ γ v := fun h => hu (hγ.2.1 h)
  have hconn : IsPreconnected (range γ) := by
    have : IsPreconnected (univ : Set (Icc (0 : ℝ) 1)) :=
      (Subtype.connectedSpace (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))).toPreconnectedSpace.isPreconnected_univ
    simpa only [image_univ] using this.image γ hγ.1.continuousOn
  by_cases h : (γ u).1 = (γ v).1
  · exact dimension_of_projection hconn LipschitzWith.prod_snd (mem_range_self u) (mem_range_self v)
      (fun hs => hne (Prod.ext h hs))
  · exact dimension_of_projection hconn LipschitzWith.prod_fst (mem_range_self u) (mem_range_self v) h



private theorem arc_of_scaled_block {Ω : Type} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω)
    {a b : ℝ≥0} (hb : b ≠ 0) (hab : a + b ≤ 1)
    {d : ℝ≥0∞} (γ : Icc (0 : ℝ) 1 → Plane)
    (hγ : IsJordanArcIn
      (range fun t : Icc (0 : ℝ≥0) 1 =>
       (((√(b : ℝ))⁻¹ * (X (a + b*t) ω - X a ω)),
        ((√(b : ℝ))⁻¹ * (Y (a + b*t) ω - Y a ω)))) γ)
    (hd : dimH (range γ) ≤ d) : percolationDim (Trace X Y ω) ≤ d := by
  let c : ℝ := √(b : ℝ)
  have hc : c ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast pos_of_ne_zero hb))
  let F : Plane → Plane := fun p => c • p + (X a ω, Y a ω)
  let γ' := F ∘ γ
  have hF : LipschitzWith ‖c‖₊ F := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (c • x + _) (c • y + _) ≤ ‖c‖ * dist x y
    rw [dist_add_right]
    exact dist_smul_le c x y
  have hFi : Function.Injective F := by
    intro x y h
    exact (smul_right_injective Plane hc) (add_right_cancel h)
  have hrange : range γ' ⊆ Trace X Y ω := by
    rintro _ ⟨u, rfl⟩
    rcases hγ.2.2 (mem_range_self u) with ⟨t, ht⟩
    refine ⟨a + b*t, ⟨zero_le, ?_⟩, ?_⟩
    · exact (add_le_add_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.2.2 (zero_le : 0 ≤ b)) _).trans hab
    · change _ = F (γ u)
      rw [← ht]
      apply Prod.ext <;> dsimp [F, c] <;> rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] <;> ring
  have hγ' : IsJordanArcIn (Trace X Y ω) γ' :=
    ⟨hF.continuous.comp hγ.1, hFi.comp hγ.2.1, hrange⟩
  have hdim : dimH (range γ') ≤ dimH (range γ) := by
    rw [show range γ' = F '' range γ from range_comp F γ]
    exact hF.dimH_image_le _
  exact ((iInf_le_of_le γ' (iInf_le _ hγ')).trans hdim).trans hd



private theorem planar_gau {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P) :
    IsGaussianProcess (fun t ω => (X t ω, Y t ω)) P := by
  constructor
  intro I
  let f : (ℝ≥0 → ℝ) → (I → ℝ) := I.restrict
  have hf : Measurable f := measurable_pi_lambda _ (fun i => measurable_pi_apply (i : ℝ≥0))
  have hi := hXY.comp hf hf
  let L : ((I → ℝ) × (I → ℝ)) →L[ℝ] I → Plane :=
    .pi fun t => ((ContinuousLinearMap.proj t : (I → ℝ) →L[ℝ] ℝ).comp
                    (.fst ℝ (I → ℝ) (I → ℝ))).prod
                    ((ContinuousLinearMap.proj t : (I → ℝ) →L[ℝ] ℝ).comp
                    (.snd ℝ (I → ℝ) (I → ℝ)))
  exact (hi.hasGaussianLaw (hX.isGaussianProcess.hasGaussianLaw I)
    (hY.isGaussianProcess.hasGaussianLaw I)).map L

private theorem planar_disjoint_blocks {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    (a b : ℕ → ℝ≥0) (hab : ∀ i j : ℕ, i < j → a i + b i ≤ a j) :
    iIndepFun (fun i ω (t : Icc (0 : ℝ≥0) 1) =>
      (X (a i + b i * t) ω - X (a i) ω, Y (a i + b i * t) ω - Y (a i) ω)) P := by
  let T := Icc (0 : ℝ≥0) 1
  let f := fun (i : ℕ) (s : T) => a i + b i * (s : ℝ≥0)
  let pr : Bool → Plane →L[ℝ] ℝ := fun k =>
    if k then .snd ℝ ℝ ℝ else .fst ℝ ℝ ℝ
  let Z (i : ℕ) (s : T × Bool) (ω : Ω) :=
    pr s.2 ((X (f i s.1) ω, Y (f i s.1) ω) - (X (a i) ω, Y (a i) ω))
  have hZ (i : ℕ) (s : T) (ω : Ω) :
      Z i (s, false) ω = X (f i s) ω - X (a i) ω ∧
      Z i (s, true) ω = Y (f i s) ω - Y (a i) ω := by simp [Z, pr]
  have hZg : IsGaussianProcess (fun is : Σ _ : ℕ, T × Bool => Z is.1 is.2) P := by
    apply (planar_gau hX hY hXY).of_isGaussianProcess
    rintro ⟨i, s, k⟩
    have h₁ : f i s ∈ ({a i, f i s} : Finset ℝ≥0) := by simp
    have h₂ : a i ∈ ({a i, f i s} : Finset ℝ≥0) := by simp
    refine ⟨{a i, f i s}, (pr k).comp (.proj ⟨f i s, h₁⟩ - .proj ⟨a i, h₂⟩), ?_⟩
    intro ω
    rfl
  have hfst (i : ℕ) (s : T) : a i ≤ f i s := by dsimp [f]; exact le_add_right le_rfl
  have hlst (i : ℕ) (s : T) : f i s ≤ a i + b i := by
    dsimp [f]
    exact add_le_add_right (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left s.2.2 (zero_le : 0 ≤ b i)) _
  have hcross {U U' : ℝ≥0 → Ω → ℝ}
      (hU : IsBrownianReal U P) (hU' : IsBrownianReal U' P)
      (hi : IndepFun (fun ω t => U t ω) (fun ω t => U' t ω) P)
      (i j : ℕ) (s t : T) :
      cov[fun ω => U (f i s) ω - U (a i) ω, fun ω => U' (f j t) ω - U' (a j) ω; P] = 0 := by
    have h₁ : Measurable (fun w : ℝ≥0 → ℝ => w (f i s) - w (a i)) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h₂ : Measurable (fun w : ℝ≥0 → ℝ => w (f j t) - w (a j)) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (hi.comp h₁ h₂).covariance_eq_zero hU.isGaussianProcess.hasGaussianLaw_sub.memLp_two
      hU'.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  have hcov {U : ℝ≥0 → Ω → ℝ} (hU : IsBrownianReal U P)
      (i j : ℕ) (hij : i < j) (s t : T) :
      cov[fun ω => U (f i s) ω - U (a i) ω, fun ω => U (f j t) ω - U (a j) ω; P] = 0 := by
    have hle := (hlst i s).trans (hab i j hij)
    have hle' := hle.trans (hfst j t)
    rw [covariance_fun_sub_left, covariance_fun_sub_right, covariance_fun_sub_right,
      hU.covariance_eval, hU.covariance_eval, hU.covariance_eval, hU.covariance_eval,
      min_eq_left hle', min_eq_left hle,
      min_eq_left ((hfst i s).trans hle'), min_eq_left ((hfst i s).trans hle)]
    · ring
    all_goals first
      | exact (hU.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      | exact hU.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  have hc (i j : ℕ) (hij : i < j) (s t : T) (k l : Bool) : cov[Z i (s,k), Z j (t,l); P] = 0 := by
    cases k <;> cases l
    · simp only [Z, pr, Bool.false_eq_true, ↓reduceIte]
      exact hcov hX i j hij s t
    · simp only [Z, pr, Bool.false_eq_true, ↓reduceIte]
      exact hcross hX hY hXY i j s t
    · simp only [Z, pr, Bool.false_eq_true, ↓reduceIte]
      exact hcross hY hX hXY.symm i j s t
    · simp only [Z, pr, ↓reduceIte]
      exact hcov hY i j hij s t
  have hI : iIndepFun (fun i ω s => Z i s ω) P := by
    apply hZg.iIndepFun_of_covariance_eq_zero
    · intro i s
      exact hZg.aemeasurable ⟨i,s⟩
    · rintro i j hij ⟨s,k⟩ ⟨t,l⟩
      rcases lt_or_gt_of_ne hij with h | h
      · exact hc i j h s t k l
      · rw [covariance_comm]
        exact hc j i h t s l k
  let F := fun (v : T × Bool → ℝ) (t : T) => (v (t,false), v (t,true))
  have hF : Measurable F := by
    refine measurable_pi_lambda _ fun t => ?_
    exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have h := hI.comp (fun _ => F) (fun _ => hF)
  change iIndepFun (fun i ω t => (X (f i t) ω - X (a i) ω,
      Y (f i t) ω - Y (a i) ω)) P
  convert h using 1
  ext i ω t <;> simp [F, Z, pr]



private abbrev RationalTimes := Icc (0 : ℚ≥0) 1

private def evalTime (t : RationalTimes) : ℝ≥0 := (t.1 : ℝ≥0)

private theorem canonical_real_law {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P) :
    P.map (fun ω (t : RationalTimes) => X (evalTime t) ω) =
      P.map (fun ω (t : RationalTimes) => Y (evalTime t) ω) := by
  classical
  let J (I : Finset RationalTimes) := I.image evalTime
  let f (I : Finset RationalTimes) (w : J I → ℝ) (t : I) :=
    w ⟨evalTime t, Finset.mem_image_of_mem evalTime t.2⟩
  have hf (I : Finset RationalTimes) : Measurable (f I) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hlim (Z : ℝ≥0 → Ω → ℝ) (hZ : IsBrownianReal Z P) :
      IsProjectiveLimit (P.map fun ω (t : RationalTimes) => Z (evalTime t) ω)
        (fun I => (BrownianReal.projectiveFamily (J I)).map (f I)) := by
    intro I
    have ha : AEMeasurable (fun ω (t : RationalTimes) => Z (evalTime t) ω) P :=
      aemeasurable_pi_lambda _ (fun t => hZ.aemeasurable _)
    have hr : Measurable (I.restrict : (RationalTimes → ℝ) → (I → ℝ)) :=
      measurable_pi_lambda _ fun t => measurable_pi_apply (t : RationalTimes)
    rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable ha]
    rw [show I.restrict ∘ (fun ω (t : RationalTimes) => Z (evalTime t) ω) =
      f I ∘ (fun ω => (J I).restrict (Z · ω)) from rfl]
    rw [← AEMeasurable.map_map_of_aemeasurable (hf I).aemeasurable (hZ.hasLaw (J I)).aemeasurable,
      (hZ.hasLaw (J I)).map_eq]
  exact (hlim X hX).unique (hlim Y hY)

private theorem iid_affine_law {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {a b : ℝ≥0} (hb : b ≠ 0) :
    P.map (fun ω (t : RationalTimes) =>
       ((√(b : ℝ))⁻¹ * (X (a + b*evalTime t) ω - X a ω),
        (√(b : ℝ))⁻¹ * (Y (a + b*evalTime t) ω - Y a ω))) =
    P.map (fun ω (t : RationalTimes) => (X (evalTime t) ω, Y (evalTime t) ω)) := by
  let G (w : ℝ≥0 → ℝ) (t : ℝ≥0) := (√(b : ℝ))⁻¹ * (w (a+b*t) - w a)
  have hG : Measurable G := by
    refine measurable_pi_lambda _ fun t => ?_
    exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
  let R (w : ℝ≥0 → ℝ) (t : RationalTimes) := w (evalTime t)
  have hR : Measurable R := measurable_pi_lambda _ fun t => measurable_pi_apply _
  let Z := fun t ω => G (fun s => X s ω) t
  let W := fun t ω => G (fun s => Y s ω) t
  have hZ : IsBrownianReal Z P := (hX.shift a).smul hb
  have hW : IsBrownianReal W P := (hY.shift a).smul hb
  have hZW : IndepFun (fun ω t => Z (evalTime t) ω) (fun ω t => W (evalTime t) ω) P :=
    hXY.comp (hR.comp hG) (hR.comp hG)
  have hXY' : IndepFun (fun ω t => X (evalTime t) ω) (fun ω t => Y (evalTime t) ω) P :=
    hXY.comp hR hR
  have hMeas (U : ℝ≥0 → Ω → ℝ) (hU : IsBrownianReal U P) :
      AEMeasurable (fun ω (t : RationalTimes) => U (evalTime t) ω) P :=
    aemeasurable_pi_lambda _ (fun t => hU.aemeasurable _)
  have hEq : P.map (fun ω => (fun t => Z (evalTime t) ω, fun t => W (evalTime t) ω)) =
      P.map (fun ω => (fun t => X (evalTime t) ω, fun t => Y (evalTime t) ω)) := by
    rw [hZW.map_prod_eq_prod_map_map (hMeas Z hZ) (hMeas W hW),
      hXY'.map_prod_eq_prod_map_map (hMeas X hX) (hMeas Y hY),
      canonical_real_law hZ hX, canonical_real_law hW hY]
  let F (w : (RationalTimes → ℝ) × (RationalTimes → ℝ)) (t : RationalTimes) := (w.1 t, w.2 t)
  have hF : Measurable F := by
    refine measurable_pi_lambda _ fun t => ?_
    exact ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  change P.map (F ∘ fun ω => (fun t => Z (evalTime t) ω, fun t => W (evalTime t) ω)) =
    P.map (F ∘ fun ω => (fun t => X (evalTime t) ω, fun t => Y (evalTime t) ω))
  rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable ((hMeas Z hZ).prodMk (hMeas W hW)),
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable ((hMeas X hX).prodMk (hMeas Y hY)), hEq]



private theorem hits_independent_event {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (U : ℕ → Ω → E)
    (hUi : iIndepFun U P) (hUm : ∀ i, AEMeasurable (U i) P)
    {S : Set E} (hS : MeasurableSet S)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hprob : ∀ i, P (U i ⁻¹' S) = p) :
    ∀ᵐ ω ∂P, ∃ i, U i ω ∈ S := by
  let U' (i : ℕ) := (hUm i).mk (U i)
  have hUm' i : Measurable (U' i) := (hUm i).measurable_mk
  have hU' i : U i =ᵐ[P] U' i := (hUm i).ae_eq_mk
  let R i := U' i ⁻¹' S
  have hR i : MeasurableSet (R i) := (hUm' i) hS
  have hp' i : P (R i) = p := by
    calc
      _ = P (U i ⁻¹' S) := measure_congr ((hU' i).mono (fun ω h => by change (U' i ω ∈ S) = (U i ω ∈ S); rw [h]))
      _ = p := hprob i
  have hRi : iIndepSet R P := by
    apply (iIndepSet_iff_meas_biInter hR).2
    intro s
    apply (hUi.congr hU').meas_biInter
    intro i hi
    exact ⟨S, hS, rfl⟩
  have hsum : (∑' i, P (R i)) = ⊤ := by
    simp only [hp']
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp
  have hfull := measure_limsup_eq_one hR hRi hsum
  have hAE : ∀ᵐ ω ∂P, ω ∈ Filter.limsup R Filter.atTop := by
    apply (ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hR).nullMeasurableSet).2
    simpa only [measure_univ] using hfull
  filter_upwards [hAE, ae_all_iff.2 hU'] with ω hω hEq
  obtain ⟨i, hi⟩ := (Filter.mem_limsup_iff_frequently_mem.1 hω).exists
  exact ⟨i, by rw [hEq i]; exact hi⟩



private theorem upper_of_positive_arc_event {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    (d : ℝ≥0∞) (S : Set (RationalTimes → Plane)) (hS : MeasurableSet S)
    (hp : P ((fun ω t => (X (evalTime t) ω, Y (evalTime t) ω)) ⁻¹' S) ≠ 0)
    (hw : ∀ w ∈ S, ∃ γ : Icc (0 : ℝ) 1 → Plane,
      IsJordanArcIn (closure (range w)) γ ∧ dimH (range γ) ≤ d)
    (a b : ℕ → ℝ≥0) (hab : ∀ i j : ℕ, i < j → a i + b i ≤ a j)
    (hmax : ∀ i, a i + b i ≤ 1) (hb : ∀ i, b i ≠ 0) :
    ∀ᵐ ω ∂P, percolationDim (Trace X Y ω) ≤ d := by
  have htime (t : RationalTimes) : evalTime t ∈ Icc (0 : ℝ≥0) 1 := by
    refine ⟨zero_le, ?_⟩
    exact (NNRat.cast_le_one).2 t.2.2
  let Z (i : ℕ) (ω : Ω) (t : Icc (0 : ℝ≥0) 1) :=
    ((√(b i : ℝ))⁻¹ * (X (a i + b i*t) ω - X (a i) ω),
     (√(b i : ℝ))⁻¹ * (Y (a i + b i*t) ω - Y (a i) ω))
  let U (i : ℕ) (ω : Ω) (t : RationalTimes) := Z i ω ⟨evalTime t, htime t⟩
  let M (i : ℕ) (w : Icc (0 : ℝ≥0) 1 → Plane) (t : RationalTimes) :=
    ((√(b i : ℝ))⁻¹ * (w ⟨evalTime t, htime t⟩).1,
     (√(b i : ℝ))⁻¹ * (w ⟨evalTime t, htime t⟩).2)
  have hM (i : ℕ) : Measurable (M i) := by
    refine measurable_pi_lambda _ fun t => ?_
    exact (measurable_const.mul (measurable_fst.comp (measurable_pi_apply _))).prodMk
      (measurable_const.mul (measurable_snd.comp (measurable_pi_apply _)))
  have hUi : iIndepFun U P := (planar_disjoint_blocks hX hY hXY a b hab).comp M hM
  have hUm (i : ℕ) : AEMeasurable (U i) P := by
    refine aemeasurable_pi_lambda _ fun t => ?_
    exact (aemeasurable_const.mul ((hX.aemeasurable _).sub (hX.aemeasurable _))).prodMk
      (aemeasurable_const.mul ((hY.aemeasurable _).sub (hY.aemeasurable _)))
  have hbase : AEMeasurable (fun ω (t : RationalTimes) =>
      (X (evalTime t) ω, Y (evalTime t) ω)) P :=
    aemeasurable_pi_lambda _ fun t => (hX.aemeasurable _).prodMk (hY.aemeasurable _)
  have hprob (i : ℕ) : P (U i ⁻¹' S) = P ((fun ω t => (X (evalTime t) ω, Y (evalTime t) ω)) ⁻¹' S) := by
    rw [← Measure.map_apply_of_aemeasurable (hUm i) hS,
      ← Measure.map_apply_of_aemeasurable hbase hS]
    rw [show P.map (U i) = _ from iid_affine_law hX hY hXY (a := a i) (hb i)]
  filter_upwards [hits_independent_event U hUi hUm hS hp hprob, hX.cont, hY.cont] with ω hhit hx hy
  obtain ⟨i, hi⟩ := hhit
  obtain ⟨γ, hγ, hdim⟩ := hw (U i ω) hi
  have hcont : Continuous (Z i ω) := by
    dsimp [Z]
    fun_prop
  have hsubset : closure (range (U i ω)) ⊆ range (Z i ω) := by
    refine closure_minimal ?_ (isCompact_range hcont).isClosed
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨evalTime t, htime t⟩, rfl⟩
  exact arc_of_scaled_block X Y ω (hb i) (hmax i) γ
    ⟨hγ.1, hγ.2.1, hγ.2.2.trans hsubset⟩ hdim



private theorem percolationDim_eq_one_of_positive_arc_events {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    (hsmall : ∀ n : ℕ, ∃ S : Set (RationalTimes → Plane), MeasurableSet S ∧
      P ((fun ω t => (X (evalTime t) ω, Y (evalTime t) ω)) ⁻¹' S) ≠ 0 ∧
      ∀ w ∈ S, ∃ γ : Icc (0 : ℝ) 1 → Plane,
        IsJordanArcIn (closure (range w)) γ ∧ dimH (range γ) ≤ 1 + (1/2 : ℝ≥0∞)^n) :
    ∀ᵐ ω ∂P, percolationDim (Trace X Y ω) = 1 := by
  let b (i : ℕ) : ℝ≥0 := (1/2)^(i+1)
  let a (i : ℕ) : ℝ≥0 := ∑ j ∈ Finset.range i, b j
  have bpos (i : ℕ) : 0 < b i := by dsimp [b]; positivity
  have hb (i : ℕ) : b i = 2 * b (i+1) := by
    dsimp [b]
    rw [pow_succ (1/2 : ℝ≥0) (i+1)]
    ring
  have hsucc (i : ℕ) : a (i+1) = a i + b i := Finset.sum_range_succ _ _
  have ha : Monotone a := monotone_nat_of_le_succ fun i => by rw [hsucc]; exact le_add_right le_rfl
  have hsep (i j : ℕ) (h : i < j) : a i + b i ≤ a j := by
    rw [← hsucc]
    exact ha (by omega)
  have htotal (i : ℕ) : a i + 2 * b i = 1 := by
    induction i with
    | zero => norm_num [a,b]
    | succ i hi =>
      rw [hsucc, ← hb i, ← hi]
      ring
  have hmax (i : ℕ) : a i + b i ≤ 1 := by
    rw [← htotal i]
    gcongr
    exact le_mul_of_one_le_left (zero_le : 0 ≤ b i) (by norm_num)
  have hevents (n : ℕ) :
      ∀ᵐ ω ∂P, percolationDim (Trace X Y ω) ≤ 1 + (1/2 : ℝ≥0∞)^n := by
    obtain ⟨S, hS, hprob, hw⟩ := hsmall n
    exact upper_of_positive_arc_event hX hY hXY _ S hS hprob hw a b hsep hmax
      (fun i => ne_of_gt (bpos i))
  filter_upwards [ae_all_iff.2 hevents] with ω hω
  refine le_antisymm ?_ (percolationDim_lower _)
  have ht : Filter.Tendsto (fun n : ℕ => (1 + (1/2 : ℝ≥0∞)^n)) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (1/2 : ℝ≥0∞) < 1 by norm_num))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht hω



private def arcEvent (d : ℝ≥0∞) : Set (RationalTimes → Plane) :=
  {w | ∃ γ : Icc (0 : ℝ) 1 → Plane,
    IsJordanArcIn (closure (range w)) γ ∧ dimH (range γ) ≤ d}

/-- The rational-time small-arc event is measurable in the completion of
each probability law on its observation space. -/
def H1 : Prop :=
  ∀ (μ : Measure (RationalTimes → Plane)) [IsProbabilityMeasure μ] (n : ℕ),
    NullMeasurableSet (arcEvent (1 + (1/2 : ℝ≥0∞)^n)) μ

/-- At every prescribed threshold decreasing to one, the Brownian
rational-time observation law gives the small-arc event positive outer measure. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ n : ℕ, (P.map (fun ω (t : RationalTimes) => (X (evalTime t) ω, Y (evalTime t) ω)))
      (arcEvent (1 + (1/2 : ℝ≥0∞)^n)) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_percolation_dimension_planar_brownian_trace.main := by
  intro h1 h2 Ω _ P _ X Y hX hY hXY
  apply percolationDim_eq_one_of_positive_arc_events hX hY hXY
  intro n
  let F (ω : Ω) (t : RationalTimes) := (X (evalTime t) ω, Y (evalTime t) ω)
  have hF : AEMeasurable F P :=
    aemeasurable_pi_lambda _ fun t => (hX.aemeasurable _).prodMk (hY.aemeasurable _)
  let μ := P.map F
  let E := arcEvent (1 + (1/2 : ℝ≥0∞)^n)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hF
  have hE : NullMeasurableSet E μ := h1 μ n
  let S := (toMeasurable μ Eᶜ)ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hpos : μ E ≠ 0 := h2 Ω P X Y hX hY hXY n
  have heq : S =ᵐ[μ] E := hE.compl_toMeasurable_compl_ae_eq
  refine ⟨S, hS, ?_, ?_⟩
  · change P (F ⁻¹' S) ≠ 0
    rw [← Measure.map_apply_of_aemeasurable hF hS]
    change μ S ≠ 0
    rwa [measure_congr heq]
  · intro w hw
    have hmem : w ∈ E := by
      by_contra h
      exact hw (subset_toMeasurable μ Eᶜ h)
    exact hmem

end OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1

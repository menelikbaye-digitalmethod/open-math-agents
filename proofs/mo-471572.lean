import OMAStatements.S_mo_471572

/-!
Proof of `OMA.S_mo_471572.main` (MathOverflow 471572):
Every radial function in `H^1_0(B)` on the unit ball `B ⊆ ℝ^N` is the `H^1(B)`-limit of a
sequence of smooth compactly supported radial functions in `C^∞_{0,rad}(B)`.

Proof outline:
1. Equip `O(N) = Matrix.orthogonalGroup (Fin N) ℝ` with its compact topological group structure
   and normalized left-invariant Haar probability measure `μ`.
2. Show that for any `v ∈ C^∞_0(B)`, the Haar average `uAvg v x := ∫ g, v (act g⁻¹ x) ∂μ` lies
   in `C^∞_{0,rad}(B)` with `fderiv ℝ (uAvg v) x = ∫ g, (fderiv ℝ v (act g⁻¹ x)) ∘ (act g⁻¹) ∂μ`.
3. Deduce automatic `O(N)`-equivariance of the weak gradient `gradU` from `InH10Ball u gradU` and
   `IsAERadialOnBall u` via translation-invariance IBP and Lebesgue differentiation of bump
   convolutions (`ae_convolution_tendsto_right_of_locallyIntegrable`).
4. Apply Cauchy-Schwarz/Jensen on `(O(N), μ)` and Tonelli/Fubini together with `O(N)`-invariance
   of Lebesgue measure on `B` to prove `‖uAvg v_n - u‖_{L^2(B)} ≤ ‖v_n - u‖_{L^2(B)}` and
   `‖∇(uAvg v_n) - gradU‖_{L^2(B)} ≤ ‖∇v_n - gradU‖_{L^2(B)}`.
-/

namespace OMA.P_mo_471572

open MeasureTheory Filter Topology OMA.S_mo_471572
open scoped Convolution

abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

abbrev ON (N : ℕ) := Matrix.orthogonalGroup (Fin N) ℝ

/-! ### Section 1: Compact topological group `O(N)` and Haar probability measure -/

private lemma continuous_mat_entry {N : ℕ} (i j : Fin N) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) :=
  (continuous_apply j : Continuous fun r : Fin N → ℝ => r j).comp
    (continuous_apply i : Continuous fun A : Fin N → Fin N → ℝ => A i)

private lemma isClosed_orthogonalGroup (N : ℕ) :
    IsClosed (Matrix.orthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) := by
  have hEq : (Matrix.orthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) =
      {A : Matrix (Fin N) (Fin N) ℝ | A * A.transpose = 1} := by
    ext A
    exact Matrix.mem_orthogonalGroup_iff (Fin N) ℝ
  rw [hEq]
  have hcont : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A * A.transpose) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine continuous_finsetSum _ fun k _ => ?_
    exact (continuous_mat_entry i k).mul (continuous_mat_entry j k)
  exact isClosed_eq hcont continuous_const

private lemma isCompact_orthogonalGroup (N : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) := by
  have hsub : (Matrix.orthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) ⊆
      Set.pi Set.univ (fun _ : Fin N => Set.pi Set.univ (fun _ : Fin N => Set.Icc (-1 : ℝ) 1)) := by
    intro A hA i _ j _
    have hbd : |A i j| ≤ 1 := entry_norm_bound_of_unitary hA i j
    exact abs_le.mp hbd
  have hbox : IsCompact
      (Set.pi Set.univ (fun _ : Fin N => Set.pi Set.univ (fun _ : Fin N => Set.Icc (-1 : ℝ) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_orthogonalGroup N) hsub

private instance instCompactSpaceON (N : ℕ) : CompactSpace (ON N) :=
  isCompact_iff_compactSpace.mp (isCompact_orthogonalGroup N)

private instance instIsTopologicalGroupON (N : ℕ) : IsTopologicalGroup (ON N) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_mat_entry i k).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_mat_entry k j).comp (continuous_subtype_val.comp continuous_snd))
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun g : ON N => g.1.transpose i j)
    exact (continuous_mat_entry j i).comp continuous_subtype_val

private instance instSecondCountableTopologyON (N : ℕ) : SecondCountableTopology (ON N) := by
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℝ) :=
    show SecondCountableTopology (Fin N → Fin N → ℝ) from inferInstance
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private instance instMeasurableSpaceON (N : ℕ) : MeasurableSpace (ON N) := borel (ON N)

private instance instBorelSpaceON (N : ℕ) : BorelSpace (ON N) := ⟨rfl⟩

private noncomputable def actCLM {N : ℕ} (g : ON N) : Euc N →L[ℝ] Euc N :=
  Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) g.1

private lemma actCLM_norm {N : ℕ} (g : ON N) (x : Euc N) : ‖actCLM g x‖ = ‖x‖ := by
  have hsq : ‖actCLM g x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hadj : inner ℝ (actCLM g x) (actCLM g x) =
        inner ℝ x ((ContinuousLinearMap.adjoint (actCLM g)) (actCLM g x)) :=
      (ContinuousLinearMap.adjoint_inner_right (actCLM g) x (actCLM g x)).symm
    rw [hadj]
    have hcomp : ContinuousLinearMap.adjoint (actCLM g) ∘L actCLM g =
        ContinuousLinearMap.id ℝ (Euc N) := by
      change (star (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) g.1)) *
        (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) g.1) = 1
      rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem g.2, map_one]
    have hpt : (ContinuousLinearMap.adjoint (actCLM g)) (actCLM g x) = x := by
      have := congrArg (fun L : Euc N →L[ℝ] Euc N => L x) hcomp
      simpa using this
    rw [hpt]
  nlinarith [norm_nonneg (actCLM g x), norm_nonneg x]

private noncomputable def act {N : ℕ} (g : ON N) : Euc N ≃ₗᵢ[ℝ] Euc N where
  toFun := actCLM g
  invFun := actCLM g⁻¹
  map_add' := (actCLM g).map_add
  map_smul' := (actCLM g).map_smul
  left_inv x := by
    change (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (g⁻¹).1 *
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) g.1) x = x
    rw [← map_mul, show (g⁻¹).1 * g.1 = (g⁻¹ * g).1 from rfl, inv_mul_cancel,
      Submonoid.coe_one, map_one]
    rfl
  right_inv x := by
    change (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) g.1 *
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (g⁻¹).1) x = x
    rw [← map_mul, show g.1 * (g⁻¹).1 = (g * g⁻¹).1 from rfl, mul_inv_cancel,
      Submonoid.coe_one, map_one]
    rfl
  norm_map' := actCLM_norm g

private lemma act_toCLM {N : ℕ} (g : ON N) :
    (act g).toContinuousLinearMap = actCLM g := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

private lemma act_mul {N : ℕ} (g h : ON N) (x : Euc N) :
    act (g * h) x = act g (act h x) := by
  change Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (g.1 * h.1) x = _
  rw [map_mul]
  rfl

private lemma act_surj {N : ℕ} (T : Euc N ≃ₗᵢ[ℝ] Euc N) :
    ∃ g : ON N, ∀ x : Euc N, act g x = T x := by
  let A : Matrix (Fin N) (Fin N) ℝ :=
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).symm T.toContinuousLinearMap
  have hTA : Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A = T.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).apply_symm_apply _
  have hmem : A ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    apply (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (star A)) *
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A = 1
    rw [map_star, hTA]
    apply ContinuousLinearMap.ext
    intro x
    change ContinuousLinearMap.adjoint T.toContinuousLinearMap (T x) = x
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact T.inner_map_map y x
  refine ⟨⟨A, hmem⟩, fun x => ?_⟩
  change Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A x = T x
  rw [hTA]
  rfl

private lemma continuous_actCLM (N : ℕ) :
    Continuous (fun g : ON N => actCLM g) := by
  have hlin : Continuous (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) :
      Matrix (Fin N) (Fin N) ℝ → (Euc N →L[ℝ] Euc N)) :=
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact hlin.comp continuous_subtype_val

private lemma continuous_act_inv_apply (N : ℕ) :
    Continuous (fun p : ON N × Euc N => act p.1⁻¹ p.2) := by
  have h1 : Continuous (fun p : ON N × Euc N => (actCLM p.1⁻¹, p.2)) :=
    ((continuous_actCLM N).comp (continuous_inv.comp continuous_fst)).prodMk continuous_snd
  exact isBoundedBilinearMap_apply.continuous.comp h1

private noncomputable def haarON (N : ℕ) : Measure (ON N) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

private instance instIsProbabilityMeasureHaarON (N : ℕ) :
    IsProbabilityMeasure (haarON N) := by
  refine ⟨?_⟩
  exact Measure.haarMeasure_self

private instance instIsMulLeftInvariantHaarON (N : ℕ) :
    (haarON N).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure _

/-! ### Section 2: Smoothness and differentiation under compact Haar integrals -/

private lemma contDiff_integral_compact {G E : Type} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∀ (k : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (Φ : G → E → F),
      (∀ g, ContDiff ℝ k (Φ g)) →
      (∀ j ≤ k, Continuous (fun p : G × E => iteratedFDeriv ℝ j (Φ p.1) p.2)) →
      ContDiff ℝ k (fun x => ∫ g, Φ g x ∂μ) := by
  intro k
  induction k with
  | zero =>
    intro F _ _ _ Φ _ hcont
    rw [Nat.cast_zero, contDiff_zero]
    have hΦ : Continuous (fun p : G × E => Φ p.1 p.2) := by
      have h0 := hcont 0 (le_refl 0)
      have heq : (fun p : G × E => Φ p.1 p.2) =
          (fun p : G × E => iteratedFDeriv ℝ 0 (Φ p.1) p.2 Fin.elim0) := by
        funext p
        simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F Fin.elim0).continuous.comp h0
    rw [continuous_iff_continuousAt]
    intro x₀
    have hK : IsCompact ((Set.univ : Set G) ×ˢ Metric.closedBall x₀ 1) :=
      isCompact_univ.prod (isCompact_closedBall x₀ 1)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
    refine continuousAt_of_dominated
      (bound := fun _ : G => C)
      (Filter.Eventually.of_forall fun x => (hΦ.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ?_ (integrable_const C)
      (Filter.Eventually.of_forall fun g => (hΦ.comp (continuous_const.prodMk continuous_id)).continuousAt)
    filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
    exact Filter.Eventually.of_forall fun g => hC (g, x) ⟨Set.mem_univ g, hx⟩
  | succ k ih =>
    intro F _ _ _ Φ hΦ hcont
    have hdiff_and_fderiv : ∀ x₀ : E,
        HasFDerivAt (fun x => ∫ g, Φ g x ∂μ) (∫ g, fderiv ℝ (Φ g) x₀ ∂μ) x₀ := by
      intro x₀
      have hΦ0 : Continuous (fun p : G × E => Φ p.1 p.2) := by
        have h0 := hcont 0 (Nat.zero_le _)
        have heq : (fun p : G × E => Φ p.1 p.2) =
            (fun p : G × E => iteratedFDeriv ℝ 0 (Φ p.1) p.2 Fin.elim0) := by
          funext p
          simp [iteratedFDeriv_zero_apply]
        rw [heq]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F Fin.elim0).continuous.comp h0
      have hΦ1 : Continuous (fun p : G × E => fderiv ℝ (Φ p.1) p.2) := by
        have h1 := hcont 1 (Nat.succ_le_succ (Nat.zero_le k))
        have heq : (fun p : G × E => fderiv ℝ (Φ p.1) p.2) =
            (fun p : G × E => continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 (Φ p.1) p.2)) := by
          funext p
          ext v
          simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
        rw [heq]
        exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp h1
      have hK : IsCompact ((Set.univ : Set G) ×ˢ Metric.closedBall x₀ 1) :=
        isCompact_univ.prod (isCompact_closedBall x₀ 1)
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ1.continuousOn
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (s := Metric.closedBall x₀ 1)
        (Metric.closedBall_mem_nhds x₀ zero_lt_one)
        (Filter.Eventually.of_forall fun x => (hΦ0.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        ((hΦ0.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (hΦ1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g x hx => hC (g, x) ⟨Set.mem_univ g, hx⟩)
        (integrable_const C)
        (Filter.Eventually.of_forall fun g x _ =>
          ((hΦ g).differentiable (by simp)).differentiableAt.hasFDerivAt)
    have hdiff : Differentiable ℝ (fun x => ∫ g, Φ g x ∂μ) :=
      fun x => (hdiff_and_fderiv x).differentiableAt
    have hfderiv_eq : fderiv ℝ (fun x => ∫ g, Φ g x ∂μ) =
        fun x => ∫ g, fderiv ℝ (Φ g) x ∂μ := by
      funext x
      exact (hdiff_and_fderiv x).fderiv
    have hΨ_cd : ∀ g, ContDiff ℝ k (fun x => fderiv ℝ (Φ g) x) := fun g => by
      have hg := hΦ g
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv] at hg
      exact hg.2.2
    have hΨ_cont : ∀ j ≤ k,
        Continuous (fun p : G × E => iteratedFDeriv ℝ j (fun x => fderiv ℝ (Φ p.1) x) p.2) := by
      intro j hj
      have hj1 := hcont (j + 1) (Nat.succ_le_succ hj)
      have heq : (fun p : G × E => iteratedFDeriv ℝ j (fun x => fderiv ℝ (Φ p.1) x) p.2) =
          (fun p : G × E =>
            (continuousMultilinearCurryRightEquiv' ℝ j E F) (iteratedFDeriv ℝ (j + 1) (Φ p.1) p.2)) := by
        funext p
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          LinearIsometryEquiv.apply_symm_apply]
      rw [heq]
      exact (continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp hj1
    have hfderiv_cd : ContDiff ℝ k (fderiv ℝ (fun x => ∫ g, Φ g x ∂μ)) := by
      rw [hfderiv_eq]
      exact ih (E →L[ℝ] F) (fun g x => fderiv ℝ (Φ g) x) hΨ_cd hΨ_cont
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    exact ⟨hdiff, fun h => by simp at h, hfderiv_cd⟩

private lemma fderiv_integral_compact {G E : Type} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (Φ : G → E → ℝ) (hΦ : ∀ g, ContDiff ℝ 1 (Φ g))
    (h0 : Continuous (fun p : G × E => Φ p.1 p.2))
    (h1 : Continuous (fun p : G × E => fderiv ℝ (Φ p.1) p.2)) (x₀ : E) :
    fderiv ℝ (fun x => ∫ g, Φ g x ∂μ) x₀ = ∫ g, fderiv ℝ (Φ g) x₀ ∂μ := by
  have hK : IsCompact ((Set.univ : Set G) ×ˢ Metric.closedBall x₀ 1) :=
    isCompact_univ.prod (isCompact_closedBall x₀ 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h1.continuousOn
  have hd : HasFDerivAt (fun x => ∫ g, Φ g x ∂μ) (∫ g, fderiv ℝ (Φ g) x₀ ∂μ) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.closedBall x₀ 1)
      (Metric.closedBall_mem_nhds x₀ zero_lt_one)
      (Filter.Eventually.of_forall fun x => (h0.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ((h0.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (h1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g x hx => hC (g, x) ⟨Set.mem_univ g, hx⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun g x _ =>
        ((hΦ g).differentiable one_ne_zero).differentiableAt.hasFDerivAt)
  exact hd.fderiv

private noncomputable def uAvg {N : ℕ} (v : Euc N → ℝ) (x : Euc N) : ℝ :=
  ∫ g : ON N, v (act g⁻¹ x) ∂(haarON N)

private lemma isRadial_uAvg {N : ℕ} (v : Euc N → ℝ) : IsRadial (uAvg v) := by
  intro T x
  obtain ⟨h, hh⟩ := act_surj T
  simp only [uAvg, ← hh x]
  have hrew : (fun g : ON N => v (act g⁻¹ (act h x))) =
      fun g : ON N => v (act (h⁻¹ * g)⁻¹ x) := by
    funext g
    rw [← act_mul, mul_inv_rev, inv_inv]
  rw [hrew]
  exact integral_mul_left_eq_self (fun g : ON N => v (act g⁻¹ x)) h⁻¹

private lemma isSmoothCompactInBall_uAvg {N : ℕ} {v : Euc N → ℝ}
    (hv : IsSmoothCompactInBall v) : IsSmoothCompactInBall (uAvg v) := by
  rcases hv with ⟨hv_cd, hv_supp, hv_sub⟩
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) (uAvg v) := by
    rw [contDiff_infty]
    intro k
    refine contDiff_integral_compact (haarON N) k ℝ
      (fun (g : ON N) (x : Euc N) => v (act g⁻¹ x)) ?_ ?_
    · intro g
      exact (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (act g⁻¹).toContinuousLinearMap.contDiff
    · intro j _
      have heq : (fun p : ON N × Euc N =>
            iteratedFDeriv ℝ j (fun x => v (act p.1⁻¹ x)) p.2) =
          fun p : ON N × Euc N =>
            (iteratedFDeriv ℝ j v (act p.1⁻¹ p.2)).compContinuousLinearMap
              (fun _ : Fin j => actCLM p.1⁻¹) := by
        funext p
        exact (actCLM p.1⁻¹).iteratedFDeriv_comp_right
          hv_cd p.2 (i := j) (WithTop.coe_le_coe.mpr le_top)
      rw [heq]
      have h1 : Continuous (fun p : ON N × Euc N => iteratedFDeriv ℝ j v (act p.1⁻¹ p.2)) :=
        (hv_cd.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).comp
          (continuous_act_inv_apply N)
      have h2 : Continuous (fun p : ON N × Euc N => fun _ : Fin j => actCLM p.1⁻¹) :=
        continuous_pi fun _ => (continuous_actCLM N).comp (continuous_inv.comp continuous_fst)
      have hbil : Continuous (fun q : ContinuousMultilinearMap ℝ (fun _ : Fin j => Euc N) ℝ ×
            (Fin j → Euc N →L[ℝ] Euc N) => q.1.compContinuousLinearMap q.2) := by
        rw [continuous_iff_continuousAt]
        intro q
        exact (ContinuousMultilinearMap.hasStrictFDerivAt_compContinuousLinearMap q).continuousAt
      exact hbil.comp (h1.prodMk h2)
  have hu_tsupp : ∃ r : ℝ, r < 1 ∧ tsupport (uAvg v) ⊆ Metric.closedBall 0 r := by
    by_cases hne : (tsupport v).Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hv_supp.exists_isMaxOn hne continuous_norm.continuousOn
      refine ⟨‖x₀‖, ?_, ?_⟩
      · have hx₀_ball : x₀ ∈ Metric.ball (0 : Euc N) 1 := hv_sub hx₀_mem
        simpa [Metric.mem_ball, dist_zero_right] using hx₀_ball
      · refine closure_minimal ?_ Metric.isClosed_closedBall
        intro x hx
        by_contra hnot
        have hgt : ‖x₀‖ < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hnot
        have hzero : uAvg v x = 0 := by
          unfold uAvg
          have hall : ∀ g : ON N, v (act g⁻¹ x) = 0 := by
            intro g
            by_contra hvne
            have hmem : act g⁻¹ x ∈ tsupport v := subset_closure hvne
            have hle : ‖act g⁻¹ x‖ ≤ ‖x₀‖ := hx₀_max hmem
            rw [(act g⁻¹).norm_map] at hle
            linarith
          simp [hall]
        exact hx hzero
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, zero_lt_one, ?_⟩
      have hzero : uAvg v = 0 := by
        funext x
        unfold uAvg
        have hall : ∀ g : ON N, v (act g⁻¹ x) = 0 := by
          intro g
          by_contra hvne
          have hmem : act g⁻¹ x ∈ tsupport v := subset_closure hvne
          rw [hne] at hmem
          exact hmem
        simp [hall]
      simp [hzero]
  rcases hu_tsupp with ⟨r, hr, hsub⟩
  refine ⟨hu_cd, ?_, hsub.trans ?_⟩
  · exact (isCompact_closedBall (0 : Euc N) r).of_isClosed_subset isClosed_closure hsub
  · intro x hx
    simp only [unitBall, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hx ⊢
    linarith

private lemma fderiv_uAvg {N : ℕ} {v : Euc N → ℝ} (hv : IsSmoothCompactInBall v) (x : Euc N) :
    fderiv ℝ (uAvg v) x =
      ∫ g : ON N, (fderiv ℝ v (act g⁻¹ x)).comp (act g⁻¹).toContinuousLinearMap ∂(haarON N) := by
  have hv1 : ContDiff ℝ 1 v := hv.1.of_le (by simp)
  have hΦ : ∀ g : ON N, ContDiff ℝ 1 (fun y : Euc N => v (act g⁻¹ y)) := fun g =>
    hv1.comp (act g⁻¹).toContinuousLinearMap.contDiff
  have h0 : Continuous (fun p : ON N × Euc N => v (act p.1⁻¹ p.2)) :=
    hv1.continuous.comp (continuous_act_inv_apply N)
  have hfderiv_eq : ∀ (g : ON N) (y : Euc N),
      fderiv ℝ (fun z => v (act g⁻¹ z)) y =
        (fderiv ℝ v (act g⁻¹ y)).comp (act g⁻¹).toContinuousLinearMap := by
    intro g y
    have h1 : HasFDerivAt v (fderiv ℝ v (act g⁻¹ y)) (act g⁻¹ y) :=
      (hv1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun z => act g⁻¹ z) (act g⁻¹).toContinuousLinearMap y :=
      (act g⁻¹).toContinuousLinearMap.hasFDerivAt
    exact (h1.comp y h2).fderiv
  have h1 : Continuous (fun p : ON N × Euc N => fderiv ℝ (fun z => v (act p.1⁻¹ z)) p.2) := by
    have heq : (fun p : ON N × Euc N => fderiv ℝ (fun z => v (act p.1⁻¹ z)) p.2) =
        fun p : ON N × Euc N => (fderiv ℝ v (act p.1⁻¹ p.2)).comp (actCLM p.1⁻¹) := by
      funext p
      rw [hfderiv_eq, act_toCLM]
    rw [heq]
    have hc1 : Continuous (fun p : ON N × Euc N => fderiv ℝ v (act p.1⁻¹ p.2)) :=
      (hv1.continuous_fderiv one_ne_zero).comp (continuous_act_inv_apply N)
    have hc2 : Continuous (fun p : ON N × Euc N => actCLM p.1⁻¹) :=
      (continuous_actCLM N).comp (continuous_inv.comp continuous_fst)
    exact isBoundedBilinearMap_comp.continuous.comp (hc1.prodMk hc2)
  have hmain := fderiv_integral_compact (haarON N) (fun g y => v (act g⁻¹ y)) hΦ h0 h1 x
  change fderiv ℝ (fun y => ∫ g : ON N, v (act g⁻¹ y) ∂(haarON N)) x = _
  simpa only [hfderiv_eq] using hmain

/-! ### Section 3: Automatic O(N)-equivariance of weak gradient -/

private lemma isFiniteMeasure_unitBall (N : ℕ) :
    IsFiniteMeasure (volume.restrict (unitBall N)) :=
  ⟨by simpa [unitBall, Measure.restrict_apply_univ] using
    (measure_ball_lt_top (x := (0 : Euc N)) (r := 1))⟩

private lemma memLp_of_isSmoothCompactInBall {N : ℕ} {v : Euc N → ℝ}
    (hv : IsSmoothCompactInBall v) :
    MemLp v 2 (volume.restrict (unitBall N)) := by
  have : IsFiniteMeasure (volume.restrict (unitBall N)) := isFiniteMeasure_unitBall N
  obtain ⟨C, hC⟩ := hv.1.continuous.bounded_above_of_compact_support hv.2.1
  exact MemLp.of_bound hv.1.continuous.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma memLp_fderiv_of_isSmoothCompactInBall {N : ℕ} {v : Euc N → ℝ}
    (hv : IsSmoothCompactInBall v) :
    MemLp (fderiv ℝ v) 2 (volume.restrict (unitBall N)) := by
  have : IsFiniteMeasure (volume.restrict (unitBall N)) := isFiniteMeasure_unitBall N
  have hv1 : ContDiff ℝ 1 v := hv.1.of_le (by simp)
  have hcont : Continuous (fderiv ℝ v) := hv1.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hv.2.1.fderiv ℝ)
  exact MemLp.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma integral_fderiv_eq_zero_of_hasCompactSupport {N : ℕ} {h : Euc N → ℝ}
    (hcd : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (e : Euc N) :
    ∫ x : Euc N, fderiv ℝ h x e = 0 := by
  have hK : IsCompact (tsupport h) := hsupp
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : Euc N)
  let R : ℝ := max R0 0
  have hR : tsupport h ⊆ Metric.closedBall (0 : Euc N) R :=
    hR0.trans (Metric.closedBall_subset_closedBall (le_max_left R0 0))
  have hR_pos : 0 ≤ R := le_max_right R0 0
  let S : Set (Euc N) := Metric.closedBall 0 (R + ‖e‖ + 1)
  have hS_comp : IsCompact S := isCompact_closedBall _ _
  have hderiv_cont : Continuous (fun x : Euc N => fderiv ℝ h x e) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hcd.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hderiv_cont.continuousOn
  have hC0 : 0 ≤ C := by
    have h0S : (0 : Euc N) ∈ S := by
      simp only [S, Metric.mem_closedBall, dist_self]
      linarith [norm_nonneg e]
    exact (norm_nonneg _).trans (hC 0 h0S)
  let bound : Euc N → ℝ := S.indicator (fun _ => C)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hS_comp.measure_lt_top.ne).integrable_indicator hS_comp.measurableSet
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable (fun x : Euc N => h (x + t • e)) volume :=
    Filter.Eventually.of_forall fun t =>
      (hcd.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (fun x : Euc N => h (x + (0 : ℝ) • e)) volume := by
    simpa using hcd.continuous.integrable_of_hasCompactSupport hsupp
  have hF'_meas : AEStronglyMeasurable (fun x : Euc N => fderiv ℝ h (x + (0 : ℝ) • e) e) volume := by
    simpa using hderiv_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ Metric.closedBall (0 : ℝ) 1,
      ‖fderiv ℝ h (x + t • e) e‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x t ht => ?_
    have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    by_cases hxS : x ∈ S
    · simp only [bound, Set.indicator_of_mem hxS]
      by_cases hxt : x + t • e ∈ tsupport h
      · have hxtS : x + t • e ∈ S := by
          have h1 := hR hxt
          simp only [S, Metric.mem_closedBall, dist_zero_right] at h1 ⊢
          linarith [norm_nonneg e]
        exact hC (x + t • e) hxtS
      · have hev : h =ᶠ[𝓝 (x + t • e)] 0 := by
          have hopen : IsOpen (tsupport h)ᶜ := isClosed_closure.isOpen_compl
          filter_upwards [hopen.mem_nhds hxt] with y hy
          by_contra hne
          exact hy (subset_closure hne)
        have hfd0 : fderiv ℝ h (x + t • e) = 0 := by
          rw [hev.fderiv_eq]
          simp
        simp [hfd0, hC0]
    · simp only [bound, Set.indicator_of_notMem hxS]
      have hxt : x + t • e ∉ tsupport h := by
        intro hmem
        have h1 := hR hmem
        simp only [Metric.mem_closedBall, dist_zero_right] at h1
        have hxgt : R + ‖e‖ + 1 < ‖x‖ := by
          simpa [S, Metric.mem_closedBall, dist_zero_right] using hxS
        have htri : ‖x‖ ≤ ‖x + t • e‖ + ‖t • e‖ := by
          calc
            ‖x‖ = ‖(x + t • e) - t • e‖ := by abel_nf
            _ ≤ ‖x + t • e‖ + ‖t • e‖ := norm_sub_le _ _
        have hte : ‖t • e‖ ≤ ‖e‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [norm_nonneg e]
        linarith
      have hev : h =ᶠ[𝓝 (x + t • e)] 0 := by
        have hopen : IsOpen (tsupport h)ᶜ := isClosed_closure.isOpen_compl
        filter_upwards [hopen.mem_nhds hxt] with y hy
        by_contra hne
        exact hy (subset_closure hne)
      have hfd0 : fderiv ℝ h (x + t • e) = 0 := by
        rw [hev.fderiv_eq]
        simp
      simp [hfd0]
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.closedBall (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => h (x + s • e)) (fderiv ℝ h (x + t • e) e) t := by
    refine Filter.Eventually.of_forall fun x t _ => ?_
    have h1 : HasFDerivAt h (fderiv ℝ h (x + t • e)) (x + t • e) :=
      (hcd.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => x + s • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    exact h1.comp_hasDerivAt t h2
  have hd1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hconst : (fun t : ℝ => ∫ x : Euc N, h (x + t • e)) = fun _ => ∫ x : Euc N, h x := by
    funext t
    exact integral_add_right_eq_self h (t • e)
  have hd2 : HasDerivAt (fun t : ℝ => ∫ x : Euc N, h (x + t • e)) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 _
  have heq := hd1.unique hd2
  simpa using heq

private lemma ibp_ball {N : ℕ} {f φ : Euc N → ℝ}
    (hf : IsSmoothCompactInBall f) (hφ : IsSmoothCompactInBall φ) (e : Euc N) :
    ∫ x in unitBall N, fderiv ℝ f x e * φ x = - ∫ x in unitBall N, f x * fderiv ℝ φ x e := by
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hprod_cd : ContDiff ℝ 1 (fun x => f x * φ x) := hf1.mul hφ1
  have hprod_supp : HasCompactSupport (fun x => f x * φ x) := hf.2.1.mul_right
  have hzero := integral_fderiv_eq_zero_of_hasCompactSupport hprod_cd hprod_supp e
  have hprod_deriv : ∀ x : Euc N,
      fderiv ℝ (fun y => f y * φ y) x e = fderiv ℝ f x e * φ x + f x * fderiv ℝ φ x e := by
    intro x
    have hdf := (hf1.differentiable one_ne_zero x).hasFDerivAt
    have hdφ := (hφ1.differentiable one_ne_zero x).hasFDerivAt
    have hmul := hdf.mul hdφ
    change (fderiv ℝ (f * φ) x) e = _
    rw [hmul.fderiv]
    simp [mul_comm]
    ring
  have hf_int : Integrable (fun x => fderiv ℝ f x e * φ x) volume := by
    have hcont : Continuous (fun x => fderiv ℝ f x e * φ x) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hf1.continuous_fderiv one_ne_zero)).mul
        hφ1.continuous
    exact hcont.integrable_of_hasCompactSupport hφ.2.1.mul_left
  have hφ_int : Integrable (fun x => f x * fderiv ℝ φ x e) volume := by
    have hcont : Continuous (fun x => f x * fderiv ℝ φ x e) :=
      hf1.continuous.mul
        ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hφ1.continuous_fderiv one_ne_zero))
    exact hcont.integrable_of_hasCompactSupport hf.2.1.mul_right
  have hsum0 : (∫ x : Euc N, fderiv ℝ f x e * φ x) + (∫ x : Euc N, f x * fderiv ℝ φ x e) = 0 := by
    rw [← integral_add hf_int hφ_int]
    simpa only [hprod_deriv] using hzero
  have h1 : ∫ x in unitBall N, fderiv ℝ f x e * φ x = ∫ x : Euc N, fderiv ℝ f x e * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hxφ : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxφ
    simp [hφ0]
  have h2 : ∫ x in unitBall N, f x * fderiv ℝ φ x e = ∫ x : Euc N, f x * fderiv ℝ φ x e := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hxf : x ∉ tsupport f := fun hm => hx (hf.2.2 hm)
    have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hxf
    simp [hf0]
  rw [h1, h2]
  linarith

private lemma sq_integral_norm_le {α E : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : α → E}
    (hf1 : Integrable (fun x => ‖f x‖) μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    (∫ x, ‖f x‖ ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  by_cases hμ0 : μ.real Set.univ = 0
  · have hμ_zero : μ Set.univ = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hμ0
      exact hμ0.resolve_right (measure_ne_top μ Set.univ)
    have hμe : μ = 0 := Measure.measure_univ_eq_zero.mp hμ_zero
    simp [hμe]
  · have hμ_pos : 0 < μ.real Set.univ :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
    set c : ℝ := (∫ x, ‖f x‖ ∂μ) / μ.real Set.univ
    have hnonneg : 0 ≤ ∫ x, (‖f x‖ - c) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (‖f x‖ - c) ^ 2) =
        fun x => ‖f x‖ ^ 2 - 2 * c * ‖f x‖ + c ^ 2 := by
      funext x
      ring
    have hf2sub : Integrable (fun x => ‖f x‖ ^ 2 - 2 * c * ‖f x‖) μ :=
      hf2.sub (hf1.const_mul (2 * c))
    rw [hexp, integral_add hf2sub (integrable_const (c ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
      smul_eq_mul] at hnonneg
    have hcalc : (∫ x, ‖f x‖ ^ 2 ∂μ) - 2 * c * (∫ x, ‖f x‖ ∂μ) + μ.real Set.univ * c ^ 2 =
        (∫ x, ‖f x‖ ^ 2 ∂μ) - (∫ x, ‖f x‖ ∂μ) ^ 2 / μ.real Set.univ := by
      have h1 : μ.real Set.univ * c ^ 2 = (∫ x, ‖f x‖ ∂μ) ^ 2 / μ.real Set.univ := by
        simp only [c]
        field_simp [hμ0]
      have h2 : 2 * c * (∫ x, ‖f x‖ ∂μ) = 2 * ((∫ x, ‖f x‖ ∂μ) ^ 2 / μ.real Set.univ) := by
        simp only [c]
        ring
      linarith
    rw [hcalc] at hnonneg
    have hdiv : (∫ x, ‖f x‖ ∂μ) ^ 2 / μ.real Set.univ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by linarith
    exact (div_le_iff₀ hμ_pos).mp hdiv |>.trans_eq (mul_comm _ _)

private lemma sq_norm_integral_le_of_prob {α E : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
  have h2 := sq_integral_norm_le hf1.norm hf2
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h2
  calc
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ (∫ x, ‖f x‖ ∂μ) ^ 2 := by
      nlinarith [norm_nonneg (∫ x, f x ∂μ)]
    _ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := h2

private lemma tendsto_integral_mul_of_l2_tendsto {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g b : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hb_meas : AEStronglyMeasurable b μ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖b x‖ ≤ M)
    (hlim : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * b x ∂μ) atTop (𝓝 (∫ x, g x * b x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim_rhs : Tendsto (fun n =>
      M * Real.sqrt (μ.real Set.univ * ∫ x, ‖f n x - g x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => μ.real Set.univ * ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa using hlim.const_mul (μ.real Set.univ)
    have hsq : Tendsto (fun n => Real.sqrt (μ.real Set.univ * ∫ x, ‖f n x - g x‖ ^ 2 ∂μ))
        atTop (𝓝 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    simpa using hsq.const_mul M
  filter_upwards [hlim_rhs.eventually (Iio_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  have hdiff : MemLp (fun x => f n x - g x) 2 μ := (hf n).sub hg
  have hint_f : Integrable (fun x => f n x * b x) μ :=
    (((hf n).integrable one_le_two).bdd_mul hb_meas (Filter.Eventually.of_forall hM)).congr
      (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hint_g : Integrable (fun x => g x * b x) μ :=
    ((hg.integrable one_le_two).bdd_mul hb_meas (Filter.Eventually.of_forall hM)).congr
      (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hsub : (∫ x, f n x * b x ∂μ) - (∫ x, g x * b x ∂μ) = ∫ x, (f n x - g x) * b x ∂μ := by
    rw [← integral_sub hint_f hint_g]
    congr 1
    funext x
    ring
  rw [hsub]
  have hbd1 : |∫ x, (f n x - g x) * b x ∂μ| ≤ M * ∫ x, ‖f n x - g x‖ ∂μ := by
    calc
      |∫ x, (f n x - g x) * b x ∂μ|
        ≤ ∫ x, ‖(f n x - g x) * b x‖ ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x => (f n x - g x) * b x)
      _ ≤ ∫ x, M * ‖f n x - g x‖ ∂μ := by
          have hint_diff : Integrable (fun x => (f n x - g x) * b x) μ :=
            (hint_f.sub hint_g).congr (Filter.Eventually.of_forall fun x => by
              change f n x * b x - g x * b x = (f n x - g x) * b x
              ring)
          refine integral_mono hint_diff.norm ((hdiff.integrable one_le_two).norm.const_mul M)
            fun x => ?_
          rw [norm_mul]
          have := hM x
          nlinarith [norm_nonneg (f n x - g x), norm_nonneg (b x)]
      _ = M * ∫ x, ‖f n x - g x‖ ∂μ := integral_const_mul _ _
  have hcs := sq_integral_norm_le (hdiff.integrable one_le_two).norm hdiff.norm.integrable_sq
  have hsqrt : ∫ x, ‖f n x - g x‖ ∂μ ≤
      Real.sqrt (μ.real Set.univ * ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (integral_nonneg fun x => norm_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  have hbd2 : M * ∫ x, ‖f n x - g x‖ ∂μ ≤
      M * Real.sqrt (μ.real Set.univ * ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_left hsqrt hM0
  exact lt_of_le_of_lt (hbd1.trans hbd2) hn

private lemma ae_eq_zero_of_forall_integral_mul_eq_zero {N : ℕ} {f : Euc N → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitBall N)))
    (horth : ∀ φ : Euc N → ℝ, IsSmoothCompactInBall φ →
      ∫ x in unitBall N, f x * φ x = 0) :
    ∀ᵐ x ∂(volume.restrict (unitBall N)), f x = 0 := by
  have : IsFiniteMeasure (volume.restrict (unitBall N)) := isFiniteMeasure_unitBall N
  have hf_intOn : IntegrableOn f (unitBall N) volume := hf.integrable one_le_two
  let g : Euc N → ℝ := (unitBall N).indicator f
  have hg_int : Integrable g volume := hf_intOn.integrable_indicator Metric.isOpen_ball.measurableSet
  have hg_loc : LocallyIntegrable g volume := hg_int.locallyIntegrable
  let ψ : ℕ → ContDiffBump (0 : Euc N) := fun k =>
    { rIn := 1 / (2 * ((k : ℝ) + 2))
      rOut := 1 / ((k : ℝ) + 2)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]
        linarith }
  have hψ_tendsto : Tendsto (fun k => (ψ k).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ψ, one_div] using h1
  have hψ_ratio : ∀ᶠ k in atTop, (ψ k).rOut ≤ 2 * (ψ k).rIn := by
    refine Filter.Eventually.of_forall fun k => ?_
    simp only [ψ]
    have hne : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]
    linarith
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := ψ) (K := 2) hψ_tendsto hψ_ratio hg_loc
  rw [ae_restrict_iff' (show MeasurableSet (unitBall N) from Metric.isOpen_ball.measurableSet)]
  filter_upwards [hae] with x₀ hx₀_tendsto hx₀_ball
  have hx₀_lt : ‖x₀‖ < 1 := by simpa [unitBall, Metric.mem_ball, dist_zero_right] using hx₀_ball
  have hev_zero : ∀ᶠ k in atTop,
      ((ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀ = 0 := by
    have hlt : ∀ᶠ k in atTop, (ψ k).rOut < 1 - ‖x₀‖ :=
      hψ_tendsto.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hlt] with k hk
    let φ : Euc N → ℝ := fun y => (ψ k).normed volume (x₀ - y)
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
      (ψ k).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hφ_tsupp_sub : tsupport φ ⊆ Metric.closedBall x₀ (ψ k).rOut := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      have hmem : x₀ - y ∈ Function.support ((ψ k).normed volume) := hy
      rw [(ψ k).support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
      simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hmem.le
    have hφ_in_ball : tsupport φ ⊆ unitBall N := by
      intro y hy
      have h1 := hφ_tsupp_sub hy
      simp only [Metric.mem_closedBall, dist_eq_norm] at h1
      simp only [unitBall, Metric.mem_ball, dist_zero_right]
      calc
        ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ (ψ k).rOut + ‖x₀‖ := by linarith
        _ < 1 := by linarith
    have hφ_supp : HasCompactSupport φ :=
      (isCompact_closedBall x₀ (ψ k).rOut).of_isClosed_subset isClosed_closure hφ_tsupp_sub
    have hconv_eq : ((ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀ =
        ∫ y in unitBall N, f y * φ y := by
      rw [convolution_eq_swap]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, g]
      rw [← integral_indicator (show MeasurableSet (unitBall N) from Metric.isOpen_ball.measurableSet)]
      congr 1
      funext y
      by_cases hy : y ∈ unitBall N
      · simp [hy, φ, mul_comm]
      · simp [hy]
    rw [hconv_eq]
    exact horth φ ⟨hφ_cd, hφ_supp, hφ_in_ball⟩
  have hzero_lim : Tendsto
      (fun k => ((ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀)
      atTop (𝓝 0) := tendsto_const_nhds.congr' (hev_zero.mono fun k hk => hk.symm)
  have hg_eq : g x₀ = 0 := tendsto_nhds_unique hx₀_tendsto hzero_lim
  simpa [g, hx₀_ball] using hg_eq

private lemma measurePreserving_restrict_unitBall {N : ℕ} (g : Euc N ≃ₗᵢ[ℝ] Euc N) :
    MeasurePreserving g (volume.restrict (unitBall N)) (volume.restrict (unitBall N)) := by
  have hpre : g ⁻¹' unitBall N = unitBall N := by
    ext x
    simp [unitBall, Metric.mem_ball, dist_zero_right]
  have hmp : MeasurePreserving g volume volume := g.measurePreserving
  have hres := hmp.restrict_preimage (s := unitBall N) Metric.isOpen_ball.measurableSet
  simpa only [hpre] using hres

private lemma norm_comp_linearIsometryEquiv {N : ℕ} (L : Euc N →L[ℝ] ℝ)
    (g : Euc N ≃ₗᵢ[ℝ] Euc N) :
    ‖L.comp g.toContinuousLinearMap‖ = ‖L‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x => ?_
    simpa [g.norm_map] using L.le_opNorm (g x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have := (L.comp g.toContinuousLinearMap).le_opNorm (g.symm x)
    simpa [g.symm.norm_map] using this

private lemma isSmoothCompactInBall_comp_isom {N : ℕ} {v : Euc N → ℝ}
    (hv : IsSmoothCompactInBall v) (g : Euc N ≃ₗᵢ[ℝ] Euc N) :
    IsSmoothCompactInBall (fun x => v (g x)) := by
  rcases hv with ⟨hcd, hsupp, hsub⟩
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => v (g x)) :=
    hcd.comp g.toContinuousLinearMap.contDiff
  have hts : tsupport (fun x => v (g x)) = g ⁻¹' tsupport v := by
    change closure (g ⁻¹' Function.support v) = g ⁻¹' closure (Function.support v)
    exact (g.toHomeomorph.preimage_closure (Function.support v)).symm
  have hw_supp : HasCompactSupport (fun x => v (g x)) := by
    rw [HasCompactSupport, hts]
    exact g.toHomeomorph.isCompact_preimage.mpr hsupp
  have hw_sub : tsupport (fun x => v (g x)) ⊆ unitBall N := by
    rw [hts]
    intro x hx
    have hgx : g x ∈ unitBall N := hsub hx
    simpa [unitBall, Metric.mem_ball, dist_zero_right] using hgx
  exact ⟨hw_cd, hw_supp, hw_sub⟩

private lemma gradU_ae_equivariant {N : ℕ} {u : Euc N → ℝ}
    {gradU : Euc N → (Euc N →L[ℝ] ℝ)}
    (hu : InH10Ball u gradU) (hrad : IsAERadialOnBall u)
    (g : Euc N ≃ₗᵢ[ℝ] Euc N) :
    ∀ᵐ x ∂(volume.restrict (unitBall N)),
      (gradU (g x)).comp g.toContinuousLinearMap = gradU x := by
  rcases hu with ⟨hu_lp, hgrad_lp, v, hv_smooth, hv_u, hv_grad⟩
  have : IsFiniteMeasure (volume.restrict (unitBall N)) := isFiniteMeasure_unitBall N
  have hmp := measurePreserving_restrict_unitBall g
  have hemb := g.toMeasurableEquiv.measurableEmbedding
  let w : ℕ → Euc N → ℝ := fun n x => v n (g x)
  have hw_smooth : ∀ n, IsSmoothCompactInBall (w n) := fun n =>
    isSmoothCompactInBall_comp_isom (hv_smooth n) g
  have hw_fderiv : ∀ n x, fderiv ℝ (w n) x = (fderiv ℝ (v n) (g x)).comp g.toContinuousLinearMap := by
    intro n x
    have h1 : HasFDerivAt (v n) (fderiv ℝ (v n) (g x)) (g x) :=
      (((hv_smooth n).1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero (g x)).hasFDerivAt
    exact (h1.comp x g.toContinuousLinearMap.hasFDerivAt).fderiv
  have hw_u : Tendsto (fun n => ∫ x in unitBall N, ‖w n x - u x‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n => ∫ x in unitBall N, ‖w n x - u x‖ ^ 2) =
        fun n => ∫ y in unitBall N, ‖v n y - u y‖ ^ 2 := by
      funext n
      have h1 : ∫ x in unitBall N, ‖w n x - u x‖ ^ 2 =
          ∫ x in unitBall N, ‖v n (g x) - u (g x)‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hrad g] with x hx
        simp [w, hx]
      rw [h1]
      exact hmp.integral_comp hemb (fun y => ‖v n y - u y‖ ^ 2)
    rw [heq]
    exact hv_u
  let gradG : Euc N → (Euc N →L[ℝ] ℝ) := fun x => (gradU (g x)).comp g.toContinuousLinearMap
  have hw_grad : Tendsto (fun n => ∫ x in unitBall N, ‖fderiv ℝ (w n) x - gradG x‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n => ∫ x in unitBall N, ‖fderiv ℝ (w n) x - gradG x‖ ^ 2) =
        fun n => ∫ y in unitBall N, ‖fderiv ℝ (v n) y - gradU y‖ ^ 2 := by
      funext n
      have hpt : (fun x => ‖fderiv ℝ (w n) x - gradG x‖ ^ 2) =
          fun x => ‖fderiv ℝ (v n) (g x) - gradU (g x)‖ ^ 2 := by
        funext x
        rw [hw_fderiv]
        have hsub : (fderiv ℝ (v n) (g x)).comp g.toContinuousLinearMap - gradG x =
            (fderiv ℝ (v n) (g x) - gradU (g x)).comp g.toContinuousLinearMap := by
          ext y
          simp [gradG]
        rw [hsub, norm_comp_linearIsometryEquiv]
      rw [hpt]
      exact hmp.integral_comp hemb (fun y => ‖fderiv ℝ (v n) y - gradU y‖ ^ 2)
    rw [heq]
    exact hv_grad
  let D : Euc N → (Euc N →L[ℝ] ℝ) := fun x => gradG x - gradU x
  have hgradG_lp : MemLp gradG 2 (volume.restrict (unitBall N)) := by
    have hcomp_lp : MemLp (fun x => gradU (g x)) 2 (volume.restrict (unitBall N)) :=
      hgrad_lp.comp_measurePreserving hmp
    let hright : (Euc N →L[ℝ] ℝ) →L[ℝ] (Euc N →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) ℝ).flip g.toContinuousLinearMap
    simpa only [gradG, Function.comp_def, hright, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply] using hright.comp_memLp' hcomp_lp
  have hD_lp : MemLp D 2 (volume.restrict (unitBall N)) := hgradG_lp.sub hgrad_lp
  let z : ℕ → Euc N → ℝ := fun n x => w n x - v n x
  have hz_smooth : ∀ n, IsSmoothCompactInBall (z n) := by
    intro n
    refine ⟨(hw_smooth n).1.sub (hv_smooth n).1, (hw_smooth n).2.1.sub (hv_smooth n).2.1, ?_⟩
    exact (tsupport_sub (w n) (v n)).trans (Set.union_subset (hw_smooth n).2.2 (hv_smooth n).2.2)
  have hz_fderiv : ∀ n x, fderiv ℝ (z n) x = fderiv ℝ (w n) x - fderiv ℝ (v n) x := by
    intro n x
    have h1 := (((hw_smooth n).1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x).hasFDerivAt
    have h2 := (((hv_smooth n).1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x).hasFDerivAt
    exact (h1.sub h2).fderiv
  have hz_zero : Tendsto (fun n => ∫ x in unitBall N, ‖z n x‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun n => 2 * (∫ x in unitBall N, ‖w n x - u x‖ ^ 2) +
        2 * (∫ x in unitBall N, ‖v n x - u x‖ ^ 2))
      (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) ?_
    · have hint1 : Integrable (fun x => ‖w n x - u x‖ ^ 2) (volume.restrict (unitBall N)) :=
        ((memLp_of_isSmoothCompactInBall (hw_smooth n)).sub hu_lp).norm.integrable_sq
      have hint2 : Integrable (fun x => ‖v n x - u x‖ ^ 2) (volume.restrict (unitBall N)) :=
        ((memLp_of_isSmoothCompactInBall (hv_smooth n)).sub hu_lp).norm.integrable_sq
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint1.const_mul 2) (hint2.const_mul 2)]
      refine integral_mono (memLp_of_isSmoothCompactInBall (hz_smooth n)).norm.integrable_sq
        ((hint1.const_mul 2).add (hint2.const_mul 2)) fun x => ?_
      have htri : ‖z n x‖ ≤ ‖w n x - u x‖ + ‖v n x - u x‖ := by
        calc
          ‖w n x - v n x‖ = ‖(w n x - u x) - (v n x - u x)‖ := by ring_nf
          _ ≤ ‖w n x - u x‖ + ‖v n x - u x‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (z n x), norm_nonneg (w n x - u x), norm_nonneg (v n x - u x),
        sq_nonneg (‖w n x - u x‖ - ‖v n x - u x‖)]
    · simpa using (hw_u.const_mul 2).add (hv_u.const_mul 2)
  have hfz_D : Tendsto (fun n => ∫ x in unitBall N, ‖fderiv ℝ (z n) x - D x‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun n => 2 * (∫ x in unitBall N, ‖fderiv ℝ (w n) x - gradG x‖ ^ 2) +
        2 * (∫ x in unitBall N, ‖fderiv ℝ (v n) x - gradU x‖ ^ 2))
      (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) ?_
    · have hint1 : Integrable (fun x => ‖fderiv ℝ (w n) x - gradG x‖ ^ 2) (volume.restrict (unitBall N)) :=
        ((memLp_fderiv_of_isSmoothCompactInBall (hw_smooth n)).sub hgradG_lp).norm.integrable_sq
      have hint2 : Integrable (fun x => ‖fderiv ℝ (v n) x - gradU x‖ ^ 2) (volume.restrict (unitBall N)) :=
        ((memLp_fderiv_of_isSmoothCompactInBall (hv_smooth n)).sub hgrad_lp).norm.integrable_sq
      have hintz : Integrable (fun x => ‖fderiv ℝ (z n) x - D x‖ ^ 2) (volume.restrict (unitBall N)) :=
        ((memLp_fderiv_of_isSmoothCompactInBall (hz_smooth n)).sub hD_lp).norm.integrable_sq
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint1.const_mul 2) (hint2.const_mul 2)]
      refine integral_mono hintz ((hint1.const_mul 2).add (hint2.const_mul 2)) fun x => ?_
      have htri : ‖fderiv ℝ (z n) x - D x‖ ≤
          ‖fderiv ℝ (w n) x - gradG x‖ + ‖fderiv ℝ (v n) x - gradU x‖ := by
        have hsub : fderiv ℝ (z n) x - D x =
            (fderiv ℝ (w n) x - gradG x) - (fderiv ℝ (v n) x - gradU x) := by
          rw [hz_fderiv]
          simp [D]
          abel
        rw [hsub]
        exact norm_sub_le _ _
      nlinarith [norm_nonneg (fderiv ℝ (z n) x - D x), norm_nonneg (fderiv ℝ (w n) x - gradG x),
        norm_nonneg (fderiv ℝ (v n) x - gradU x),
        sq_nonneg (‖fderiv ℝ (w n) x - gradG x‖ - ‖fderiv ℝ (v n) x - gradU x‖)]
    · simpa using (hw_grad.const_mul 2).add (hv_grad.const_mul 2)
  have hD_coord : ∀ i : Fin N,
      ∀ᵐ x ∂(volume.restrict (unitBall N)), D x (EuclideanSpace.single i 1) = 0 := by
    intro i
    let e : Euc N := EuclideanSpace.single i 1
    have hDe_lp : MemLp (fun x => D x e) 2 (volume.restrict (unitBall N)) :=
      (ContinuousLinearMap.apply ℝ ℝ e).comp_memLp' hD_lp
    have hfze_lim : Tendsto (fun n => ∫ x in unitBall N, ‖fderiv ℝ (z n) x e - D x e‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_)
        (by simpa using hfz_D.const_mul (‖e‖ ^ 2))
      have hintL : Integrable (fun x => ‖fderiv ℝ (z n) x e - D x e‖ ^ 2) (volume.restrict (unitBall N)) :=
        (((ContinuousLinearMap.apply ℝ ℝ e).comp_memLp'
          (memLp_fderiv_of_isSmoothCompactInBall (hz_smooth n))).sub hDe_lp).norm.integrable_sq
      have hintR : Integrable (fun x => ‖fderiv ℝ (z n) x - D x‖ ^ 2) (volume.restrict (unitBall N)) :=
        ((memLp_fderiv_of_isSmoothCompactInBall (hz_smooth n)).sub hD_lp).norm.integrable_sq
      rw [← integral_const_mul]
      refine integral_mono hintL (hintR.const_mul (‖e‖ ^ 2)) fun x => ?_
      have h1 : ‖fderiv ℝ (z n) x e - D x e‖ ≤ ‖fderiv ℝ (z n) x - D x‖ * ‖e‖ := by
        simpa using (fderiv ℝ (z n) x - D x).le_opNorm e
      have h2 : ‖fderiv ℝ (z n) x e - D x e‖ ^ 2 ≤ (‖fderiv ℝ (z n) x - D x‖ * ‖e‖) ^ 2 := by
        nlinarith [norm_nonneg (fderiv ℝ (z n) x e - D x e), norm_nonneg (fderiv ℝ (z n) x - D x),
          norm_nonneg e]
      linarith [show (‖fderiv ℝ (z n) x - D x‖ * ‖e‖) ^ 2 =
        ‖e‖ ^ 2 * ‖fderiv ℝ (z n) x - D x‖ ^ 2 by ring]
    refine ae_eq_zero_of_forall_integral_mul_eq_zero hDe_lp fun φ hφ => ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
    obtain ⟨Mφ, hMφ⟩ := hφ1.continuous.bounded_above_of_compact_support hφ.2.1
    obtain ⟨Mdφ, hMdφ⟩ :=
      ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hφ1.continuous_fderiv one_ne_zero)).bounded_above_of_compact_support
        (hφ.2.1.fderiv_apply ℝ e)
    have hL : Tendsto (fun n => ∫ x in unitBall N, fderiv ℝ (z n) x e * φ x) atTop
        (𝓝 (∫ x in unitBall N, D x e * φ x)) :=
      tendsto_integral_mul_of_l2_tendsto
        (fun n => (ContinuousLinearMap.apply ℝ ℝ e).comp_memLp'
          (memLp_fderiv_of_isSmoothCompactInBall (hz_smooth n)))
        hDe_lp hφ1.continuous.aestronglyMeasurable ((norm_nonneg (φ 0)).trans (hMφ 0)) hMφ hfze_lim
    have hR0 : Tendsto (fun n => ∫ x in unitBall N, z n x * fderiv ℝ φ x e) atTop
        (𝓝 (∫ x in unitBall N, (0 : ℝ) * fderiv ℝ φ x e)) :=
      tendsto_integral_mul_of_l2_tendsto
        (fun n => memLp_of_isSmoothCompactInBall (hz_smooth n))
        (MemLp.zero)
        ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hφ1.continuous_fderiv one_ne_zero)).aestronglyMeasurable
        ((norm_nonneg (fderiv ℝ φ 0 e)).trans (hMdφ 0)) hMdφ (by simpa using hz_zero)
    have hR : Tendsto (fun n => - ∫ x in unitBall N, z n x * fderiv ℝ φ x e) atTop (𝓝 0) := by
      simpa using hR0.neg
    have hibp : (fun n => ∫ x in unitBall N, fderiv ℝ (z n) x e * φ x) =
        fun n => - ∫ x in unitBall N, z n x * fderiv ℝ φ x e := by
      funext n
      exact ibp_ball (hz_smooth n) hφ e
    rw [hibp] at hL
    exact tendsto_nhds_unique hL hR
  have hall : ∀ᵐ x ∂(volume.restrict (unitBall N)),
      ∀ i : Fin N, D x (EuclideanSpace.single i 1) = 0 :=
    ae_all_iff.mpr hD_coord
  filter_upwards [hall] with x hx
  have hD0 : D x = 0 := by
    ext y
    have hy : y = ∑ i : Fin N, (y.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    rw [hy, map_sum]
    simp only [map_smul, hx, smul_zero, Finset.sum_const_zero, zero_apply]
  exact sub_eq_zero.mp hD0

/-! ### Section 4: Fubini + Jensen `H^1(B)` contraction for Haar averaging -/

private lemma l2_uAvg_sub_le {N : ℕ} {v u : Euc N → ℝ}
    (hv : IsSmoothCompactInBall v) (hu_lp : MemLp u 2 (volume.restrict (unitBall N)))
    (hrad : IsAERadialOnBall u) :
    ∫ x in unitBall N, ‖uAvg v x - u x‖ ^ 2 ≤ ∫ x in unitBall N, ‖v x - u x‖ ^ 2 := by
  let ν : Measure (Euc N) := volume.restrict (unitBall N)
  have : IsFiniteMeasure ν := isFiniteMeasure_unitBall N
  let u' : Euc N → ℝ := hu_lp.aestronglyMeasurable.mk u
  have hu'_sm : StronglyMeasurable u' := hu_lp.aestronglyMeasurable.stronglyMeasurable_mk
  have hu_eq : u =ᵐ[ν] u' := hu_lp.aestronglyMeasurable.ae_eq_mk
  have hu'_lp : MemLp u' 2 ν := hu_lp.ae_eq hu_eq
  have hv_lp : MemLp v 2 ν := memLp_of_isSmoothCompactInBall hv
  have hmeas_set : MeasurableSet {p : ON N × Euc N | u' (act p.1⁻¹ p.2) = u' p.2} :=
    measurableSet_eq_fun (hu'_sm.measurable.comp (continuous_act_inv_apply N).measurable)
      (hu'_sm.measurable.comp measurable_snd)
  have hae_gx : ∀ᵐ g ∂(haarON N), ∀ᵐ x ∂ν, u' (act g⁻¹ x) = u' x := by
    refine Filter.Eventually.of_forall fun g => ?_
    have hmp := measurePreserving_restrict_unitBall (act g⁻¹)
    have h1 : (fun x => u (act g⁻¹ x)) =ᵐ[ν] fun x => u' (act g⁻¹ x) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hu_eq
    filter_upwards [h1, hrad (act g⁻¹), hu_eq] with x hx1 hx2 hx3
    rw [← hx1, hx2, hx3]
  have hae_xg : ∀ᵐ x ∂ν, ∀ᵐ g ∂(haarON N), u' (act g⁻¹ x) = u' x :=
    (Measure.ae_ae_comm hmeas_set).mp hae_gx
  let F : ON N × Euc N → ℝ := fun p => v (act p.1⁻¹ p.2) - u' (act p.1⁻¹ p.2)
  have hF_meas : StronglyMeasurable F :=
    (hv.1.continuous.comp (continuous_act_inv_apply N)).stronglyMeasurable.sub
      (hu'_sm.comp_measurable (continuous_act_inv_apply N).measurable)
  have hFsq_int : Integrable (fun p : ON N × Euc N => ‖F p‖ ^ 2) ((haarON N).prod ν) := by
    rw [integrable_prod_iff ((continuous_pow 2).comp_stronglyMeasurable hF_meas.norm).aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun g => ?_
      have hmp := measurePreserving_restrict_unitBall (act g⁻¹)
      have hlp : MemLp (fun x => v (act g⁻¹ x) - u' (act g⁻¹ x)) 2 ν :=
        (hv_lp.sub hu'_lp).comp_measurePreserving hmp
      exact hlp.norm.integrable_sq
    · have hconst : (fun g : ON N => ∫ x, ‖‖F (g, x)‖ ^ 2‖ ∂ν) =
          fun _ => ∫ y, ‖v y - u' y‖ ^ 2 ∂ν := by
        funext g
        have hmp := measurePreserving_restrict_unitBall (act g⁻¹)
        have h1 : (fun x => ‖‖F (g, x)‖ ^ 2‖) = fun x => ‖v (act g⁻¹ x) - u' (act g⁻¹ x)‖ ^ 2 := by
          funext x
          rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [h1]
        exact hmp.integral_comp (act g⁻¹).toMeasurableEquiv.measurableEmbedding
          (fun y => ‖v y - u' y‖ ^ 2)
      rw [hconst]
      exact integrable_const _
  have hF_int : Integrable F ((haarON N).prod ν) := by
    have : IsFiniteMeasure ((haarON N).prod ν) := inferInstance
    have hlp_norm : MemLp (fun p => ‖F p‖) 2 ((haarON N).prod ν) :=
      (memLp_two_iff_integrable_sq hF_meas.norm.aestronglyMeasurable).mpr hFsq_int
    have hlp : MemLp F 2 ((haarON N).prod ν) :=
      (memLp_norm_iff hF_meas.aestronglyMeasurable).mp hlp_norm
    exact hlp.integrable one_le_two
  have hF_int_x : ∀ᵐ x ∂ν, Integrable (fun g => F (g, x)) (haarON N) :=
    hF_int.prod_left_ae
  have hFsq_int_x : ∀ᵐ x ∂ν, Integrable (fun g => ‖F (g, x)‖ ^ 2) (haarON N) :=
    hFsq_int.prod_left_ae
  have hpt_le : ∀ᵐ x ∂ν, ‖uAvg v x - u x‖ ^ 2 ≤ ∫ g, ‖F (g, x)‖ ^ 2 ∂(haarON N) := by
    filter_upwards [hu_eq, hae_xg, hF_int_x, hFsq_int_x] with x hux hxg hFi hFsqi
    rw [hux]
    have hsub_eq : uAvg v x - u' x = ∫ g, F (g, x) ∂(haarON N) := by
      have h1 : u' x = ∫ _ : ON N, u' x ∂(haarON N) := by
        simp [integral_const]
      have h2 : ∫ _ : ON N, u' x ∂(haarON N) = ∫ g : ON N, u' (act g⁻¹ x) ∂(haarON N) :=
        integral_congr_ae (hxg.mono fun g hg => hg.symm)
      have hv_int_g : Integrable (fun g : ON N => v (act g⁻¹ x)) (haarON N) :=
        (hv.1.continuous.comp ((continuous_act_inv_apply N).comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hu'_int_g : Integrable (fun g : ON N => u' (act g⁻¹ x)) (haarON N) := by
        have hEq : (fun g : ON N => u' (act g⁻¹ x)) = fun g => v (act g⁻¹ x) - F (g, x) := by
          funext g
          simp [F]
        rw [hEq]
        exact hv_int_g.sub hFi
      rw [h1, h2]
      unfold uAvg
      rw [← integral_sub hv_int_g hu'_int_g]
    rw [hsub_eq]
    exact sq_norm_integral_le_of_prob hFi hFsqi
  have huAvg_lp : MemLp (uAvg v) 2 ν := memLp_of_isSmoothCompactInBall (isSmoothCompactInBall_uAvg hv)
  have hleft_int : Integrable (fun x => ‖uAvg v x - u x‖ ^ 2) ν :=
    (huAvg_lp.sub hu_lp).norm.integrable_sq
  have hright_int : Integrable (fun x => ∫ g, ‖F (g, x)‖ ^ 2 ∂(haarON N)) ν :=
    hFsq_int.integral_prod_right
  calc
    ∫ x in unitBall N, ‖uAvg v x - u x‖ ^ 2
      ≤ ∫ x, (∫ g, ‖F (g, x)‖ ^ 2 ∂(haarON N)) ∂ν :=
        integral_mono_ae hleft_int hright_int hpt_le
    _ = ∫ g, (∫ x, ‖F (g, x)‖ ^ 2 ∂ν) ∂(haarON N) :=
        (integral_integral_swap hFsq_int).symm
    _ = ∫ _ : ON N, (∫ y in unitBall N, ‖v y - u' y‖ ^ 2) ∂(haarON N) := by
        congr 1
        funext g
        have hmp := measurePreserving_restrict_unitBall (act g⁻¹)
        exact hmp.integral_comp (act g⁻¹).toMeasurableEquiv.measurableEmbedding
          (fun y => ‖v y - u' y‖ ^ 2)
    _ = ∫ y in unitBall N, ‖v y - u' y‖ ^ 2 := by
        simp [integral_const]
    _ = ∫ y in unitBall N, ‖v y - u y‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hu_eq] with y hy
        rw [hy]

private lemma l2_fderiv_uAvg_sub_le {N : ℕ} {v : Euc N → ℝ}
    {gradU : Euc N → (Euc N →L[ℝ] ℝ)}
    (hv : IsSmoothCompactInBall v) (hgrad_lp : MemLp gradU 2 (volume.restrict (unitBall N)))
    (hequiv : ∀ g : Euc N ≃ₗᵢ[ℝ] Euc N, ∀ᵐ x ∂(volume.restrict (unitBall N)),
      (gradU (g x)).comp g.toContinuousLinearMap = gradU x) :
    ∫ x in unitBall N, ‖fderiv ℝ (uAvg v) x - gradU x‖ ^ 2 ≤
      ∫ x in unitBall N, ‖fderiv ℝ v x - gradU x‖ ^ 2 := by
  let ν : Measure (Euc N) := volume.restrict (unitBall N)
  have : IsFiniteMeasure ν := isFiniteMeasure_unitBall N
  let G' : Euc N → (Euc N →L[ℝ] ℝ) := hgrad_lp.aestronglyMeasurable.mk gradU
  have hG'_sm : StronglyMeasurable G' := hgrad_lp.aestronglyMeasurable.stronglyMeasurable_mk
  have hG_eq : gradU =ᵐ[ν] G' := hgrad_lp.aestronglyMeasurable.ae_eq_mk
  have hG'_lp : MemLp G' 2 ν := hgrad_lp.ae_eq hG_eq
  have hv1 : ContDiff ℝ 1 v := hv.1.of_le (by simp)
  have hfv_cont : Continuous (fderiv ℝ v) := hv1.continuous_fderiv one_ne_zero
  have hfv_lp : MemLp (fderiv ℝ v) 2 ν := memLp_fderiv_of_isSmoothCompactInBall hv
  have hcomp_G'_meas : StronglyMeasurable
      (fun p : ON N × Euc N => (G' (act p.1⁻¹ p.2)).comp (actCLM p.1⁻¹)) := by
    have h1 : StronglyMeasurable (fun p : ON N × Euc N => G' (act p.1⁻¹ p.2)) :=
      hG'_sm.comp_measurable (continuous_act_inv_apply N).measurable
    have h2 : StronglyMeasurable (fun p : ON N × Euc N => actCLM p.1⁻¹) :=
      ((continuous_actCLM N).comp (continuous_inv.comp continuous_fst)).stronglyMeasurable
    exact isBoundedBilinearMap_comp.continuous.comp_stronglyMeasurable (h1.prodMk h2)
  have hmeas_set : MeasurableSet
      {p : ON N × Euc N | (G' (act p.1⁻¹ p.2)).comp (actCLM p.1⁻¹) = G' p.2} :=
    measurableSet_eq_fun hcomp_G'_meas.measurable (hG'_sm.measurable.comp measurable_snd)
  have hae_gx : ∀ᵐ g ∂(haarON N), ∀ᵐ x ∂ν,
      (G' (act g⁻¹ x)).comp (actCLM g⁻¹) = G' x := by
    refine Filter.Eventually.of_forall fun g => ?_
    have hmp := measurePreserving_restrict_unitBall (act g⁻¹)
    have h1 : (fun x => gradU (act g⁻¹ x)) =ᵐ[ν] fun x => G' (act g⁻¹ x) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hG_eq
    filter_upwards [h1, hequiv (act g⁻¹), hG_eq] with x hx1 hx2 hx3
    rw [← hx1, ← act_toCLM, hx2, hx3]
  have hae_xg : ∀ᵐ x ∂ν, ∀ᵐ g ∂(haarON N),
      (G' (act g⁻¹ x)).comp (actCLM g⁻¹) = G' x :=
    (Measure.ae_ae_comm hmeas_set).mp hae_gx
  let F : ON N × Euc N → (Euc N →L[ℝ] ℝ) := fun p =>
    (fderiv ℝ v (act p.1⁻¹ p.2)).comp (actCLM p.1⁻¹) - (G' (act p.1⁻¹ p.2)).comp (actCLM p.1⁻¹)
  have hfv_comp_cont : Continuous
      (fun p : ON N × Euc N => (fderiv ℝ v (act p.1⁻¹ p.2)).comp (actCLM p.1⁻¹)) :=
    isBoundedBilinearMap_comp.continuous.comp
      ((hfv_cont.comp (continuous_act_inv_apply N)).prodMk
        ((continuous_actCLM N).comp (continuous_inv.comp continuous_fst)))
  have hF_meas : StronglyMeasurable F := hfv_comp_cont.stronglyMeasurable.sub hcomp_G'_meas
  have hF_norm : ∀ (g : ON N) (x : Euc N),
      ‖F (g, x)‖ = ‖fderiv ℝ v (act g⁻¹ x) - G' (act g⁻¹ x)‖ := by
    intro g x
    have hsub : F (g, x) = (fderiv ℝ v (act g⁻¹ x) - G' (act g⁻¹ x)).comp (act g⁻¹).toContinuousLinearMap := by
      ext y
      simp [F, act_toCLM]
    rw [hsub, norm_comp_linearIsometryEquiv]
  have hFsq_int : Integrable (fun p : ON N × Euc N => ‖F p‖ ^ 2) ((haarON N).prod ν) := by
    rw [integrable_prod_iff ((continuous_pow 2).comp_stronglyMeasurable hF_meas.norm).aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun g => ?_
      have hmp := measurePreserving_restrict_unitBall (act g⁻¹)
      have hlp : MemLp (fun x => fderiv ℝ v (act g⁻¹ x) - G' (act g⁻¹ x)) 2 ν :=
        (hfv_lp.sub hG'_lp).comp_measurePreserving hmp
      simpa only [hF_norm] using hlp.norm.integrable_sq
    · have hconst : (fun g : ON N => ∫ x, ‖‖F (g, x)‖ ^ 2‖ ∂ν) =
          fun _ => ∫ y, ‖fderiv ℝ v y - G' y‖ ^ 2 ∂ν := by
        funext g
        have hmp := measurePreserving_restrict_unitBall (act g⁻¹)
        have h1 : (fun x => ‖‖F (g, x)‖ ^ 2‖) =
            fun x => ‖fderiv ℝ v (act g⁻¹ x) - G' (act g⁻¹ x)‖ ^ 2 := by
          funext x
          rw [Real.norm_of_nonneg (sq_nonneg _), hF_norm]
        rw [h1]
        exact hmp.integral_comp (act g⁻¹).toMeasurableEquiv.measurableEmbedding
          (fun y => ‖fderiv ℝ v y - G' y‖ ^ 2)
      rw [hconst]
      exact integrable_const _
  have hF_int : Integrable F ((haarON N).prod ν) := by
    have : IsFiniteMeasure ((haarON N).prod ν) := inferInstance
    have hlp_norm : MemLp (fun p => ‖F p‖) 2 ((haarON N).prod ν) :=
      (memLp_two_iff_integrable_sq hF_meas.norm.aestronglyMeasurable).mpr hFsq_int
    have hlp : MemLp F 2 ((haarON N).prod ν) :=
      (memLp_norm_iff hF_meas.aestronglyMeasurable).mp hlp_norm
    exact hlp.integrable one_le_two
  have hF_int_x : ∀ᵐ x ∂ν, Integrable (fun g => F (g, x)) (haarON N) :=
    hF_int.prod_left_ae
  have hFsq_int_x : ∀ᵐ x ∂ν, Integrable (fun g => ‖F (g, x)‖ ^ 2) (haarON N) :=
    hFsq_int.prod_left_ae
  have hpt_le : ∀ᵐ x ∂ν, ‖fderiv ℝ (uAvg v) x - gradU x‖ ^ 2 ≤ ∫ g, ‖F (g, x)‖ ^ 2 ∂(haarON N) := by
    filter_upwards [hG_eq, hae_xg, hF_int_x, hFsq_int_x] with x hGx hxg hFi hFsqi
    rw [hGx]
    have hsub_eq : fderiv ℝ (uAvg v) x - G' x = ∫ g, F (g, x) ∂(haarON N) := by
      have h1 : G' x = ∫ _ : ON N, G' x ∂(haarON N) := by
        simp [integral_const]
      have h2 : ∫ _ : ON N, G' x ∂(haarON N) =
          ∫ g : ON N, (G' (act g⁻¹ x)).comp (actCLM g⁻¹) ∂(haarON N) :=
        integral_congr_ae (hxg.mono fun g hg => hg.symm)
      have hfv_int_g : Integrable
          (fun g : ON N => (fderiv ℝ v (act g⁻¹ x)).comp (actCLM g⁻¹)) (haarON N) :=
        (hfv_comp_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hG'_int_g : Integrable
          (fun g : ON N => (G' (act g⁻¹ x)).comp (actCLM g⁻¹)) (haarON N) := by
        have hEq : (fun g : ON N => (G' (act g⁻¹ x)).comp (actCLM g⁻¹)) =
            fun g => (fderiv ℝ v (act g⁻¹ x)).comp (actCLM g⁻¹) - F (g, x) := by
          funext g
          simp [F]
        rw [hEq]
        exact hfv_int_g.sub hFi
      rw [h1, h2, fderiv_uAvg hv x]
      have hrew : (∫ g : ON N, (fderiv ℝ v (act g⁻¹ x)).comp (act g⁻¹).toContinuousLinearMap ∂(haarON N)) =
          ∫ g : ON N, (fderiv ℝ v (act g⁻¹ x)).comp (actCLM g⁻¹) ∂(haarON N) := rfl
      rw [hrew, ← integral_sub hfv_int_g hG'_int_g]
    rw [hsub_eq]
    exact sq_norm_integral_le_of_prob hFi hFsqi
  have hfuAvg_lp : MemLp (fderiv ℝ (uAvg v)) 2 ν :=
    memLp_fderiv_of_isSmoothCompactInBall (isSmoothCompactInBall_uAvg hv)
  have hleft_int : Integrable (fun x => ‖fderiv ℝ (uAvg v) x - gradU x‖ ^ 2) ν :=
    (hfuAvg_lp.sub hgrad_lp).norm.integrable_sq
  have hright_int : Integrable (fun x => ∫ g, ‖F (g, x)‖ ^ 2 ∂(haarON N)) ν :=
    hFsq_int.integral_prod_right
  calc
    ∫ x in unitBall N, ‖fderiv ℝ (uAvg v) x - gradU x‖ ^ 2
      ≤ ∫ x, (∫ g, ‖F (g, x)‖ ^ 2 ∂(haarON N)) ∂ν :=
        integral_mono_ae hleft_int hright_int hpt_le
    _ = ∫ g, (∫ x, ‖F (g, x)‖ ^ 2 ∂ν) ∂(haarON N) :=
        (integral_integral_swap hFsq_int).symm
    _ = ∫ _ : ON N, (∫ y in unitBall N, ‖fderiv ℝ v y - G' y‖ ^ 2) ∂(haarON N) := by
        congr 1
        funext g
        have hmp := measurePreserving_restrict_unitBall (act g⁻¹)
        have hpt : (fun x => ‖F (g, x)‖ ^ 2) =
            fun x => ‖fderiv ℝ v (act g⁻¹ x) - G' (act g⁻¹ x)‖ ^ 2 := by
          funext x
          rw [hF_norm]
        rw [hpt]
        exact hmp.integral_comp (act g⁻¹).toMeasurableEquiv.measurableEmbedding
          (fun y => ‖fderiv ℝ v y - G' y‖ ^ 2)
    _ = ∫ y in unitBall N, ‖fderiv ℝ v y - G' y‖ ^ 2 := by
        simp [integral_const]
    _ = ∫ y in unitBall N, ‖fderiv ℝ v y - gradU y‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hG_eq] with y hy
        rw [hy]

end OMA.P_mo_471572

theorem OMA.solution : type_of% @OMA.S_mo_471572.main := by
  intro N u gradU hu hrad
  have hequiv := OMA.P_mo_471572.gradU_ae_equivariant hu hrad
  rcases hu with ⟨hu_lp, hgrad_lp, v, hv_smooth, hv_u, hv_grad⟩
  refine ⟨fun n => OMA.P_mo_471572.uAvg (v n), ?_, ?_, ?_⟩
  · intro n
    exact ⟨OMA.P_mo_471572.isSmoothCompactInBall_uAvg (hv_smooth n),
      OMA.P_mo_471572.isRadial_uAvg (v n)⟩
  · exact squeeze_zero (fun n => MeasureTheory.integral_nonneg fun x => sq_nonneg _)
      (fun n => OMA.P_mo_471572.l2_uAvg_sub_le (hv_smooth n) hu_lp hrad) hv_u
  · exact squeeze_zero (fun n => MeasureTheory.integral_nonneg fun x => sq_nonneg _)
      (fun n => OMA.P_mo_471572.l2_fderiv_uAvg_sub_le (hv_smooth n) hgrad_lp hequiv) hv_grad

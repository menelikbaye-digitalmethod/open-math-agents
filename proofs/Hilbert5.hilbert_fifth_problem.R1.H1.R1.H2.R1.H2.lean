import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1
import Mathlib





/-!
# Reduction of `Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2` (equal dimensions, finite kernel)

The step: if `K₂ ≤ K₁` are compact normal subgroups of a connected Hausdorff topological group `H`
and `H ⧸ K₁`, `H ⧸ K₂` are Lie groups of the same dimension, then `K₁ ⧸ K₂` is finite.

We reduce it to three standard theorems:

1. (`H1`) **Cartan: continuous homomorphisms of Lie groups are smooth.** A continuous group
   homomorphism between real-analytic Lie groups is `C¹`.
   E. Cartan (1930); J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 20.10
   (number from memory).
2. (`H2`) **A surjective Lie group homomorphism between groups of the same dimension is locally
   injective.** A Lie group homomorphism has constant rank (Lee, Theorem 7.5, number from memory);
   a surjective map of constant rank from a sigma-compact manifold is a submersion (global rank
   theorem, Lee, Theorem 4.14, number from memory; this is where Sard or Baire enters); in equal
   dimensions a submersion is a local diffeomorphism (inverse function theorem).
3. (`H3`) **Connected locally compact groups are sigma-compact.** E. Hewitt, K. A. Ross,
   *Abstract Harmonic Analysis I*, Theorem 5.7 (number from memory).

Inside `main`: the identity of `H` induces a continuous surjective homomorphism `f` from the Lie
group of `H ⧸ K₂` onto the Lie group of `H ⧸ K₁`, as in the sibling reduction
`Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H1.R1`. The image `T` of `K₁` in the first Lie group
is compact and is killed by `f`. By `H2`, `f` is injective on a neighbourhood `U` of `1`, so every
translate of the interior of `U` meets `T` in at most one point; finitely many translates cover the
compact set `T`, so `T` is finite. Finally `K₁ ⧸ K₂` is isomorphic to `T`.
-/

-- Reduction Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2.R1 of Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

open Set Topology
open scoped Manifold ContDiff

namespace OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H2_R1

/-- **Hypothesis 1 (Cartan)**: a continuous homomorphism between real-analytic Lie groups is `C¹`. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (L₁ L₂ : Type) [TopologicalSpace L₁] [Group L₁] [T2Space L₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin a)) L₁] [IsManifold (𝓡 a) ω L₁] [LieGroup (𝓡 a) ω L₁]
    [TopologicalSpace L₂] [Group L₂] [T2Space L₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin b)) L₂] [IsManifold (𝓡 b) ω L₂] [LieGroup (𝓡 b) ω L₂]
    (f : L₁ →* L₂), Continuous f → ContMDiff (𝓡 a) (𝓡 b) 1 f

/-- **Hypothesis 2 (global rank theorem for Lie group homomorphisms)**: a `C¹` surjective
homomorphism between Lie groups of the same dimension, with sigma-compact source, is injective on a
neighbourhood of the identity. -/
def H2 : Prop :=
  ∀ (d : ℕ) (L₁ L₂ : Type) [TopologicalSpace L₁] [Group L₁] [T2Space L₁] [SigmaCompactSpace L₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) L₁] [IsManifold (𝓡 d) ω L₁] [LieGroup (𝓡 d) ω L₁]
    [TopologicalSpace L₂] [Group L₂] [T2Space L₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) L₂] [IsManifold (𝓡 d) ω L₂] [LieGroup (𝓡 d) ω L₂]
    (f : L₁ →* L₂), ContMDiff (𝓡 d) (𝓡 d) 1 f → Function.Surjective f →
      ∃ U ∈ 𝓝 (1 : L₁), Set.InjOn f U

/-- **Hypothesis 3**: a connected locally compact topological group is sigma-compact. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [ConnectedSpace G], SigmaCompactSpace G

theorem main : H1 → H2 → H3 → OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1.H2 := by
  intro hCartan hRank hSigma
  dsimp only [OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1.H2]
  intro H _ _ _ _ _ K₁ K₂ _ _ hK₁ _ hle d₁ d₂ hp₁ hp₂ hd
  subst hd
  obtain ⟨p₁⟩ := hp₁
  obtain ⟨p₂⟩ := hp₂
  let := p₁.topologicalSpace
  let := p₁.group
  let := p₁.chartedSpace
  have := p₁.t2Space
  have := p₁.isManifold
  have := p₁.lieGroup
  let := p₂.topologicalSpace
  let := p₂.group
  let := p₂.chartedSpace
  have := p₂.t2Space
  have := p₂.isManifold
  have := p₂.lieGroup
  -- the map `H ⧸ K₂ → H ⧸ K₁` induced by the identity, continuous and onto
  let φ : H ⧸ K₂ →* H ⧸ K₁ := QuotientGroup.map K₂ K₁ (MonoidHom.id H) hle
  have hφc : Continuous φ := by
    apply continuous_quot_lift
    exact QuotientGroup.continuous_mk
  have hφs : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨QuotientGroup.mk x, rfl⟩
  -- the same map between the two Lie groups
  let f : p₂.carrier →* p₁.carrier :=
    (p₁.equiv.toMulEquiv.toMonoidHom.comp φ).comp p₂.equiv.symm.toMulEquiv.toMonoidHom
  have hfc : Continuous f :=
    p₁.equiv.continuous.comp (hφc.comp p₂.equiv.symm.continuous)
  have hfs : Function.Surjective f :=
    p₁.equiv.surjective.comp (hφs.comp p₂.equiv.symm.surjective)
  -- the source Lie group is connected and locally compact, hence sigma-compact
  have : ConnectedSpace p₂.carrier := by
    have hs : Function.Surjective (fun h : H => p₂.equiv (QuotientGroup.mk h)) :=
      p₂.equiv.surjective.comp QuotientGroup.mk_surjective
    exact hs.connectedSpace (p₂.equiv.continuous.comp QuotientGroup.continuous_mk)
  have : IsTopologicalGroup p₂.carrier := topologicalGroup_of_lieGroup (𝓡 d₁) ω
  have : LocallyCompactSpace p₂.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d₁)) p₂.carrier
  have : SigmaCompactSpace p₂.carrier := hSigma p₂.carrier
  obtain ⟨U, hU, hinj⟩ :=
    hRank d₁ p₂.carrier p₁.carrier f (hCartan d₁ d₁ p₂.carrier p₁.carrier f hfc) hfs
  -- the image of `K₁` in the first Lie group
  let g : K₁ →* p₂.carrier :=
    (p₂.equiv.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' K₂)).comp K₁.subtype
  have hgc : Continuous g :=
    p₂.equiv.continuous.comp (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have hfg : ∀ k : K₁, f (g k) = 1 := by
    intro k
    change p₁.equiv (φ (p₂.equiv.symm (p₂.equiv (QuotientGroup.mk (k : H))))) = 1
    rw [p₂.equiv.symm_apply_apply]
    change p₁.equiv (QuotientGroup.mk (k : H)) = 1
    rw [(QuotientGroup.eq_one_iff (k : H)).mpr k.2, map_one]
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁
  have hT : IsCompact (range g) := isCompact_range hgc
  -- translates of the interior of `U` meet the image in at most one point
  let V : p₂.carrier → Set p₂.carrier := fun t => (fun x => t⁻¹ * x) ⁻¹' interior U
  have hV : ∀ t, IsOpen (V t) := fun t =>
    isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hsub : ∀ t, (V t ∩ range g).Subsingleton := by
    rintro t x ⟨hx, k, rfl⟩ y ⟨hy, l, rfl⟩
    have h := hinj (interior_subset hx) (interior_subset hy)
      (by rw [map_mul, map_mul, hfg k, hfg l])
    exact mul_left_cancel h
  have hcover : range g ⊆ ⋃ t, V t := by
    intro x _
    refine mem_iUnion.mpr ⟨x, ?_⟩
    change x⁻¹ * x ∈ interior U
    rw [inv_mul_cancel]
    exact mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover V hV hcover
  have hfin : (range g).Finite := by
    refine (s.finite_toSet.biUnion fun t _ => (hsub t).finite).subset ?_
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨t, ht, hxt, hx⟩
  -- `K₁ ⧸ K₂` is isomorphic to the image
  have hker : g.ker = K₂.subgroupOf K₁ := by
    ext k
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    change p₂.equiv (QuotientGroup.mk (k : H)) = 1 ↔ _
    rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]
  have : Finite (Set.range g) := hfin.to_subtype
  have hr : Finite g.range :=
    Finite.of_injective (fun x : g.range => (⟨x.1, MonoidHom.mem_range.mp x.2⟩ : Set.range g))
      (fun x y h => Subtype.ext (congrArg Subtype.val h))
  have : Finite (K₁ ⧸ g.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange g).symm.toEquiv
  rw [← hker]
  exact this

end OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H2_R1




/-!
# Cartan's Theorem: Continuous Lie Group Homomorphisms are C¹

Every continuous group homomorphism `f : L₁ →* L₂` between finite-dimensional real-analytic
Lie groups (of arbitrary dimensions `a` and `b`) is `C¹` (`ContMDiff (𝓡 a) (𝓡 b) 1 f`).

Proof outline:
1. Reuse the bump-averaging differentiability-at-0 engine (`hasFDerivAt_zero_of_local_hom`,
   adapted from `@yhay81`'s `Hilbert5.R1.H3`) to get `HasFDerivAt G.f A 0` for any
   `LocalAnalyticGroupHom n`.
2. Translate `HasFDerivAt G.f A 0` via `G.f u = G.μ (G.f x, G.f (G.μ (G.ι x, u)))` to obtain
   `HasFDerivAt G.f ((L (G.f x)).comp (A.comp (R x))) x` on a neighborhood of `0`, where the
   derivative map is continuous at `0`; hence `ContDiffAt ℝ 1 G.f 0`.
3. Given `f : L₁ →* L₂` with dimensions `a, b`, form the product local analytic group on
   `EuclideanSpace ℝ (Fin (a + b)) ≃L[ℝ] E a × E b` and the local endomorphism
   `(x, y) ↦ (1, f x)`. Applying (2) and projecting to the second factor gives
   `ContMDiffAt (𝓡 a) (𝓡 b) 1 f 1`, and left-translation invariance yields
   `ContMDiff (𝓡 a) (𝓡 b) 1 f`.
-/

namespace Hilbert5R1H3

open Filter Set Topology Metric MeasureTheory
open scoped Manifold ContDiff BigOperators ENNReal NNReal

/- ### Part 0: Smoothness of `ContinuousLinearMap.det` on `EuclideanSpace ℝ (Fin n)` -/

private lemma contDiff_det_euclidean (n : ℕ) :
    ContDiff ℝ ∞ (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T.det) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdet : (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T.det) =
      fun T => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (T (b i)) (σ i) := by
    ext T
    change LinearMap.det (T.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap) (σ i) i = (T (b i)) (σ i)
    simp [LinearMap.toMatrix_apply, b]
  rw [hdet]
  refine ContDiff.sum (fun σ _ => ContDiff.mul contDiff_const (contDiff_prod (fun i _ => ?_)))
  have hlin : ContDiff ℝ ∞
      (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        (EuclideanSpace.proj (σ i)).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (b i)) T) :=
    ContinuousLinearMap.contDiff _
  exact hlin

/- ### Part 1: Local-group structure and bump-averaging differentiability at 0 -/

private structure LocalAnalyticGroupHom (n : ℕ) where
  μ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  ι : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  ρ : ℝ
  hρ : 0 < ρ
  hμ_an : AnalyticAt ℝ μ (0, 0)
  hι_an : AnalyticAt ℝ ι 0
  hf_cont : ContinuousOn f (ball 0 ρ)
  hf_zero : f 0 = 0
  hι_zero : ι 0 = 0
  hμ_left_id : ∀ y ∈ ball 0 ρ, μ (0, y) = y
  hμ_right_id : ∀ x ∈ ball 0 ρ, μ (x, 0) = x
  hμ_assoc : ∀ x ∈ ball 0 ρ, ∀ y ∈ ball 0 ρ, ∀ z ∈ ball 0 ρ, μ (x, μ (y, z)) = μ (μ (x, y), z)
  hμ_inv_left : ∀ x ∈ ball 0 ρ, ∀ y ∈ ball 0 ρ, μ (ι x, μ (x, y)) = y
  hμ_inv_right : ∀ x ∈ ball 0 ρ, ∀ z ∈ ball 0 ρ, μ (x, μ (ι x, z)) = z
  hf_hom : ∀ x ∈ ball 0 ρ, ∀ y ∈ ball 0 ρ, f (μ (x, y)) = μ (f x, f y)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma exists_radius_contDiffOn {n : ℕ} (G : LocalAnalyticGroupHom n) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ G.ρ ∧
      ContDiffOn ℝ 2 G.μ (ball (0, 0) ρ₁) ∧
      ContDiffOn ℝ 2 G.ι (ball 0 ρ₁) := by
  have hμ2 : ContDiffAt ℝ 2 G.μ (0, 0) :=
    (G.hμ_an.contDiffAt (n := ω)).of_le (by simp)
  have hι2 : ContDiffAt ℝ 2 G.ι 0 :=
    (G.hι_an.contDiffAt (n := ω)).of_le (by simp)
  obtain ⟨u, hu, hμu⟩ := hμ2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨v, hv, hιv⟩ := hι2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁, hbr₁⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨r₂, hr₂, hbr₂⟩ := Metric.mem_nhds_iff.mp hv
  have hρ_pos : 0 < G.ρ := G.hρ
  refine ⟨min G.ρ (min r₁ r₂), by positivity, min_le_left _ _, ?_, ?_⟩
  · exact hμu.mono ((Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))).trans hbr₁)
  · exact hιv.mono ((Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))).trans hbr₂)

private lemma hasFDerivAt_D1_D2_at_zero {n : ℕ} (G : LocalAnalyticGroupHom n) :
    (fderiv ℝ G.μ (0, 0)).comp (ContinuousLinearMap.inl ℝ (E n) (E n)) =
      ContinuousLinearMap.id ℝ (E n) ∧
    (fderiv ℝ G.μ (0, 0)).comp (ContinuousLinearMap.inr ℝ (E n) (E n)) =
      ContinuousLinearMap.id ℝ (E n) := by
  have hμ_diff : HasFDerivAt G.μ (fderiv ℝ G.μ (0, 0)) (0, 0) :=
    G.hμ_an.differentiableAt.hasFDerivAt
  constructor
  · have hcomp : HasFDerivAt (fun x : E n => G.μ (x, 0))
        ((fderiv ℝ G.μ (0, 0)).comp (ContinuousLinearMap.inl ℝ (E n) (E n))) 0 := by
      have hμ' : HasFDerivAt G.μ (fderiv ℝ G.μ (0, 0)) ((ContinuousLinearMap.inl ℝ (E n) (E n)) 0) := by
        simpa using hμ_diff
      exact HasFDerivAt.comp 0 (g := G.μ) (f := ContinuousLinearMap.inl ℝ (E n) (E n))
        hμ' (ContinuousLinearMap.inl ℝ (E n) (E n)).hasFDerivAt
    have heq : (fun x : E n => G.μ (x, 0)) =ᶠ[𝓝 0] id :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 G.hρ) (fun x hx => G.hμ_right_id x hx)
    exact (hcomp.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id 0)
  · have hcomp : HasFDerivAt (fun y : E n => G.μ (0, y))
        ((fderiv ℝ G.μ (0, 0)).comp (ContinuousLinearMap.inr ℝ (E n) (E n))) 0 := by
      have hμ' : HasFDerivAt G.μ (fderiv ℝ G.μ (0, 0)) ((ContinuousLinearMap.inr ℝ (E n) (E n)) 0) := by
        simpa using hμ_diff
      exact HasFDerivAt.comp 0 (g := G.μ) (f := ContinuousLinearMap.inr ℝ (E n) (E n))
        hμ' (ContinuousLinearMap.inr ℝ (E n) (E n)).hasFDerivAt
    have heq : (fun y : E n => G.μ (0, y)) =ᶠ[𝓝 0] id :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 G.hρ) (fun y hy => G.hμ_left_id y hy)
    exact (hcomp.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id 0)

set_option maxHeartbeats 800000 in
private lemma hasFDerivAt_zero_of_local_hom {n : ℕ} (G : LocalAnalyticGroupHom n) :
    ∃ A : E n →L[ℝ] E n, HasFDerivAt G.f A 0 := by
  obtain ⟨ρ₁, hρ₁, hρ₁_le, hμ2, hι2⟩ := exists_radius_contDiffOn G
  have hμ_diff : ∀ p ∈ ball (0, 0) ρ₁, DifferentiableAt ℝ G.μ p := fun p hp =>
    (hμ2.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by decide)
  have hι_diff : ∀ x ∈ ball 0 ρ₁, DifferentiableAt ℝ G.ι x := fun x hx =>
    (hι2.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by decide)
  let D1 : E n × E n → (E n →L[ℝ] E n) :=
    fun p => (fderiv ℝ G.μ p).comp (ContinuousLinearMap.inl ℝ (E n) (E n))
  let D2 : E n × E n → (E n →L[ℝ] E n) :=
    fun p => (fderiv ℝ G.μ p).comp (ContinuousLinearMap.inr ℝ (E n) (E n))
  have hD1_cont : ContDiffOn ℝ 1 D1 (ball (0, 0) ρ₁) := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ G.μ) (ball (0, 0) ρ₁) :=
      hμ2.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by decide)
    exact (ContinuousLinearMap.compL ℝ (E n) (E n × E n) (E n)
      |>.flip (ContinuousLinearMap.inl ℝ (E n) (E n))).contDiff.comp_contDiffOn hfd
  have hD2_cont : ContDiffOn ℝ 1 D2 (ball (0, 0) ρ₁) := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ G.μ) (ball (0, 0) ρ₁) :=
      hμ2.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by decide)
    exact (ContinuousLinearMap.compL ℝ (E n) (E n × E n) (E n)
      |>.flip (ContinuousLinearMap.inr ℝ (E n) (E n))).contDiff.comp_contDiffOn hfd
  have hD1_zero : D1 (0, 0) = ContinuousLinearMap.id ℝ (E n) := (hasFDerivAt_D1_D2_at_zero G).1
  have hD2_zero : D2 (0, 0) = ContinuousLinearMap.id ℝ (E n) := (hasFDerivAt_D1_D2_at_zero G).2
  have hf_contAt0 : ContinuousAt G.f 0 := G.hf_cont.continuousAt (Metric.ball_mem_nhds 0 G.hρ)
  have hι_contAt0 : ContinuousAt G.ι 0 := G.hι_an.continuousAt
  -- Choose r₁ > 0 small enough that f and ι stay inside ball 0 (ρ₁ / 4) and ‖D1 (0, f y) - id‖ ≤ 1/2
  have hD1_ev : ∀ᶠ y in 𝓝 (0 : E n),
      G.f y ∈ ball 0 (ρ₁ / 4) ∧ ‖D1 (0, G.f y) - ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 / 2 := by
    have h1 : ∀ᶠ y in 𝓝 (0 : E n), G.f y ∈ ball 0 (ρ₁ / 4) :=
      hf_contAt0.eventually (by rw [G.hf_zero]; exact Metric.ball_mem_nhds 0 (by positivity))
    have h2 : ContinuousAt (fun y => D1 (0, G.f y)) 0 := by
      have hD1_at0 : ContinuousAt D1 (0, G.f 0) := by
        rw [G.hf_zero]
        exact hD1_cont.continuousOn.continuousAt (Metric.ball_mem_nhds (0, 0) hρ₁)
      have hpair : ContinuousAt (fun y : E n => ((0 : E n), G.f y)) 0 :=
        continuousAt_const.prodMk hf_contAt0
      exact ContinuousAt.comp (g := D1) (f := fun y : E n => ((0 : E n), G.f y)) hD1_at0 hpair
    have h3 : ∀ᶠ y in 𝓝 (0 : E n), ‖D1 (0, G.f y) - ContinuousLinearMap.id ℝ (E n)‖ < 1 / 2 := by
      have := h2.eventually (Metric.ball_mem_nhds (D1 (0, G.f 0)) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [this] with y hy
      simpa [G.hf_zero, hD1_zero, Metric.mem_ball, dist_eq_norm] using hy
    filter_upwards [h1, h3] with y hy1 hy3
    exact ⟨hy1, hy3.le⟩
  obtain ⟨r_a, hr_a, hbr_a⟩ := Metric.mem_nhds_iff.mp hD1_ev
  obtain ⟨r_ι, hr_ι, hbr_ι⟩ := Metric.mem_nhds_iff.mp
    (hι_contAt0.eventually (by rw [G.hι_zero]; exact Metric.ball_mem_nhds 0 (by positivity : 0 < ρ₁ / 4)))
  set r₁ : ℝ := min (ρ₁ / 8) (min (r_a / 4) (r_ι / 4))
  have hr₁ : 0 < r₁ := by positivity
  have h4r₁ : 4 * r₁ ≤ ρ₁ / 2 := by
    have : r₁ ≤ ρ₁ / 8 := min_le_left _ _; linarith
  have hr₁_ra : 3 * r₁ < r_a := by
    have : r₁ ≤ r_a / 4 := le_trans (min_le_right _ _) (min_le_left _ _); linarith
  have hr₁_rι : 3 * r₁ < r_ι := by
    have : r₁ ≤ r_ι / 4 := le_trans (min_le_right _ _) (min_le_right _ _); linarith
  -- Construct normalized smooth bump ψ supported in ball 0 r₁
  let φ : ContDiffBump (0 : E n) := ⟨r₁ / 2, r₁, by positivity, by linarith⟩
  let ψ : E n → ℝ := φ.normed volume
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := φ.nonneg_normed
  have hψ_int1 : ∫ y in ball 0 r₁, ψ y = 1 := by
    have hsupp : Function.support ψ ⊆ ball 0 r₁ := by rw [φ.support_normed_eq]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact φ.integral_normed
    · intro y hy
      by_contra hne
      exact hy (hsupp hne)
  have hψ_contDiff : ContDiff ℝ 1 ψ := φ.contDiff_normed
  -- Choose r₀ > 0 small enough for change of variables and positive determinant on closedBall 0 (2*r₁)
  have hK_compact : IsCompact (closedBall (0 : E n) (2 * r₁)) := isCompact_closedBall 0 (2 * r₁)
  have hdet_pos : ∀ᶠ x in 𝓝 (0 : E n), ∀ z ∈ closedBall (0 : E n) (2 * r₁),
      0 < (D2 (G.ι x, z)).det ∧ G.μ (G.ι x, z) ∈ ball 0 (3 * r₁) := by
    have htube : ∀ z : E n, ∃ U V : Set (E n),
        z ∈ closedBall (0 : E n) (2 * r₁) →
          U ∈ 𝓝 (0 : E n) ∧ V ∈ 𝓝 z ∧ ∀ x ∈ U, ∀ w ∈ V,
            0 < (D2 (G.ι x, w)).det ∧ G.μ (G.ι x, w) ∈ ball 0 (3 * r₁) := by
      intro z
      by_cases hz : z ∈ closedBall (0 : E n) (2 * r₁)
      · have hz_ball : z ∈ ball (0 : E n) ρ₁ := by
          rw [Metric.mem_ball, dist_zero_right]
          have := Metric.mem_closedBall.mp hz; rw [dist_zero_right] at this; linarith only [this, h4r₁, hr₁]
        have hfst : ContinuousAt (fun q : E n × E n => G.ι q.1) (0, z) :=
          ContinuousAt.comp (g := G.ι) (f := Prod.fst) hι_contAt0 continuousAt_fst
        have hpair_at : ContinuousAt (fun q : E n × E n => (G.ι q.1, q.2)) (0, z) :=
          hfst.prodMk continuousAt_snd
        have h0z : ((0 : E n), z) ∈ ball ((0 : E n), (0 : E n)) ρ₁ := by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
          exact ⟨hρ₁, Metric.mem_ball.mp hz_ball⟩
        have hD2_at : ContinuousAt D2 (G.ι 0, z) := by
          rw [G.hι_zero]
          exact hD2_cont.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0z)
        have hdet_at : ContinuousAt (fun q : E n × E n => (D2 (G.ι q.1, q.2)).det) (0, z) := by
          have h1 : ContinuousAt (fun T : E n →L[ℝ] E n => T.det) (D2 (G.ι 0, z)) :=
            (contDiff_det_euclidean n).continuous.continuousAt
          have h2 : ContinuousAt (fun q : E n × E n => D2 (G.ι q.1, q.2)) (0, z) :=
            ContinuousAt.comp (g := D2) (f := fun q : E n × E n => (G.ι q.1, q.2)) hD2_at hpair_at
          exact ContinuousAt.comp (g := fun T : E n →L[ℝ] E n => T.det)
            (f := fun q : E n × E n => D2 (G.ι q.1, q.2)) h1 h2
        have hD2_0z : D2 (0, z) = ContinuousLinearMap.id ℝ (E n) := by
          have hμ_at : HasFDerivAt G.μ (fderiv ℝ G.μ (0, z)) (0, z) := (hμ_diff (0, z) h0z).hasFDerivAt
          have hcomp : HasFDerivAt (fun w : E n => G.μ (0, w)) (D2 (0, z)) z :=
            hμ_at.comp z ((hasFDerivAt_const (0 : E n) z).prodMk (hasFDerivAt_id z))
          have heq : (fun w : E n => G.μ (0, w)) =ᶠ[𝓝 z] id :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hρ₁_le hz_ball))
              (fun w hw => G.hμ_left_id w hw)
          exact (hcomp.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id z)
        have hdet_val : (D2 (G.ι 0, z)).det = 1 := by
          rw [G.hι_zero, hD2_0z]; exact LinearMap.det_id
        have hμ_at : ContinuousAt (fun q : E n × E n => G.μ (G.ι q.1, q.2)) (0, z) := by
          have h1 : ContinuousAt G.μ (G.ι 0, z) := by
            rw [G.hι_zero]; exact (hμ_diff (0, z) h0z).continuousAt
          exact ContinuousAt.comp (g := G.μ) (f := fun q : E n × E n => (G.ι q.1, q.2)) h1 hpair_at
        have hμ_val : G.μ (G.ι 0, z) ∈ ball 0 (3 * r₁) := by
          rw [G.hι_zero, G.hμ_left_id z (Metric.ball_subset_ball hρ₁_le hz_ball)]
          rw [Metric.mem_ball, dist_zero_right]
          have := Metric.mem_closedBall.mp hz; rw [dist_zero_right] at this; linarith only [this, hr₁]
        have hev1 : ∀ᶠ q in 𝓝 ((0 : E n), z), 0 < (D2 (G.ι q.1, q.2)).det :=
          hdet_at.eventually (by dsimp only; rw [hdet_val]; exact Ioi_mem_nhds zero_lt_one)
        have hev2 : ∀ᶠ q in 𝓝 ((0 : E n), z), G.μ (G.ι q.1, q.2) ∈ ball 0 (3 * r₁) :=
          hμ_at.eventually (Metric.isOpen_ball.mem_nhds hμ_val)
        rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev1 hev2
        obtain ⟨p1, hp1, q1, hq1, hpq1⟩ := hev1
        obtain ⟨p2, hp2, q2, hq2, hpq2⟩ := hev2
        refine ⟨{x | p1 x ∧ p2 x}, {w | q1 w ∧ q2 w}, fun _ =>
          ⟨Filter.inter_mem hp1 hp2, Filter.inter_mem hq1 hq2, fun x hx w hw =>
            ⟨hpq1 hx.1 hw.1, hpq2 hx.2 hw.2⟩⟩⟩
      · exact ⟨univ, univ, fun h => (hz h).elim⟩
    choose U V hUV using htube
    have hcov : closedBall (0 : E n) (2 * r₁) ⊆ ⋃ z ∈ closedBall (0 : E n) (2 * r₁), interior (V z) := by
      intro z hz
      exact Set.mem_biUnion hz (mem_interior_iff_mem_nhds.mpr (hUV z hz).2.1)
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK_compact.elim_finite_subcover_image
      (fun z _ => isOpen_interior) hcov
    have hU_mem : (⋂ z ∈ t, U z) ∈ 𝓝 (0 : E n) :=
      (Filter.biInter_mem ht_fin).mpr (fun z hz => (hUV z (ht_sub hz)).1)
    filter_upwards [hU_mem] with x hx z hz
    obtain ⟨z₀, hz₀t, hzz₀⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
    exact (hUV z₀ (ht_sub hz₀t)).2.2 x (Set.mem_iInter₂.mp hx z₀ hz₀t) z (interior_subset hzz₀)
  have hshift_ball : ∀ᶠ x in 𝓝 (0 : E n), ∀ y ∈ closedBall (0 : E n) r₁,
      G.μ (x, y) ∈ ball 0 (2 * r₁) := by
    have htube : ∀ y : E n, ∃ U V : Set (E n),
        y ∈ closedBall (0 : E n) r₁ →
          U ∈ 𝓝 (0 : E n) ∧ V ∈ 𝓝 y ∧ ∀ x ∈ U, ∀ w ∈ V, G.μ (x, w) ∈ ball 0 (2 * r₁) := by
      intro y
      by_cases hy : y ∈ closedBall (0 : E n) r₁
      · have hy_ball : y ∈ ball (0 : E n) ρ₁ := by
          rw [Metric.mem_ball, dist_zero_right]
          have := Metric.mem_closedBall.mp hy; rw [dist_zero_right] at this; linarith only [this, h4r₁, hr₁]
        have h0y : ((0 : E n), y) ∈ ball ((0 : E n), (0 : E n)) ρ₁ := by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
          exact ⟨hρ₁, Metric.mem_ball.mp hy_ball⟩
        have hμ_at : ContinuousAt G.μ (0, y) := (hμ_diff (0, y) h0y).continuousAt
        have hval : G.μ (0, y) ∈ ball 0 (2 * r₁) := by
          rw [G.hμ_left_id y (Metric.ball_subset_ball hρ₁_le hy_ball), Metric.mem_ball, dist_zero_right]
          have := Metric.mem_closedBall.mp hy; rw [dist_zero_right] at this; linarith only [this, hr₁]
        have hev : ∀ᶠ q in 𝓝 ((0 : E n), y), G.μ q ∈ ball 0 (2 * r₁) :=
          hμ_at.eventually (Metric.isOpen_ball.mem_nhds hval)
        rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
        obtain ⟨p1, hp1, q1, hq1, hpq⟩ := hev
        exact ⟨{x | p1 x}, {w | q1 w}, fun _ => ⟨hp1, hq1, fun x hx w hw => hpq hx hw⟩⟩
      · exact ⟨univ, univ, fun h => (hy h).elim⟩
    choose U V hUV using htube
    have hcov : closedBall (0 : E n) r₁ ⊆ ⋃ y ∈ closedBall (0 : E n) r₁, interior (V y) :=
      fun y hy => Set.mem_biUnion hy (mem_interior_iff_mem_nhds.mpr (hUV y hy).2.1)
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_closedBall (0 : E n) r₁).elim_finite_subcover_image
      (fun y _ => isOpen_interior) hcov
    have hU_mem : (⋂ y ∈ t, U y) ∈ 𝓝 (0 : E n) :=
      (Filter.biInter_mem ht_fin).mpr (fun y hy => (hUV y (ht_sub hy)).1)
    filter_upwards [hU_mem] with x hx y hy
    obtain ⟨y₀, hy₀t, hyy₀⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    exact (hUV y₀ (ht_sub hy₀t)).2.2 x (Set.mem_iInter₂.mp hx y₀ hy₀t) y (interior_subset hyy₀)
  obtain ⟨r₀, hr₀, hbr₀⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hdet_pos hshift_ball)
  set r₂ : ℝ := min (r₀ / 2) (r₁ / 2)
  have hr₂ : 0 < r₂ := by positivity
  -- Define Ψ and H
  let Ψ : E n → E n := fun w => ∫ y in ball 0 r₁, ψ y • G.μ (w, G.f y)
  let K : E n × E n → ℝ := fun p => (D2 (G.ι p.1, p.2)).det * ψ (G.μ (G.ι p.1, p.2))
  let H : E n → E n := fun x => ∫ z in ball 0 (2 * r₁), K (x, z) • G.f z
  -- Prove Ψ (G.f x) = H x for x ∈ ball 0 r₂
  have hΨH : ∀ x ∈ ball 0 r₂, Ψ (G.f x) = H x := by
    intro x hx
    have hxr₀ : x ∈ ball 0 r₀ := Metric.ball_subset_ball (by
      have : r₂ ≤ r₀ / 2 := min_le_left _ _; linarith) hx
    have hxr₁ : x ∈ ball 0 r₁ := Metric.ball_subset_ball (by
      have : r₂ ≤ r₁ / 2 := min_le_right _ _; linarith) hx
    have hxrρ : x ∈ ball 0 G.ρ := Metric.ball_subset_ball (by linarith) hxr₁
    have hιx_ball : G.ι x ∈ ball 0 (ρ₁ / 4) := hbr_ι (Metric.ball_subset_ball (by linarith) hxr₁)
    let S : E n → E n := fun z => G.μ (G.ι x, z)
    let U : Set (E n) := ball 0 (2 * r₁)
    have hS_fderiv : ∀ z ∈ U, HasFDerivWithinAt S (D2 (G.ι x, z)) U z := by
      intro z hz
      have hp : (G.ι x, z) ∈ ball ((0 : E n), (0 : E n)) ρ₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by have := Metric.mem_ball.mp hιx_ball; linarith,
               by have := Metric.mem_ball.mp hz; linarith⟩
      have h1 : HasFDerivAt G.μ (fderiv ℝ G.μ (G.ι x, z)) (G.ι x, z) := (hμ_diff _ hp).hasFDerivAt
      have h2 : HasFDerivAt S (D2 (G.ι x, z)) z :=
        h1.comp z ((hasFDerivAt_const (G.ι x) z).prodMk (hasFDerivAt_id z))
      exact h2.hasFDerivWithinAt
    have hS_inj : Set.InjOn S U := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hz₁ρ : z₁ ∈ ball 0 G.ρ := Metric.ball_subset_ball (by linarith) hz₁
      have hz₂ρ : z₂ ∈ ball 0 G.ρ := Metric.ball_subset_ball (by linarith) hz₂
      have h1 := G.hμ_inv_right x hxrρ z₁ hz₁ρ
      have h2 := G.hμ_inv_right x hxrρ z₂ hz₂ρ
      calc z₁ = G.μ (x, S z₁) := h1.symm
        _ = G.μ (x, S z₂) := by rw [heq]
        _ = z₂ := h2
    have hcov_ball : ball 0 r₁ ⊆ S '' U := by
      intro y hy
      have hy_cl : y ∈ closedBall 0 r₁ := Metric.ball_subset_closedBall hy
      have hzU : G.μ (x, y) ∈ U := (hbr₀ hxr₀).2 y hy_cl
      refine ⟨G.μ (x, y), hzU, ?_⟩
      exact G.hμ_inv_left x hxrρ y (Metric.ball_subset_ball (by linarith) hy)
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      Metric.isOpen_ball.measurableSet hS_fderiv hS_inj (fun y => ψ y • G.f (G.μ (x, y)))
    have hS_cont : ContinuousOn S U := fun z hz => (hS_fderiv z hz).continuousWithinAt
    have hSU_meas : NullMeasurableSet (S '' U) volume :=
      (Metric.isOpen_ball.measurableSet.image_of_continuousOn_injOn hS_cont hS_inj).nullMeasurableSet
    have hLHS : ∫ y in S '' U, ψ y • G.f (G.μ (x, y)) = Ψ (G.f x) := by
      have heq1 : ∫ y in S '' U, ψ y • G.f (G.μ (x, y)) = ∫ y in ball 0 r₁, ψ y • G.f (G.μ (x, y)) := by
        apply MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hSU_meas hcov_ball
        filter_upwards with y hy
        have hy_not : y ∉ Function.support ψ := by rw [φ.support_normed_eq]; exact hy.2
        simp [Function.notMem_support.mp hy_not]
      rw [heq1]
      apply MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro y hy
      dsimp only
      rw [G.hf_hom x hxrρ y (Metric.ball_subset_ball (by linarith only [h4r₁, hr₁, hρ₁_le]) hy)]
    have hRHS : ∫ z in U, |(D2 (G.ι x, z)).det| • (ψ (S z) • G.f (G.μ (x, S z))) = H x := by
      apply MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro z hz
      have hz_cl : z ∈ closedBall 0 (2 * r₁) := Metric.ball_subset_closedBall hz
      have hdet_gt : 0 < (D2 (G.ι x, z)).det := ((hbr₀ hxr₀).1 z hz_cl).1
      dsimp only
      rw [abs_of_pos hdet_gt, G.hμ_inv_right x hxrρ z (Metric.ball_subset_ball (by linarith only [h4r₁, hr₁, hρ₁_le]) hz),
        smul_smul]
    rw [← hLHS, hchg, hRHS]
  -- Step A: HasFDerivAt H H' 0
  have hH_diff : DifferentiableAt ℝ H 0 := by
    have hK_c1 : ContDiffOn ℝ 1 K (ball 0 (3 * r₂ / 2) ×ˢ ball 0 (5 * r₁ / 2)) := by
      have hι_c1 : ContDiffOn ℝ 1 G.ι (ball 0 (3 * r₂ / 2)) :=
        (hι2.of_le (by decide)).mono (Metric.ball_subset_ball (by
          have : r₂ ≤ r₁ / 2 := min_le_right _ _; linarith only [this, h4r₁, hr₁]))
      have hpair : ContDiffOn ℝ 1 (fun p : E n × E n => (G.ι p.1, p.2))
          (ball 0 (3 * r₂ / 2) ×ˢ ball 0 (5 * r₁ / 2)) :=
        (hι_c1.comp contDiffOn_fst (fun p hp => hp.1)).prodMk contDiffOn_snd
      have hmaps : MapsTo (fun p : E n × E n => (G.ι p.1, p.2))
          (ball 0 (3 * r₂ / 2) ×ˢ ball 0 (5 * r₁ / 2)) (ball (0, 0) ρ₁) := by
        intro p hp
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hr2_r1 : r₂ ≤ r₁ / 2 := min_le_right _ _
        have hp1 : p.1 ∈ ball 0 r_ι := Metric.ball_subset_ball (by linarith only [hr2_r1, hr₁_rι, hr₁]) hp.1
        have hιp_mem : G.ι p.1 ∈ ball 0 (ρ₁ / 4) := hbr_ι hp1
        have hιp := Metric.mem_ball.mp hιp_mem
        have hp2 := Metric.mem_ball.mp hp.2
        exact ⟨by linarith only [hιp, hρ₁], by linarith only [hp2, h4r₁, hr₁]⟩
      have h1 : ContDiffOn ℝ 1 (fun p : E n × E n => (D2 (G.ι p.1, p.2)).det)
          (ball 0 (3 * r₂ / 2) ×ˢ ball 0 (5 * r₁ / 2)) :=
        ((contDiff_det_euclidean n).of_le (by decide)).comp_contDiffOn (hD2_cont.comp hpair hmaps)
      have h2 : ContDiffOn ℝ 1 (fun p : E n × E n => ψ (G.μ (G.ι p.1, p.2)))
          (ball 0 (3 * r₂ / 2) ×ˢ ball 0 (5 * r₁ / 2)) :=
        hψ_contDiff.comp_contDiffOn ((hμ2.of_le (by decide)).comp hpair hmaps)
      exact h1.mul h2
    have hK_c1_sub : ContDiffOn ℝ 1 K (closedBall 0 r₂ ×ˢ closedBall 0 (2 * r₁)) :=
      hK_c1.mono (Set.prod_mono (Metric.closedBall_subset_ball (by linarith))
        (Metric.closedBall_subset_ball (by linarith)))
    let Kx : E n × E n → (E n →L[ℝ] ℝ) := fun p =>
      (fderiv ℝ K p).comp (ContinuousLinearMap.inl ℝ (E n) (E n))
    have hKx_cont : ContinuousOn Kx (closedBall 0 r₂ ×ˢ closedBall 0 (2 * r₁)) := by
      have hfd : ContinuousOn (fderiv ℝ K) (ball 0 (3 * r₂ / 2) ×ˢ ball 0 (5 * r₁ / 2)) :=
        hK_c1.continuousOn_fderiv_of_isOpen (Metric.isOpen_ball.prod Metric.isOpen_ball) le_rfl
      have hsub : closedBall (0 : E n) r₂ ×ˢ closedBall (0 : E n) (2 * r₁) ⊆
          ball (0 : E n) (3 * r₂ / 2) ×ˢ ball (0 : E n) (5 * r₁ / 2) :=
        Set.prod_mono (Metric.closedBall_subset_ball (by linarith only [hr₂]))
          (Metric.closedBall_subset_ball (by linarith only [hr₁]))
      exact ((ContinuousLinearMap.compL ℝ (E n) (E n × E n) ℝ
        |>.flip (ContinuousLinearMap.inl ℝ (E n) (E n))).continuous.comp_continuousOn (hfd.mono hsub))
    obtain ⟨M_K, hMK⟩ := ((isCompact_closedBall (0 : E n) r₂).prod hK_compact).exists_bound_of_continuousOn hKx_cont
    obtain ⟨M_f, hMf⟩ := hK_compact.exists_bound_of_continuousOn
      (G.hf_cont.mono (Metric.closedBall_subset_ball (by linarith)))
    set M : ℝ := max 0 M_K * max 0 M_f
    have hM_nn : 0 ≤ M := by positivity
    let μU : Measure (E n) := volume.restrict (ball 0 (2 * r₁))
    have : IsFiniteMeasure μU := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    have hK_fderiv : ∀ x ∈ ball 0 r₂, ∀ z ∈ ball 0 (2 * r₁),
        HasFDerivAt (fun x' => K (x', z) • G.f z) ((Kx (x, z)).smulRight (G.f z)) x := by
      intro x hx z hz
      have hp : (x, z) ∈ ball 0 (3 * r₂ / 2) ×ˢ ball 0 (5 * r₁ / 2) :=
        ⟨Metric.ball_subset_ball (by linarith) hx, Metric.ball_subset_ball (by linarith) hz⟩
      have hKd : HasFDerivAt K (fderiv ℝ K (x, z)) (x, z) :=
        (hK_c1.differentiableOn (by decide) (x, z) hp).differentiableAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hp) |>.hasFDerivAt
      have hKxd : HasFDerivAt (fun x' => K (x', z)) (Kx (x, z)) x := by
        have hpair : HasFDerivAt (fun x' : E n => (x', z)) (ContinuousLinearMap.inl ℝ (E n) (E n)) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
        exact HasFDerivAt.comp x (g := K) (f := fun x' : E n => (x', z)) hKd hpair
      exact hKxd.smul_const (G.f z)
    have hres := hasFDerivAt_integral_of_dominated_loc_of_lip
      (μ := μU) (s := ball 0 r₂) (x₀ := 0) (bound := fun _ => M)
      (F := fun x z => K (x, z) • G.f z) (F' := fun z => (Kx (0, z)).smulRight (G.f z))
      (Metric.ball_mem_nhds 0 hr₂)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₂) fun x hx => by
        refine (ContinuousOn.aestronglyMeasurable ?_ Metric.isOpen_ball.measurableSet)
        have h1 : ContinuousOn (fun z => K (x, z)) (ball 0 (2 * r₁)) :=
          hK_c1_sub.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            (fun z hz => ⟨Metric.ball_subset_closedBall hx, Metric.ball_subset_closedBall hz⟩)
        exact h1.smul (G.hf_cont.mono (Metric.ball_subset_ball (by linarith))))
      (by
        have hcont : ContinuousOn (fun z => K (0, z) • G.f z) (closedBall 0 (2 * r₁)) := by
          have h1 : ContinuousOn (fun z => K (0, z)) (closedBall 0 (2 * r₁)) :=
            hK_c1_sub.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
              (fun z hz => ⟨Metric.mem_closedBall_self hr₂.le, hz⟩)
          exact h1.smul (G.hf_cont.mono (Metric.closedBall_subset_ball (by linarith)))
        exact (hcont.integrableOn_compact hK_compact).mono_set Metric.ball_subset_closedBall)
      (by
        refine ContinuousOn.aestronglyMeasurable ?_ Metric.isOpen_ball.measurableSet
        have h1 : ContinuousOn (fun z => Kx (0, z)) (ball 0 (2 * r₁)) :=
          hKx_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun z hz => ⟨Metric.mem_closedBall_self hr₂.le, Metric.ball_subset_closedBall hz⟩)
        have h2 : ContinuousOn G.f (ball 0 (2 * r₁)) :=
          G.hf_cont.mono (Metric.ball_subset_ball (by linarith))
        have hsmul : Continuous (fun p : (E n →L[ℝ] ℝ) × E n => p.1.smulRight p.2) :=
          (ContinuousLinearMap.smulRightL ℝ (E n) (E n)).continuous₂
        exact hsmul.comp_continuousOn (h1.prodMk h2))
      (by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
        have hconv := convex_ball (0 : E n) r₂
        refine hconv.lipschitzOnWith_of_nnnorm_fderiv_le
          (fun x hx => (hK_fderiv x hx z hz).differentiableAt) ?_
        intro x hx
        rw [(hK_fderiv x hx z hz).fderiv]
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg hM_nn]
        have h1 : ‖(Kx (x, z)).smulRight (G.f z)‖ ≤ ‖Kx (x, z)‖ * ‖G.f z‖ :=
          le_of_eq (ContinuousLinearMap.norm_smulRight_apply _ _)
        have h2 : ‖Kx (x, z)‖ ≤ max 0 M_K :=
          (hMK (x, z) ⟨Metric.ball_subset_closedBall hx, Metric.ball_subset_closedBall hz⟩).trans (le_max_right _ _)
        have h3 : ‖G.f z‖ ≤ max 0 M_f :=
          (hMf z (Metric.ball_subset_closedBall hz)).trans (le_max_right _ _)
        exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (le_max_left _ _)))
      (integrable_const M)
      (by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
        exact hK_fderiv 0 (Metric.mem_ball_self hr₂) z hz)
    exact hres.2.differentiableAt
  -- Step B: HasStrictFDerivAt Ψ (Ψ' 0) 0 with Ψ' 0 invertible
  let Ψ' : E n → (E n →L[ℝ] E n) := fun w => ∫ y in ball 0 r₁, ψ y • D1 (w, G.f y)
  have hsub_prod : closedBall (0 : E n) (ρ₁ / 3) ×ˢ closedBall (0 : E n) (ρ₁ / 3) ⊆
      ball ((0 : E n), (0 : E n)) ρ₁ := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by have := Metric.mem_closedBall.mp hp.1; linarith only [this, hρ₁],
           by have := Metric.mem_closedBall.mp hp.2; linarith only [this, hρ₁]⟩
  have hΨ_fderiv : ∀ w ∈ ball 0 (ρ₁ / 4), HasFDerivAt Ψ (Ψ' w) w := by
    obtain ⟨M_D1, hMD1⟩ := ((isCompact_closedBall (0 : E n) (ρ₁ / 3)).prod
      (isCompact_closedBall (0 : E n) (ρ₁ / 3))).exists_bound_of_continuousOn
      (hD1_cont.continuousOn.mono hsub_prod)
    obtain ⟨M_ψ, hMψ⟩ := (isCompact_closedBall (0 : E n) r₁).exists_bound_of_continuousOn
      hψ_contDiff.continuous.continuousOn
    set M := max 0 M_ψ * max 0 M_D1
    have hM_nn : 0 ≤ M := by positivity
    let μB : Measure (E n) := volume.restrict (ball 0 r₁)
    have : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hterm_diff : ∀ w ∈ ball 0 (ρ₁ / 3), ∀ y ∈ ball 0 r₁,
        HasFDerivAt (fun w' => ψ y • G.μ (w', G.f y)) (ψ y • D1 (w, G.f y)) w := by
      intro w hw y hy
      have hfy : G.f y ∈ ball 0 (ρ₁ / 4) := (hbr_a (Metric.ball_subset_ball (by linarith) hy)).1
      have hp : (w, G.f y) ∈ ball ((0 : E n), (0 : E n)) ρ₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by have := Metric.mem_ball.mp hw; linarith,
               by have := Metric.mem_ball.mp hfy; linarith⟩
      have h1 : HasFDerivAt G.μ (fderiv ℝ G.μ (w, G.f y)) (w, G.f y) := (hμ_diff _ hp).hasFDerivAt
      have h2 : HasFDerivAt (fun w' => G.μ (w', G.f y)) (D1 (w, G.f y)) w := by
        have hpair : HasFDerivAt (fun w' : E n => (w', G.f y)) (ContinuousLinearMap.inl ℝ (E n) (E n)) w :=
          (hasFDerivAt_id w).prodMk (hasFDerivAt_const (G.f y) w)
        exact HasFDerivAt.comp w (g := G.μ) (f := fun w' : E n => (w', G.f y)) h1 hpair
      exact h2.const_smul (ψ y)
    intro w hw
    have hw_ball : w ∈ ball (0 : E n) (ρ₁ / 3) := Metric.ball_subset_ball (by linarith only [hρ₁]) hw
    have hres := hasFDerivAt_integral_of_dominated_loc_of_lip
      (μ := μB) (s := ball 0 (ρ₁ / 3)) (x₀ := w) (bound := fun _ => M)
      (F := fun w' y => ψ y • G.μ (w', G.f y)) (F' := fun y => ψ y • D1 (w, G.f y))
      (Metric.isOpen_ball.mem_nhds hw_ball)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball)
        fun w' hw' => by
          refine ContinuousOn.aestronglyMeasurable ?_ Metric.isOpen_ball.measurableSet
          have hf_on : ContinuousOn G.f (ball 0 r₁) := G.hf_cont.mono (Metric.ball_subset_ball (by linarith only [h4r₁, hr₁, hρ₁_le]))
          have hpair : ContinuousOn (fun y => (w', G.f y)) (ball 0 r₁) := continuousOn_const.prodMk hf_on
          have hmaps : MapsTo (fun y => (w', G.f y)) (ball 0 r₁) (ball (0, 0) ρ₁) := by
            intro y hy
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            have hfy := Metric.mem_ball.mp (hbr_a (Metric.ball_subset_ball (by linarith only [hr₁_ra, hr₁]) hy)).1
            have hw'd := Metric.mem_ball.mp hw'
            exact ⟨by linarith only [hw'd, hρ₁], by linarith only [hfy, hρ₁]⟩
          exact hψ_contDiff.continuous.continuousOn.smul (hμ2.continuousOn.comp hpair hmaps))
      (by
        have hcont : ContinuousOn (fun y => ψ y • G.μ (w, G.f y)) (closedBall 0 r₁) := by
          have hf_on : ContinuousOn G.f (closedBall 0 r₁) :=
            G.hf_cont.mono (Metric.closedBall_subset_ball (by linarith))
          have hpair : ContinuousOn (fun y => (w, G.f y)) (closedBall 0 r₁) := continuousOn_const.prodMk hf_on
          have hmaps : MapsTo (fun y => (w, G.f y)) (closedBall 0 r₁) (ball (0, 0) ρ₁) := by
            intro y hy
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            have hfy := Metric.mem_ball.mp (hbr_a (Metric.closedBall_subset_ball (by linarith) hy)).1
            exact ⟨by have := Metric.mem_ball.mp hw; linarith, by linarith⟩
          exact hψ_contDiff.continuous.continuousOn.smul (hμ2.continuousOn.comp hpair hmaps)
        exact (hcont.integrableOn_compact (isCompact_closedBall 0 r₁)).mono_set Metric.ball_subset_closedBall)
      (by
        refine ContinuousOn.aestronglyMeasurable ?_ Metric.isOpen_ball.measurableSet
        have hf_on : ContinuousOn G.f (ball 0 r₁) := G.hf_cont.mono (Metric.ball_subset_ball (by linarith))
        have hpair : ContinuousOn (fun y => (w, G.f y)) (ball 0 r₁) := continuousOn_const.prodMk hf_on
        have hmaps : MapsTo (fun y => (w, G.f y)) (ball 0 r₁) (ball (0, 0) ρ₁) := by
          intro y hy
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          have hfy := Metric.mem_ball.mp (hbr_a (Metric.ball_subset_ball (by linarith) hy)).1
          exact ⟨by have := Metric.mem_ball.mp hw; linarith, by linarith⟩
        exact hψ_contDiff.continuous.continuousOn.smul (hD1_cont.continuousOn.comp hpair hmaps))
      (by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
        refine (convex_ball (0 : E n) (ρ₁ / 3)).lipschitzOnWith_of_nnnorm_fderiv_le
          (fun w' hw' => (hterm_diff w' hw' y hy).differentiableAt) ?_
        intro w' hw'
        rw [(hterm_diff w' hw' y hy).fderiv]
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg hM_nn, norm_smul]
        have h1 : ‖ψ y‖ ≤ max 0 M_ψ := (hMψ y (Metric.ball_subset_closedBall hy)).trans (le_max_right _ _)
        have hfy : G.f y ∈ closedBall 0 (ρ₁ / 3) :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith)
            (hbr_a (Metric.ball_subset_ball (by linarith) hy)).1)
        have h2 : ‖D1 (w', G.f y)‖ ≤ max 0 M_D1 :=
          (hMD1 (w', G.f y) ⟨Metric.ball_subset_closedBall hw', hfy⟩).trans (le_max_right _ _)
        exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_left _ _))
      (integrable_const M)
      (by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
        exact hterm_diff w (Metric.ball_subset_ball (by linarith) hw) y hy)
    exact hres.2
  have hΨ'_cont : ContinuousAt Ψ' 0 := by
    obtain ⟨M_D1, hMD1⟩ := ((isCompact_closedBall (0 : E n) (ρ₁ / 3)).prod
      (isCompact_closedBall (0 : E n) (ρ₁ / 3))).exists_bound_of_continuousOn
      (hD1_cont.continuousOn.mono hsub_prod)
    obtain ⟨M_ψ, hMψ⟩ := (isCompact_closedBall (0 : E n) r₁).exists_bound_of_continuousOn
      hψ_contDiff.continuous.continuousOn
    set M := max 0 M_ψ * max 0 M_D1
    let μB : Measure (E n) := volume.restrict (ball 0 r₁)
    have : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine MeasureTheory.continuousAt_of_dominated (μ := μB)
      (F := fun w y => ψ y • D1 (w, G.f y)) (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · filter_upwards [Metric.ball_mem_nhds 0 (by positivity : 0 < ρ₁ / 3)] with w hw
      refine ContinuousOn.aestronglyMeasurable ?_ Metric.isOpen_ball.measurableSet
      have hf_on : ContinuousOn G.f (ball 0 r₁) := G.hf_cont.mono (Metric.ball_subset_ball (by linarith))
      have hpair : ContinuousOn (fun y => (w, G.f y)) (ball 0 r₁) := continuousOn_const.prodMk hf_on
      have hmaps : MapsTo (fun y => (w, G.f y)) (ball 0 r₁) (ball (0, 0) ρ₁) := by
        intro y hy
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hfy := Metric.mem_ball.mp (hbr_a (Metric.ball_subset_ball (by linarith) hy)).1
        exact ⟨by have := Metric.mem_ball.mp hw; linarith, by linarith⟩
      exact hψ_contDiff.continuous.continuousOn.smul (hD1_cont.continuousOn.comp hpair hmaps)
    · filter_upwards [Metric.ball_mem_nhds 0 (by positivity : 0 < ρ₁ / 3)] with w hw
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      rw [norm_smul]
      have h1 : ‖ψ y‖ ≤ max 0 M_ψ := (hMψ y (Metric.ball_subset_closedBall hy)).trans (le_max_right _ _)
      have hfy : G.f y ∈ closedBall 0 (ρ₁ / 3) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith)
          (hbr_a (Metric.ball_subset_ball (by linarith) hy)).1)
      have h2 : ‖D1 (w, G.f y)‖ ≤ max 0 M_D1 :=
        (hMD1 (w, G.f y) ⟨Metric.ball_subset_closedBall hw, hfy⟩).trans (le_max_right _ _)
      exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_left _ _)
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      have hfy : G.f y ∈ ball 0 (ρ₁ / 4) := (hbr_a (Metric.ball_subset_ball (by linarith) hy)).1
      have hp : ((0 : E n), G.f y) ∈ ball ((0 : E n), (0 : E n)) ρ₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
        exact ⟨hρ₁, by have := Metric.mem_ball.mp hfy; linarith⟩
      have h1 : ContinuousAt (fun w => D1 (w, G.f y)) 0 :=
        ContinuousAt.comp (g := D1) (f := fun w : E n => (w, G.f y))
          (hD1_cont.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp))
          (continuousAt_id.prodMk continuousAt_const)
      exact (continuousAt_const (y := ψ y)).smul h1
  have hΨ_strict : HasStrictFDerivAt Ψ (Ψ' 0) 0 :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity : 0 < ρ₁ / 4)) hΨ_fderiv)
      hΨ'_cont
  -- Show ‖id - Ψ' 0‖ ≤ 1/2 < 1 so Ψ' 0 is invertible
  have hΨ'_unit : IsUnit (Ψ' 0) := by
    have hnorm : ‖ContinuousLinearMap.id ℝ (E n) - Ψ' 0‖ < 1 := by
      have hid_eq : ContinuousLinearMap.id ℝ (E n) =
          ∫ y in ball 0 r₁, ψ y • ContinuousLinearMap.id ℝ (E n) := by
        rw [integral_smul_const, hψ_int1, one_smul]
      have hint1 : IntegrableOn (fun y => ψ y • ContinuousLinearMap.id ℝ (E n)) (ball 0 r₁) volume :=
        (φ.integrable_normed.integrableOn).smul_const _
      have hint2 : IntegrableOn (fun y => ψ y • D1 (0, G.f y)) (ball 0 r₁) volume := by
        have hcont : ContinuousOn (fun y => ψ y • D1 (0, G.f y)) (closedBall 0 r₁) := by
          have hf_on : ContinuousOn G.f (closedBall 0 r₁) :=
            G.hf_cont.mono (Metric.closedBall_subset_ball (by linarith))
          have hpair : ContinuousOn (fun y => ((0 : E n), G.f y)) (closedBall 0 r₁) :=
            continuousOn_const.prodMk hf_on
          have hmaps : MapsTo (fun y => ((0 : E n), G.f y)) (closedBall 0 r₁) (ball (0, 0) ρ₁) := by
            intro y hy
            rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
            have hfy := Metric.mem_ball.mp (hbr_a (Metric.closedBall_subset_ball (by linarith) hy)).1
            exact ⟨hρ₁, by linarith⟩
          exact hψ_contDiff.continuous.continuousOn.smul (hD1_cont.continuousOn.comp hpair hmaps)
        exact (hcont.integrableOn_compact (isCompact_closedBall 0 r₁)).mono_set Metric.ball_subset_closedBall
      have hsub : ContinuousLinearMap.id ℝ (E n) - Ψ' 0 =
          ∫ y in ball 0 r₁, ψ y • (ContinuousLinearMap.id ℝ (E n) - D1 (0, G.f y)) := by
        conv_lhs => rw [hid_eq]
        rw [← MeasureTheory.integral_sub hint1 hint2]
        apply MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        intro y _; dsimp only; rw [smul_sub]
      rw [hsub]
      have hle : ‖∫ y in ball 0 r₁, ψ y • (ContinuousLinearMap.id ℝ (E n) - D1 (0, G.f y))‖ ≤
          ∫ y in ball 0 r₁, (1 / 2 : ℝ) * ψ y := by
        calc ‖∫ y in ball 0 r₁, ψ y • (ContinuousLinearMap.id ℝ (E n) - D1 (0, G.f y))‖
            ≤ ∫ y in ball 0 r₁, ‖ψ y • (ContinuousLinearMap.id ℝ (E n) - D1 (0, G.f y))‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ y in ball 0 r₁, (1 / 2 : ℝ) * ψ y := by
              apply MeasureTheory.setIntegral_mono_on
                ((hint1.sub hint2).congr_fun (fun y _ => (smul_sub (ψ y) _ _).symm) Metric.isOpen_ball.measurableSet |>.norm)
                (φ.integrable_normed.integrableOn.const_mul (1 / 2)) Metric.isOpen_ball.measurableSet
              intro y hy
              rw [norm_smul, Real.norm_of_nonneg (hψ_nonneg y), norm_sub_rev]
              have hle2 := (hbr_a (Metric.ball_subset_ball (by linarith) hy)).2
              have hnn := hψ_nonneg y
              nlinarith
      rw [MeasureTheory.integral_const_mul, hψ_int1, mul_one] at hle
      linarith
    have hu := isUnit_one_sub_of_norm_lt_one hnorm
    simpa [ContinuousLinearMap.one_def] using hu
  -- Invert Ψ locally via HasStrictFDerivAt.localInverse and deduce HasFDerivAt f A 0
  let uΨ : (E n →L[ℝ] E n)ˣ := hΨ'_unit.unit
  let eΨ : E n ≃L[ℝ] E n := ContinuousLinearEquiv.ofUnit uΨ
  have heΨ : (eΨ : E n →L[ℝ] E n) = Ψ' 0 := rfl
  have hΨ_strict' : HasStrictFDerivAt Ψ (eΨ : E n →L[ℝ] E n) 0 := by rwa [heΨ]
  let Ψ_inv := hΨ_strict'.localInverse Ψ eΨ 0
  have hinv_diff : DifferentiableAt ℝ Ψ_inv (Ψ 0) := hΨ_strict'.to_localInverse.hasFDerivAt.differentiableAt
  have hH0 : H 0 = Ψ 0 := by
    have := hΨH 0 (Metric.mem_ball_self hr₂)
    rw [G.hf_zero] at this; exact this.symm
  have hf_eq : G.f =ᶠ[𝓝 0] (Ψ_inv ∘ H) := by
    have h1 : ∀ᶠ x in 𝓝 (0 : E n), Ψ_inv (Ψ (G.f x)) = G.f x :=
      hf_contAt0.eventually (by rw [G.hf_zero]; exact hΨ_strict'.eventually_left_inverse)
    have h2 : ∀ᶠ x in 𝓝 (0 : E n), Ψ (G.f x) = H x :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₂) hΨH
    filter_upwards [h1, h2] with x hx1 hx2
    change G.f x = Ψ_inv (H x)
    rw [← hx2, hx1]
  have hcomp_diff : DifferentiableAt ℝ (Ψ_inv ∘ H) 0 :=
    (hH0.symm ▸ hinv_diff).comp 0 hH_diff
  exact ⟨fderiv ℝ (Ψ_inv ∘ H) 0, hcomp_diff.hasFDerivAt.congr_of_eventuallyEq hf_eq⟩


/- ### Part 2: `ContDiffAt ℝ 1 G.f 0` from `HasFDerivAt G.f A 0` -/

private lemma contDiffAt_one_of_local_hom {n : ℕ} (G : LocalAnalyticGroupHom n) :
    ContDiffAt ℝ 1 G.f 0 := by
  obtain ⟨A, hA⟩ := hasFDerivAt_zero_of_local_hom G
  let D2 : E n × E n → (E n →L[ℝ] E n) :=
    fun p => (fderiv ℝ G.μ p).comp (ContinuousLinearMap.inr ℝ (E n) (E n))
  let L : E n → (E n →L[ℝ] E n) := fun w => D2 (w, 0)
  let R : E n → (E n →L[ℝ] E n) := fun x => D2 (G.ι x, x)
  have hD2_an : AnalyticAt ℝ D2 (0, 0) :=
    (ContinuousLinearMap.compL ℝ (E n) (E n × E n) (E n)
      |>.flip (ContinuousLinearMap.inr ℝ (E n) (E n))).analyticAt _ |>.comp G.hμ_an.fderiv
  have hL_an : AnalyticAt ℝ L 0 := by
    have hp : AnalyticAt ℝ (fun w : E n => (w, (0 : E n))) 0 := analyticAt_id.prod analyticAt_const
    exact hD2_an.comp (f := fun w : E n => (w, (0 : E n))) hp
  have hR_an : AnalyticAt ℝ R 0 := by
    have hpair : AnalyticAt ℝ (fun x : E n => (G.ι x, x)) 0 := G.hι_an.prod analyticAt_id
    have hD2' : AnalyticAt ℝ D2 (G.ι 0, 0) := by rwa [G.hι_zero]
    exact AnalyticAt.comp (g := D2) (f := fun x : E n => (G.ι x, x)) hD2' hpair
  obtain ⟨ρ₁, hρ₁, hρ₁_le, hμ2, _⟩ := exists_radius_contDiffOn G
  have hμ_diff : ∀ p ∈ ball (0, 0) ρ₁, DifferentiableAt ℝ G.μ p := fun p hp =>
    (hμ2.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by norm_num)
  have hf_cont0 : ContinuousAt G.f 0 := G.hf_cont.continuousAt (Metric.ball_mem_nhds 0 G.hρ)
  have hderiv_ev : ∀ᶠ x in 𝓝 (0 : E n),
      HasFDerivAt G.f ((L (G.f x)).comp (A.comp (R x))) x := by
    have h1 : ∀ᶠ x in 𝓝 (0 : E n), x ∈ ball 0 (ρ₁ / 2) := Metric.ball_mem_nhds 0 (by positivity)
    have h2 : ∀ᶠ x in 𝓝 (0 : E n), G.ι x ∈ ball 0 (ρ₁ / 2) :=
      G.hι_an.continuousAt.eventually (by rw [G.hι_zero]; exact Metric.ball_mem_nhds 0 (by positivity))
    have h3 : ∀ᶠ x in 𝓝 (0 : E n), G.f x ∈ ball 0 (ρ₁ / 2) :=
      hf_cont0.eventually (by rw [G.hf_zero]; exact Metric.ball_mem_nhds 0 (by positivity))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hxρ : x ∈ ball 0 G.ρ := Metric.ball_subset_ball (by linarith) hx1
    have h0ρ : (0 : E n) ∈ ball 0 G.ρ := Metric.mem_ball_self G.hρ
    have hx_inv : G.μ (G.ι x, x) = 0 := calc
      G.μ (G.ι x, x) = G.μ (G.ι x, G.μ (x, 0)) := by rw [G.hμ_right_id x hxρ]
      _ = 0 := G.hμ_inv_left x hxρ 0 h0ρ
    have hμ_inv_pt : (G.ι x, x) ∈ ball ((0 : E n), (0 : E n)) ρ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by have := Metric.mem_ball.mp hx2; linarith,
             by have := Metric.mem_ball.mp hx1; linarith⟩
    have hstep1 : HasFDerivAt (fun u => G.μ (G.ι x, u)) (R x) x :=
      (hμ_diff _ hμ_inv_pt).hasFDerivAt.comp x ((hasFDerivAt_const (G.ι x) x).prodMk (hasFDerivAt_id x))
    have hstep2 : HasFDerivAt (fun u => G.f (G.μ (G.ι x, u))) (A.comp (R x)) x := by
      have hA' : HasFDerivAt G.f A (G.μ (G.ι x, x)) := by rwa [hx_inv]
      exact hA'.comp x hstep1
    have hμ_fx_pt : (G.f x, (0 : E n)) ∈ ball ((0 : E n), (0 : E n)) ρ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨by have := Metric.mem_ball.mp hx3; linarith, hρ₁⟩
    have hstep3 : HasFDerivAt (fun w => G.μ (G.f x, w)) (L (G.f x)) (G.f (G.μ (G.ι x, x))) := by
      rw [hx_inv, G.hf_zero]
      exact (hμ_diff _ hμ_fx_pt).hasFDerivAt.comp 0
        ((hasFDerivAt_const (G.f x) 0).prodMk (hasFDerivAt_id 0))
    have hcomp : HasFDerivAt (fun u => G.μ (G.f x, G.f (G.μ (G.ι x, u))))
        ((L (G.f x)).comp (A.comp (R x))) x :=
      HasFDerivAt.comp x (g := fun w => G.μ (G.f x, w)) (f := fun u => G.f (G.μ (G.ι x, u)))
        hstep3 hstep2
    have heq : G.f =ᶠ[𝓝 x] fun u => G.μ (G.f x, G.f (G.μ (G.ι x, u))) := by
      have h1_ev : ∀ᶠ u in 𝓝 x, u ∈ ball 0 G.ρ := Metric.isOpen_ball.mem_nhds hxρ
      have h2_ev : ∀ᶠ u in 𝓝 x, G.μ (G.ι x, u) ∈ ball 0 G.ρ :=
        hstep1.continuousAt.eventually (by dsimp only; rw [hx_inv]; exact Metric.ball_mem_nhds 0 G.hρ)
      filter_upwards [h1_ev, h2_ev] with u hu1 hu2
      rw [← G.hf_hom x hxρ (G.μ (G.ι x, u)) hu2, G.hμ_inv_right x hxρ u hu1]
    exact hcomp.congr_of_eventuallyEq heq
  have hf'_contOn : ∃ u ∈ 𝓝 (0 : E n),
      ContinuousOn (fun x => (L (G.f x)).comp (A.comp (R x))) u := by
    obtain ⟨uL, huL, hL_co⟩ := contDiffAt_zero.mp (hL_an.contDiffAt (n := 0))
    obtain ⟨uR, huR, hR_co⟩ := contDiffAt_zero.mp (hR_an.contDiffAt (n := 0))
    have hf_uL : ∀ᶠ x in 𝓝 (0 : E n), G.f x ∈ uL :=
      hf_cont0.eventually (by rwa [G.hf_zero])
    have hu_mem : ball (0 : E n) G.ρ ∩ uR ∩ G.f ⁻¹' uL ∈ 𝓝 (0 : E n) :=
      Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds 0 G.hρ) huR) hf_uL
    refine ⟨ball (0 : E n) G.ρ ∩ uR ∩ G.f ⁻¹' uL, hu_mem, ?_⟩
    have hLf_co : ContinuousOn (fun x => L (G.f x)) (ball (0 : E n) G.ρ ∩ uR ∩ G.f ⁻¹' uL) :=
      hL_co.comp (G.hf_cont.mono (Set.inter_subset_left.trans Set.inter_subset_left))
        (fun x hx => hx.2)
    have hAR_co : ContinuousOn (fun x => A.comp (R x)) (ball (0 : E n) G.ρ ∩ uR ∩ G.f ⁻¹' uL) :=
      (ContinuousLinearMap.compL ℝ (E n) (E n) (E n) A).continuous.comp_continuousOn
        (hR_co.mono (Set.inter_subset_left.trans Set.inter_subset_right))
    exact hLf_co.mul hAR_co
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨fun x => (L (G.f x)).comp (A.comp (R x)),
    ⟨{x | HasFDerivAt G.f ((L (G.f x)).comp (A.comp (R x))) x}, hderiv_ev, fun _ hx => hx⟩,
    contDiffAt_zero.mpr hf'_contOn⟩

/- ### Part 3: Product local analytic group and Cartan's C¹ theorem for `L₁ →* L₂` -/

private noncomputable def pairEquiv (a b : ℕ) : (E a × E b) ≃L[ℝ] E (a + b) :=
  let eFin : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let eLin : (E a × E b) ≃ₗ[ℝ] E (a + b) :=
    { toFun := fun p => (EuclideanSpace.equiv (Fin (a + b)) ℝ).symm
        (fun i => Sum.elim (fun j => p.1 j) (fun k => p.2 k) (eFin.symm i))
      invFun := fun u =>
        ((EuclideanSpace.equiv (Fin a) ℝ).symm (fun j => u (eFin (Sum.inl j))),
         (EuclideanSpace.equiv (Fin b) ℝ).symm (fun k => u (eFin (Sum.inr k))))
      map_add' := fun p q => by
        ext i
        cases h : eFin.symm i <;> simp [h]
      map_smul' := fun r p => by
        ext i
        cases h : eFin.symm i <;> simp [h]
      left_inv := fun p => by
        ext i <;> simp
      right_inv := fun u => by
        ext i
        cases h : eFin.symm i with
        | inl j =>
          have hij : eFin (Sum.inl j) = i := by rw [← h, eFin.apply_symm_apply]
          simp [h, hij]
        | inr k =>
          have hik : eFin (Sum.inr k) = i := by rw [← h, eFin.apply_symm_apply]
          simp [h, hik] }
  eLin.toContinuousLinearEquiv

private lemma chart_mul_analyticAt (n : ℕ) (L : Type) [Group L] [TopologicalSpace L]
    [ChartedSpace (E n) L] [LieGroup (𝓡 n) ω L] :
    let e := chartAt (E n) (1 : L)
    let c := e 1
    AnalyticAt ℝ (fun p : E n × E n => e (e.symm (p.1 + c) * e.symm (p.2 + c)) - c) (0, 0) := by
  intro e c
  have hmul : ContMDiffAt ((𝓡 n).prod (𝓡 n)) (𝓡 n) ω (fun p : L × L => p.1 * p.2) (1, 1) :=
    (contMDiff_mul (𝓡 n) ω).contMDiffAt
  rw [contMDiffAt_iff] at hmul
  have hcd : ContDiffAt ℝ ω (fun p : E n × E n => e (e.symm p.1 * e.symm p.2)) (c, c) := by
    have h2 := hmul.2
    have hrange : range ((𝓡 n).prod (𝓡 n)) = Set.univ := by simp [modelWithCornersSelf_coe]
    rw [hrange, contDiffWithinAt_univ] at h2
    have hfn : (↑(extChartAt (𝓡 n) ((1 : L) * 1)) ∘ (fun p : L × L => p.1 * p.2) ∘
        ↑(extChartAt ((𝓡 n).prod (𝓡 n)) ((1 : L), (1 : L))).symm) =
        fun p : E n × E n => e (e.symm p.1 * e.symm p.2) := by
      ext p
      simp only [mul_one, Function.comp_apply, extChartAt_prod, PartialEquiv.prod_symm,
        PartialEquiv.prod_coe, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id_eq, e]
    have hpt : extChartAt ((𝓡 n).prod (𝓡 n)) ((1 : L), (1 : L)) (1, 1) = (c, c) := by
      simp [e, c]
    rw [hfn, hpt] at h2
    exact h2
  have han : AnalyticAt ℝ (fun p : E n × E n => e (e.symm p.1 * e.symm p.2)) (c, c) := by
    rw [← analyticWithinAt_univ, ← contDiffWithinAt_omega_iff_analyticWithinAt, contDiffWithinAt_univ]
    exact hcd
  have hshift : AnalyticAt ℝ (fun p : E n × E n => (p.1 + c, p.2 + c)) (0, 0) :=
    (analyticAt_fst.add analyticAt_const).prod (analyticAt_snd.add analyticAt_const)
  have han' : AnalyticAt ℝ (fun p : E n × E n => e (e.symm p.1 * e.symm p.2))
      ((fun p : E n × E n => (p.1 + c, p.2 + c)) (0, 0)) := by simpa using han
  exact (AnalyticAt.comp (g := fun p : E n × E n => e (e.symm p.1 * e.symm p.2))
    (f := fun p : E n × E n => (p.1 + c, p.2 + c)) han' hshift).sub analyticAt_const

private lemma chart_inv_analyticAt (n : ℕ) (L : Type) [Group L] [TopologicalSpace L]
    [ChartedSpace (E n) L] [LieGroup (𝓡 n) ω L] :
    let e := chartAt (E n) (1 : L)
    let c := e 1
    AnalyticAt ℝ (fun v : E n => e (e.symm (v + c))⁻¹ - c) 0 := by
  intro e c
  have hinv : ContMDiffAt (𝓡 n) (𝓡 n) ω (fun x : L => x⁻¹) 1 :=
    (contMDiff_inv (𝓡 n) ω).contMDiffAt
  rw [contMDiffAt_iff] at hinv
  have hcd : ContDiffAt ℝ ω (fun v : E n => e (e.symm v)⁻¹) c := by
    have h2 := hinv.2
    rw [show range (𝓡 n) = Set.univ by simp [modelWithCornersSelf_coe], contDiffWithinAt_univ] at h2
    have hfn : (↑(extChartAt (𝓡 n) (1 : L)⁻¹) ∘ (fun x : L => x⁻¹) ∘ ↑(extChartAt (𝓡 n) (1 : L)).symm) =
        fun v : E n => e (e.symm v)⁻¹ := by
      ext v
      simp only [inv_one, Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, e]
    have hpt : extChartAt (𝓡 n) (1 : L) 1 = c := by simp [e, c]
    rw [hfn, hpt] at h2
    exact h2
  have han : AnalyticAt ℝ (fun v : E n => e (e.symm v)⁻¹) c := by
    rw [← analyticWithinAt_univ, ← contDiffWithinAt_omega_iff_analyticWithinAt, contDiffWithinAt_univ]
    exact hcd
  have han' : AnalyticAt ℝ (fun v : E n => e (e.symm v)⁻¹) ((fun v : E n => v + c) 0) := by
    simpa using han
  have hsh : AnalyticAt ℝ (fun v : E n => v + c) 0 := analyticAt_id.add analyticAt_const
  exact (AnalyticAt.comp (g := fun v : E n => e (e.symm v)⁻¹)
    (f := fun v : E n => v + c) han' hsh).sub analyticAt_const

set_option maxHeartbeats 400000 in
private lemma contMDiffAt_one_of_continuous_hom (a b : ℕ) (L₁ L₂ : Type)
    [TopologicalSpace L₁] [Group L₁] [T2Space L₁]
    [ChartedSpace (E a) L₁] [LieGroup (𝓡 a) ω L₁]
    [TopologicalSpace L₂] [Group L₂] [T2Space L₂]
    [ChartedSpace (E b) L₂] [LieGroup (𝓡 b) ω L₂]
    (f : L₁ →* L₂) (hf : Continuous f) :
    ContMDiffAt (𝓡 a) (𝓡 b) 1 f 1 := by
  have : IsTopologicalGroup L₁ := topologicalGroup_of_lieGroup (𝓡 a) ω
  have : IsTopologicalGroup L₂ := topologicalGroup_of_lieGroup (𝓡 b) ω
  let e₁ : OpenPartialHomeomorph L₁ (E a) := chartAt (E a) (1 : L₁)
  let c₁ : E a := e₁ 1
  let toC₁ : L₁ → E a := fun x => e₁ x - c₁
  let fromC₁ : E a → L₁ := fun v => e₁.symm (v + c₁)
  let e₂ : OpenPartialHomeomorph L₂ (E b) := chartAt (E b) (1 : L₂)
  let c₂ : E b := e₂ 1
  let toC₂ : L₂ → E b := fun y => e₂ y - c₂
  let fromC₂ : E b → L₂ := fun w => e₂.symm (w + c₂)
  have h1_src₁ : (1 : L₁) ∈ e₁.source := mem_chart_source (E a) (1 : L₁)
  have hc_tgt₁ : c₁ ∈ e₁.target := e₁.map_source h1_src₁
  have hfrom0₁ : fromC₁ 0 = 1 := by simp [fromC₁, c₁, e₁.left_inv h1_src₁]
  have hto1₁ : toC₁ 1 = 0 := by simp [toC₁, c₁]
  have h1_src₂ : (1 : L₂) ∈ e₂.source := mem_chart_source (E b) (1 : L₂)
  have hc_tgt₂ : c₂ ∈ e₂.target := e₂.map_source h1_src₂
  have hfrom0₂ : fromC₂ 0 = 1 := by simp [fromC₂, c₂, e₂.left_inv h1_src₂]
  have hto1₂ : toC₂ 1 = 0 := by simp [toC₂, c₂]
  let Φ : (E a × E b) ≃L[ℝ] E (a + b) := pairEquiv a b
  let π₁ : E (a + b) →L[ℝ] E a := (ContinuousLinearMap.fst ℝ (E a) (E b)).comp Φ.symm.toContinuousLinearMap
  let π₂ : E (a + b) →L[ℝ] E b := (ContinuousLinearMap.snd ℝ (E a) (E b)).comp Φ.symm.toContinuousLinearMap
  let μ₁ : E a × E a → E a := fun p => toC₁ (fromC₁ p.1 * fromC₁ p.2)
  let ι₁ : E a → E a := fun v => toC₁ (fromC₁ v)⁻¹
  let μ₂ : E b × E b → E b := fun p => toC₂ (fromC₂ p.1 * fromC₂ p.2)
  let ι₂ : E b → E b := fun w => toC₂ (fromC₂ w)⁻¹
  let f_loc : E a → E b := fun v => toC₂ (f (fromC₁ v))
  let μ : E (a + b) × E (a + b) → E (a + b) := fun p =>
    Φ (μ₁ (π₁ p.1, π₁ p.2), μ₂ (π₂ p.1, π₂ p.2))
  let ι : E (a + b) → E (a + b) := fun u => Φ (ι₁ (π₁ u), ι₂ (π₂ u))
  let F : E (a + b) → E (a + b) := fun u => Φ (0, f_loc (π₁ u))
  have hμ₁_an : AnalyticAt ℝ μ₁ (0, 0) := chart_mul_analyticAt a L₁
  have hι₁_an : AnalyticAt ℝ ι₁ 0 := chart_inv_analyticAt a L₁
  have hμ₂_an : AnalyticAt ℝ μ₂ (0, 0) := chart_mul_analyticAt b L₂
  have hι₂_an : AnalyticAt ℝ ι₂ 0 := chart_inv_analyticAt b L₂
  have hμ_an : AnalyticAt ℝ μ (0, 0) := by
    let p1L : E (a + b) × E (a + b) →L[ℝ] E a × E a :=
      (π₁.comp (ContinuousLinearMap.fst ℝ (E (a + b)) (E (a + b)))).prod
        (π₁.comp (ContinuousLinearMap.snd ℝ (E (a + b)) (E (a + b))))
    let p2L : E (a + b) × E (a + b) →L[ℝ] E b × E b :=
      (π₂.comp (ContinuousLinearMap.fst ℝ (E (a + b)) (E (a + b)))).prod
        (π₂.comp (ContinuousLinearMap.snd ℝ (E (a + b)) (E (a + b))))
    have hm₁ : AnalyticAt ℝ (fun p : E (a + b) × E (a + b) => μ₁ (p1L p)) (0, 0) :=
      AnalyticAt.comp (g := μ₁) (f := p1L) (by simpa [p1L] using hμ₁_an) (p1L.analyticAt (0, 0))
    have hm₂ : AnalyticAt ℝ (fun p : E (a + b) × E (a + b) => μ₂ (p2L p)) (0, 0) :=
      AnalyticAt.comp (g := μ₂) (f := p2L) (by simpa [p2L] using hμ₂_an) (p2L.analyticAt (0, 0))
    exact (Φ.toContinuousLinearMap.analyticAt _).comp (hm₁.prod hm₂)
  have hι_an : AnalyticAt ℝ ι 0 := by
    have hi₁ : AnalyticAt ℝ (fun u : E (a + b) => ι₁ (π₁ u)) 0 :=
      AnalyticAt.comp (g := ι₁) (f := π₁) (by simpa using hι₁_an) (π₁.analyticAt 0)
    have hi₂ : AnalyticAt ℝ (fun u : E (a + b) => ι₂ (π₂ u)) 0 :=
      AnalyticAt.comp (g := ι₂) (f := π₂) (by simpa using hι₂_an) (π₂.analyticAt 0)
    exact (Φ.toContinuousLinearMap.analyticAt _).comp (hi₁.prod hi₂)
  have hfrom₁_contAt : ContinuousAt fromC₁ 0 :=
    ContinuousAt.comp (g := e₁.symm) (f := fun v : E a => v + c₁)
      (by simpa using e₁.continuousOn_invFun.continuousAt (e₁.open_target.mem_nhds hc_tgt₁))
      (continuousAt_id.add continuousAt_const)
  have hfrom₂_contAt : ContinuousAt fromC₂ 0 :=
    ContinuousAt.comp (g := e₂.symm) (f := fun w : E b => w + c₂)
      (by simpa using e₂.continuousOn_invFun.continuousAt (e₂.open_target.mem_nhds hc_tgt₂))
      (continuousAt_id.add continuousAt_const)
  have hsmall : ∀ᶠ u in 𝓝 (0 : E (a + b)),
      (π₁ u + c₁ ∈ e₁.target ∧ fromC₁ (π₁ u) ∈ e₁.source ∧ (fromC₁ (π₁ u))⁻¹ ∈ e₁.source ∧
        f (fromC₁ (π₁ u)) ∈ e₂.source) ∧
      (π₂ u + c₂ ∈ e₂.target ∧ fromC₂ (π₂ u) ∈ e₂.source ∧ (fromC₂ (π₂ u))⁻¹ ∈ e₂.source) := by
    have hc1 : ContinuousAt (fun u => fromC₁ (π₁ u)) 0 :=
      ContinuousAt.comp (g := fromC₁) (f := π₁) (by simpa using hfrom₁_contAt) π₁.continuous.continuousAt
    have hc2 : ContinuousAt (fun u => fromC₂ (π₂ u)) 0 :=
      ContinuousAt.comp (g := fromC₂) (f := π₂) (by simpa using hfrom₂_contAt) π₂.continuous.continuousAt
    have ha1 : ∀ᶠ u in 𝓝 (0 : E (a + b)), π₁ u + c₁ ∈ e₁.target :=
      (π₁.continuous.continuousAt.add continuousAt_const).eventually
        (by simpa using e₁.open_target.mem_nhds hc_tgt₁)
    have ha2 : ∀ᶠ u in 𝓝 (0 : E (a + b)), fromC₁ (π₁ u) ∈ e₁.source :=
      hc1.eventually (by simp [hfrom0₁]; exact e₁.open_source.mem_nhds h1_src₁)
    have ha3 : ∀ᶠ u in 𝓝 (0 : E (a + b)), (fromC₁ (π₁ u))⁻¹ ∈ e₁.source :=
      hc1.inv.eventually (by simp [hfrom0₁]; exact e₁.open_source.mem_nhds h1_src₁)
    have ha4 : ∀ᶠ u in 𝓝 (0 : E (a + b)), f (fromC₁ (π₁ u)) ∈ e₂.source :=
      (ContinuousAt.comp (g := f) (f := fun u => fromC₁ (π₁ u)) hf.continuousAt hc1).eventually
        (by simp [hfrom0₁]; exact e₂.open_source.mem_nhds h1_src₂)
    have hb1 : ∀ᶠ u in 𝓝 (0 : E (a + b)), π₂ u + c₂ ∈ e₂.target :=
      (π₂.continuous.continuousAt.add continuousAt_const).eventually
        (by simpa using e₂.open_target.mem_nhds hc_tgt₂)
    have hb2 : ∀ᶠ u in 𝓝 (0 : E (a + b)), fromC₂ (π₂ u) ∈ e₂.source :=
      hc2.eventually (by simp [hfrom0₂]; exact e₂.open_source.mem_nhds h1_src₂)
    have hb3 : ∀ᶠ u in 𝓝 (0 : E (a + b)), (fromC₂ (π₂ u))⁻¹ ∈ e₂.source :=
      hc2.inv.eventually (by simp [hfrom0₂]; exact e₂.open_source.mem_nhds h1_src₂)
    filter_upwards [ha1, ha2, ha3, ha4, hb1, hb2, hb3] with u ha1 ha2 ha3 ha4 hb1 hb2 hb3
    exact ⟨⟨ha1, ha2, ha3, ha4⟩, ⟨hb1, hb2, hb3⟩⟩
  have hmul_small : ∀ᶠ p in 𝓝 ((0 : E (a + b)), (0 : E (a + b))),
      (fromC₁ (π₁ p.1) * fromC₁ (π₁ p.2) ∈ e₁.source ∧
        (fromC₁ (π₁ p.1))⁻¹ * fromC₁ (π₁ p.2) ∈ e₁.source) ∧
      (fromC₂ (π₂ p.1) * fromC₂ (π₂ p.2) ∈ e₂.source ∧
        (fromC₂ (π₂ p.1))⁻¹ * fromC₂ (π₂ p.2) ∈ e₂.source) := by
    let q11 : E (a + b) × E (a + b) →L[ℝ] E a :=
      π₁.comp (ContinuousLinearMap.fst ℝ (E (a + b)) (E (a + b)))
    let q12 : E (a + b) × E (a + b) →L[ℝ] E a :=
      π₁.comp (ContinuousLinearMap.snd ℝ (E (a + b)) (E (a + b)))
    let q21 : E (a + b) × E (a + b) →L[ℝ] E b :=
      π₂.comp (ContinuousLinearMap.fst ℝ (E (a + b)) (E (a + b)))
    let q22 : E (a + b) × E (a + b) →L[ℝ] E b :=
      π₂.comp (ContinuousLinearMap.snd ℝ (E (a + b)) (E (a + b)))
    have hc11 : ContinuousAt (fun p : E (a + b) × E (a + b) => fromC₁ (π₁ p.1)) (0, 0) :=
      ContinuousAt.comp (g := fromC₁) (f := q11)
        (show ContinuousAt fromC₁ (q11 (0, 0)) by rw [show q11 (0, 0) = 0 from map_zero q11]; exact hfrom₁_contAt)
        q11.continuous.continuousAt
    have hc12 : ContinuousAt (fun p : E (a + b) × E (a + b) => fromC₁ (π₁ p.2)) (0, 0) :=
      ContinuousAt.comp (g := fromC₁) (f := q12)
        (show ContinuousAt fromC₁ (q12 (0, 0)) by rw [show q12 (0, 0) = 0 from map_zero q12]; exact hfrom₁_contAt)
        q12.continuous.continuousAt
    have hc21 : ContinuousAt (fun p : E (a + b) × E (a + b) => fromC₂ (π₂ p.1)) (0, 0) :=
      ContinuousAt.comp (g := fromC₂) (f := q21)
        (show ContinuousAt fromC₂ (q21 (0, 0)) by rw [show q21 (0, 0) = 0 from map_zero q21]; exact hfrom₂_contAt)
        q21.continuous.continuousAt
    have hc22 : ContinuousAt (fun p : E (a + b) × E (a + b) => fromC₂ (π₂ p.2)) (0, 0) :=
      ContinuousAt.comp (g := fromC₂) (f := q22)
        (show ContinuousAt fromC₂ (q22 (0, 0)) by rw [show q22 (0, 0) = 0 from map_zero q22]; exact hfrom₂_contAt)
        q22.continuous.continuousAt
    have h1 : ∀ᶠ p in 𝓝 ((0 : E (a + b)), (0 : E (a + b))), fromC₁ (π₁ p.1) * fromC₁ (π₁ p.2) ∈ e₁.source :=
      (hc11.mul hc12).eventually (by simp [hfrom0₁]; exact e₁.open_source.mem_nhds h1_src₁)
    have h2 : ∀ᶠ p in 𝓝 ((0 : E (a + b)), (0 : E (a + b))), (fromC₁ (π₁ p.1))⁻¹ * fromC₁ (π₁ p.2) ∈ e₁.source :=
      (hc11.inv.mul hc12).eventually (by simp [hfrom0₁]; exact e₁.open_source.mem_nhds h1_src₁)
    have h3 : ∀ᶠ p in 𝓝 ((0 : E (a + b)), (0 : E (a + b))), fromC₂ (π₂ p.1) * fromC₂ (π₂ p.2) ∈ e₂.source :=
      (hc21.mul hc22).eventually (by simp [hfrom0₂]; exact e₂.open_source.mem_nhds h1_src₂)
    have h4 : ∀ᶠ p in 𝓝 ((0 : E (a + b)), (0 : E (a + b))), (fromC₂ (π₂ p.1))⁻¹ * fromC₂ (π₂ p.2) ∈ e₂.source :=
      (hc21.inv.mul hc22).eventually (by simp [hfrom0₂]; exact e₂.open_source.mem_nhds h1_src₂)
    filter_upwards [h1, h2, h3, h4] with p h1 h2 h3 h4
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  obtain ⟨r₁, hr₁, hbr₁⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨r₂, hr₂, hbr₂⟩ := Metric.mem_nhds_iff.mp hmul_small
  set ρ : ℝ := min r₁ r₂
  have hρ : 0 < ρ := by positivity
  have hfrom_to₁ : ∀ x ∈ e₁.source, fromC₁ (toC₁ x) = x := fun x hx => by
    simp only [fromC₁, toC₁, sub_add_cancel]; exact e₁.left_inv hx
  have hfrom_to₂ : ∀ y ∈ e₂.source, fromC₂ (toC₂ y) = y := fun y hy => by
    simp only [fromC₂, toC₂, sub_add_cancel]; exact e₂.left_inv hy
  have hto_from₁ : ∀ u ∈ ball (0 : E (a + b)) ρ, toC₁ (fromC₁ (π₁ u)) = π₁ u := fun u hu => by
    have hvt := (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hu)).1.1
    simp only [toC₁, fromC₁, e₁.right_inv hvt, add_sub_cancel_right]
  have hto_from₂ : ∀ u ∈ ball (0 : E (a + b)) ρ, toC₂ (fromC₂ (π₂ u)) = π₂ u := fun u hu => by
    have hvt := (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hu)).2.1
    simp only [toC₂, fromC₂, e₂.right_inv hvt, add_sub_cancel_right]
  have hπ₁Φ : ∀ p : E a × E b, π₁ (Φ p) = p.1 := fun p => by simp [π₁]
  have hπ₂Φ : ∀ p : E a × E b, π₂ (Φ p) = p.2 := fun p => by simp [π₂]
  have hΦπ : ∀ u : E (a + b), Φ (π₁ u, π₂ u) = u := fun u => by simp [π₁, π₂]
  have hpair_r₂ : ∀ x ∈ ball (0 : E (a + b)) ρ, ∀ y ∈ ball (0 : E (a + b)) ρ,
      (x, y) ∈ ball ((0 : E (a + b)), (0 : E (a + b))) r₂ := fun x hx y hy => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hx),
           Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hy)⟩
  let G : LocalAnalyticGroupHom (a + b) :=
    { μ := μ, ι := ι, f := F, ρ := ρ, hρ := hρ
      hμ_an := hμ_an, hι_an := hι_an
      hf_cont := by
        intro u hu
        have h1 : ContinuousAt (fun v => fromC₁ (π₁ v)) u := by
          have hvt := (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hu)).1.1
          exact ContinuousAt.comp (g := e₁.symm) (f := fun v => π₁ v + c₁)
            (e₁.continuousOn_invFun.continuousAt (e₁.open_target.mem_nhds hvt))
            (π₁.continuous.continuousAt.add continuousAt_const)
        have h2 : ContinuousAt (fun v => f (fromC₁ (π₁ v))) u :=
          ContinuousAt.comp (g := f) (f := fun v => fromC₁ (π₁ v)) hf.continuousAt h1
        have h3 : ContinuousAt toC₂ (f (fromC₁ (π₁ u))) :=
          (e₂.continuousOn_toFun.continuousAt
            (e₂.open_source.mem_nhds (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hu)).1.2.2.2)).sub
            continuousAt_const
        have h4 : ContinuousAt (fun v => f_loc (π₁ v)) u :=
          ContinuousAt.comp (g := toC₂) (f := fun v => f (fromC₁ (π₁ v))) h3 h2
        exact (Φ.continuous.continuousAt.comp (continuousAt_const.prodMk h4)).continuousWithinAt
      hf_zero := by simp [F, f_loc, π₁, hfrom0₁, hto1₂]
      hι_zero := by simp [ι, ι₁, ι₂, π₁, π₂, hfrom0₁, hfrom0₂, hto1₁, hto1₂]
      hμ_left_id := fun y hy => by
        simp only [μ, μ₁, μ₂, map_zero, hfrom0₁, hfrom0₂, one_mul]
        rw [hto_from₁ y hy, hto_from₂ y hy, hΦπ]
      hμ_right_id := fun x hx => by
        simp only [μ, μ₁, μ₂, map_zero, hfrom0₁, hfrom0₂, mul_one]
        rw [hto_from₁ x hx, hto_from₂ x hx, hΦπ]
      hμ_assoc := fun x hx y hy z hz => by
        simp only [μ, hπ₁Φ, hπ₂Φ, μ₁, μ₂]
        rw [hfrom_to₁ _ (hbr₂ (hpair_r₂ y hy z hz)).1.1,
            hfrom_to₁ _ (hbr₂ (hpair_r₂ x hx y hy)).1.1, mul_assoc,
            hfrom_to₂ _ (hbr₂ (hpair_r₂ y hy z hz)).2.1,
            hfrom_to₂ _ (hbr₂ (hpair_r₂ x hx y hy)).2.1, mul_assoc]
      hμ_inv_left := fun x hx y hy => by
        simp only [μ, ι, hπ₁Φ, hπ₂Φ, μ₁, μ₂, ι₁, ι₂]
        rw [hfrom_to₁ _ (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hx)).1.2.2.1,
            hfrom_to₁ _ (hbr₂ (hpair_r₂ x hx y hy)).1.1, inv_mul_cancel_left, hto_from₁ y hy,
            hfrom_to₂ _ (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hx)).2.2.2,
            hfrom_to₂ _ (hbr₂ (hpair_r₂ x hx y hy)).2.1, inv_mul_cancel_left, hto_from₂ y hy, hΦπ]
      hμ_inv_right := fun x hx z hz => by
        simp only [μ, ι, hπ₁Φ, hπ₂Φ, μ₁, μ₂, ι₁, ι₂]
        rw [hfrom_to₁ _ (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hx)).1.2.2.1,
            hfrom_to₁ _ (hbr₂ (hpair_r₂ x hx z hz)).1.2, mul_inv_cancel_left, hto_from₁ z hz,
            hfrom_to₂ _ (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hx)).2.2.2,
            hfrom_to₂ _ (hbr₂ (hpair_r₂ x hx z hz)).2.2, mul_inv_cancel_left, hto_from₂ z hz, hΦπ]
      hf_hom := fun x hx y hy => by
        simp only [F, μ, hπ₁Φ, hπ₂Φ, f_loc, μ₁, μ₂, hfrom0₁, mul_one, hto1₁]
        rw [hfrom_to₁ _ (hbr₂ (hpair_r₂ x hx y hy)).1.1, map_mul,
            hfrom_to₂ _ (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hx)).1.2.2.2,
            hfrom_to₂ _ (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hy)).1.2.2.2] }
  have hF_c1 : ContDiffAt ℝ 1 F 0 := contDiffAt_one_of_local_hom G
  have hf_loc_c1 : ContDiffAt ℝ 1 f_loc 0 := by
    let ιL : E a →L[ℝ] E (a + b) := Φ.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (E a) (E b))
    have hcomp : ContDiffAt ℝ 1 (fun v : E a => π₂ (F (ιL v))) 0 := by
      have h1 : ContDiffAt ℝ 1 (fun v : E a => F (ιL v)) 0 :=
        ContDiffAt.comp (0 : E a) (g := F) (f := ιL)
          (by rw [show ιL 0 = 0 from map_zero ιL]; exact hF_c1) (ιL.contDiff.contDiffAt)
      exact (π₂.contDiff.contDiffAt).comp 0 h1
    have heq : (fun v : E a => π₂ (F (ιL v))) = f_loc := by
      ext v
      simp [F, ιL, π₁, π₂]
    rwa [heq] at hcomp
  rw [contMDiffAt_iff]
  refine ⟨hf.continuousAt, ?_⟩
  rw [show range (𝓡 a) = Set.univ by simp [modelWithCornersSelf_coe], contDiffWithinAt_univ]
  have hchart_eq : (extChartAt (𝓡 b) (f 1) ∘ f ∘ (extChartAt (𝓡 a) (1 : L₁)).symm) =
      fun v : E a => f_loc (v - c₁) + c₂ := by
    ext v
    simp only [Function.comp_apply, map_one, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, f_loc, toC₂, fromC₁,
      e₁, e₂, c₁, c₂, sub_add_cancel]
  have hpt : extChartAt (𝓡 a) (1 : L₁) 1 = c₁ := by
    simp [extChartAt, OpenPartialHomeomorph.extend, e₁, c₁]
  rw [hchart_eq, hpt]
  have hf_loc_c1' : ContDiffAt ℝ 1 f_loc ((fun v : E a => v - c₁) c₁) := by simpa using hf_loc_c1
  have hsub : ContDiffAt ℝ 1 (fun v : E a => v - c₁) c₁ := contDiffAt_id.sub contDiffAt_const
  exact (ContDiffAt.comp c₁ (g := f_loc) (f := fun v : E a => v - c₁) hf_loc_c1' hsub).add contDiffAt_const

end Hilbert5R1H3

open scoped Manifold ContDiff in
theorem stepH1 : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b L₁ L₂ _ _ _ _ _ _ _ _ _ _ _ _ f hf g
  have h1 : ContMDiffAt (𝓡 a) (𝓡 b) 1 f 1 :=
    Hilbert5R1H3.contMDiffAt_one_of_continuous_hom a b L₁ L₂ f hf
  have hcomp : ContMDiffAt (𝓡 a) (𝓡 b) 1 ((fun y : L₂ => f g * y) ∘ f ∘ (fun x : L₁ => g⁻¹ * x)) g := by
    have hL : ContMDiffAt (𝓡 a) (𝓡 a) 1 (fun x : L₁ => g⁻¹ * x) g :=
      (contMDiff_mul_left (I := 𝓡 a) (n := ω)).contMDiffAt.of_le (by simp)
    have hR : ContMDiffAt (𝓡 b) (𝓡 b) 1 (fun y : L₂ => f g * y) (f (g⁻¹ * g)) :=
      (contMDiff_mul_left (I := 𝓡 b) (n := ω)).contMDiffAt.of_le (by simp)
    have hmid : ContMDiffAt (𝓡 a) (𝓡 b) 1 f (g⁻¹ * g) := by simpa using h1
    exact hR.comp g (hmid.comp g hL)
  have heq : ((fun y : L₂ => f g * y) ∘ f ∘ (fun x : L₁ => g⁻¹ * x)) = f := by
    ext x
    simp only [Function.comp_apply, map_mul, map_inv, mul_inv_cancel_left]
  rwa [heq] at hcomp







/-!
# A surjective `C¹` homomorphism of Lie groups of the same dimension is locally injective

AI-assisted: written with Claude Code.

Step H2 of the reduction Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2.R1.

Mathematics: the global rank theorem for Lie group homomorphisms (J. M. Lee, Introduction to
Smooth Manifolds, 2nd ed., Theorem 7.5 and Theorem 4.14, numbers from memory), proved here
through Sard's theorem in equal dimension (A. Sard, Bull. Amer. Math. Soc. 48 (1942), 883-890;
Mathlib, `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`) and the inverse
function theorem (Mathlib, `ContDiffAt.toOpenPartialHomeomorph`).

Fix a chart `ψ` of the target group. Countably many chart domains cover the sigma-compact source.
If the coordinate expressions of `f` had singular derivative at every point, each of their images
would be Lebesgue null by Sard, so the nonempty open set `ψ.target`, which is covered by countably
many of these images because `f` is onto, would be null. Hence some coordinate expression has
invertible derivative at some point, and `f` is injective on a neighbourhood `V` of the
corresponding point `m₀` of the source group. Since `f` is a homomorphism, it is then injective on
the neighbourhood `m₀⁻¹ V` of the identity. (The same Sard-type covering argument, with Hausdorff
dimension, proves step H2 of the sibling reduction, PR 59366.)
-/

open Set Topology MeasureTheory
open scoped Manifold ContDiff

theorem stepH2 : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro d L₁ L₂ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf hsurj
  have : IsManifold (𝓡 d) 1 L₁ := IsManifold.of_le (n := ω) le_top
  have : IsManifold (𝓡 d) 1 L₂ := IsManifold.of_le (n := ω) le_top
  have : IsTopologicalGroup L₁ := topologicalGroup_of_lieGroup (𝓡 d) ω
  set ψ := extChartAt (𝓡 d) (1 : L₂) with hψ
  -- countably many chart domains cover the source group
  obtain ⟨s, hsc, hsU⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : L₁ => (chartAt (EuclideanSpace ℝ (Fin d)) x).source)
    (fun x => chart_source_mem_nhds _ x)
  let S : L₁ → Set (EuclideanSpace ℝ (Fin d)) := fun x =>
    (extChartAt (𝓡 d) x).target ∩ (extChartAt (𝓡 d) x).symm ⁻¹' (f ⁻¹' ψ.source)
  let g : L₁ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x =>
    ψ ∘ f ∘ (extChartAt (𝓡 d) x).symm
  have hSopen : ∀ x, IsOpen (S x) := fun x =>
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      ((isOpen_extChartAt_source (1 : L₂)).preimage hf.continuous)
  -- the chart image of the target group is covered by the images of the coordinate expressions
  have hcov : ψ.target ⊆ ⋃ x ∈ s, g x '' S x := by
    intro w hw
    obtain ⟨m, hm⟩ := hsurj (ψ.symm w)
    have hmU : m ∈ ⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin d)) x).source := by
      rw [hsU]; trivial
    obtain ⟨x, hxs, hmx⟩ := mem_iUnion₂.mp hmU
    have hmx' : m ∈ (extChartAt (𝓡 d) x).source := by rwa [extChartAt_source]
    refine mem_iUnion₂.mpr ⟨x, hxs, extChartAt (𝓡 d) x m, ⟨?_, ?_⟩, ?_⟩
    · exact (extChartAt (𝓡 d) x).map_source hmx'
    · change f ((extChartAt (𝓡 d) x).symm (extChartAt (𝓡 d) x m)) ∈ ψ.source
      rw [(extChartAt (𝓡 d) x).left_inv hmx', hm]
      exact ψ.map_target hw
    · change ψ (f ((extChartAt (𝓡 d) x).symm (extChartAt (𝓡 d) x m))) = w
      rw [(extChartAt (𝓡 d) x).left_inv hmx', hm, ψ.right_inv hw]
  -- each coordinate expression is `C¹` on its domain
  have hC1 : ∀ x, ∀ z ∈ S x, ContDiffAt ℝ 1 (g x) z := by
    intro x z hz
    have hx' : (extChartAt (𝓡 d) x).symm z ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x).source := by
      rw [← extChartAt_source (𝓡 d)]
      exact (extChartAt (𝓡 d) x).map_target hz.1
    have hy' : f ((extChartAt (𝓡 d) x).symm z) ∈
        (chartAt (EuclideanSpace ℝ (Fin d)) (1 : L₂)).source := by
      rw [← extChartAt_source (𝓡 d)]
      exact hz.2
    have h := ((contMDiffAt_iff_of_mem_source hx' hy').mp (hf _)).2
    rw [(extChartAt (𝓡 d) x).right_inv hz.1, ModelWithCorners.range_eq_univ] at h
    exact contDiffWithinAt_univ.mp h
  -- Sard: some coordinate expression has invertible derivative somewhere
  have hreg : ∃ x ∈ s, ∃ z ∈ S x, (fderiv ℝ (g x) z).det ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hnull : ∀ x ∈ s, volume (g x '' S x) = 0 := fun x hx =>
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (fun z hz => ((hC1 x z hz).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => hcon x hx z hz)
    have h0 : volume ψ.target = 0 :=
      measure_mono_null hcov ((measure_biUnion_null_iff hsc).mpr hnull)
    have hpos : 0 < volume ψ.target :=
      (isOpen_extChartAt_target (1 : L₂)).measure_pos volume
        ⟨ψ (1 : L₂), ψ.map_source (mem_extChartAt_source (1 : L₂))⟩
    exact hpos.ne' h0
  obtain ⟨x, -, z, hz, hdet⟩ := hreg
  -- inverse function theorem at the regular point
  let A := (fderiv ℝ (g x) z).toContinuousLinearEquivOfDetNeZero hdet
  have hA : HasFDerivAt (g x) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) z :=
    ((hC1 x z hz).differentiableAt (by norm_num)).hasFDerivAt
  let Φ := (hC1 x z hz).toOpenPartialHomeomorph (g x) hA (by norm_num)
  have hzΦ : z ∈ Φ.source := (hC1 x z hz).mem_toOpenPartialHomeomorph_source hA (by norm_num)
  have hΦinj : InjOn (g x) Φ.source := Φ.injOn
  -- `f` is injective on a neighbourhood `V` of the point `m₀` above `z`
  set φ := extChartAt (𝓡 d) x with hφ
  let m₀ : L₁ := φ.symm z
  have hm₀ : m₀ ∈ φ.source := φ.map_target hz.1
  let V : Set L₁ := φ.source ∩ φ ⁻¹' (Φ.source ∩ S x)
  have hV : V ∈ 𝓝 m₀ := by
    refine Filter.inter_mem (extChartAt_source_mem_nhds' hm₀) ?_
    refine (continuousAt_extChartAt' hm₀).preimage_mem_nhds ?_
    rw [φ.right_inv hz.1]
    exact (Φ.open_source.inter (hSopen x)).mem_nhds ⟨hzΦ, hz⟩
  have hVinj : InjOn f V := by
    intro u hu v hv huv
    have hgu : g x (φ u) = g x (φ v) := by
      change ψ (f (φ.symm (φ u))) = ψ (f (φ.symm (φ v)))
      rw [φ.left_inv hu.1, φ.left_inv hv.1, huv]
    exact φ.injOn hu.1 hv.1 (hΦinj hu.2.1 hv.2.1 hgu)
  -- translate to the identity
  refine ⟨(fun u => m₀ * u) ⁻¹' V, ?_, ?_⟩
  · have hc : ContinuousAt (fun u : L₁ => m₀ * u) 1 := (continuous_const.mul continuous_id).continuousAt
    exact hc.preimage_mem_nhds (by rwa [mul_one])
  · intro u hu v hv huv
    have h := hVinj hu hv (by rw [map_mul, map_mul, huv])
    exact mul_left_cancel h




-- Step Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2.R1.H3: a connected locally compact group is
-- sigma-compact. Take a compact neighbourhood V of the identity with V⁻¹ = V. The union U of the powers
-- V ^ n is open (x • V is a neighbourhood of x inside V ^ (n + 1) when x ∈ V ^ n) and closed (a point x of
-- the closure meets U in some x • v, so x ∈ V ^ n * V⁻¹), so U is the whole group by connectedness, and
-- each V ^ n is compact. No separation axiom is needed.

namespace OMAHilbert5H3

open Set Topology Pointwise

theorem sigmaCompact_of_connected (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [ConnectedSpace G] : SigmaCompactSpace G := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hVc, hV1, hVinv⟩ : ∃ V : Set G, IsCompact V ∧ V ∈ 𝓝 (1 : G) ∧ ∀ v ∈ V, v⁻¹ ∈ V := by
    refine ⟨K ∪ K⁻¹, hK.union hK.inv, Filter.mem_of_superset hK1 subset_union_left, ?_⟩
    intro v hv
    simp only [Set.mem_union, Set.mem_inv, inv_inv] at hv ⊢
    tauto
  have hpow : ∀ n : ℕ, IsCompact (V ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, ← Set.singleton_one]
      exact isCompact_singleton
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul hVc
  have hnhds : ∀ x : G, x • V ∈ 𝓝 x := fun x => smul_mem_nhds_self.2 hV1
  have hstep : ∀ n : ℕ, ∀ x ∈ V ^ n, x • V ⊆ V ^ (n + 1) := by
    intro n x hx y hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [pow_succ]
    exact Set.mul_mem_mul hx hv
  have hopen : IsOpen (⋃ n : ℕ, V ^ n) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact Filter.mem_of_superset (hnhds x)
      ((hstep n x hn).trans (subset_iUnion (fun k : ℕ => V ^ k) (n + 1)))
  have hclosed : IsClosed (⋃ n : ℕ, V ^ n) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff_nhds.1 hx _ (hnhds x)
    obtain ⟨v, hv, rfl⟩ := hyV
    obtain ⟨n, hn⟩ := mem_iUnion.1 hyU
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    have key : (x • v) * v⁻¹ ∈ V ^ (n + 1) := by
      rw [pow_succ]
      exact Set.mul_mem_mul hn (hVinv v hv)
    rwa [smul_eq_mul, mul_inv_cancel_right] at key
  have hne : (⋃ n : ℕ, V ^ n).Nonempty := ⟨1, mem_iUnion.2 ⟨0, by simp⟩⟩
  exact ⟨⟨fun n => V ^ n, hpow, IsClopen.eq_univ ⟨hclosed, hopen⟩ hne⟩⟩

end OMAHilbert5H3

theorem stepH3 : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro G _ _ _ _ _
  exact OMAHilbert5H3.sigmaCompact_of_connected G

theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1.H2 :=
  OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H2_R1.main stepH1 stepH2 stepH3

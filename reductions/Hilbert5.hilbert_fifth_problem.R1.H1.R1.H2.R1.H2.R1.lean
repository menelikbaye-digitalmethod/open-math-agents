import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Geometry.Manifold.ChartedSpace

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

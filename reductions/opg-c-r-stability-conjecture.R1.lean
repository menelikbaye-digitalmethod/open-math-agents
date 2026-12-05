import OMAStatements.S_opg_c_r_stability_conjecture

/-!
Reduction opg-c-r-stability-conjecture.R1 of the Palis-Smale C^r structural stability conjecture.

Proved unconditionally here:
1. Dimension zero (`d = 0`): every compact `0`-manifold is finite and discrete (`Space 0` is a
   subsingleton, so chart sources are open singletons). Every diffeomorphism has finite permutation
   order, hence `periodic f.equiv = nonwandering f.equiv = Set.univ`, and `TangentSpace (Model 0) x`
   is trivial so `stable = ⊥`, `unstable = ⊤` satisfy `UniformlyHyperbolic` with `C = 1`,
   `rate = 1 / 2`.
2. Positive-codimension necessity (`1 ≤ d → d + 1 ≤ e`): using the local smooth retraction
   `A.retract ∘ A.embed = id` in charts, the Euclidean derivative of `A.embed` is injective
   (`d ≤ e`), and if `e = d` (`1 ≤ d`), maximizing the first ambient coordinate on the compact
   nonempty manifold contradicts surjectivity of an injective endomorphism of `Space d`.

The remaining `1 ≤ d`, `d + 1 ≤ e` regime splits cleanly by regularity `1 ≤ r` in `ℕ∞`:
- `H1` (`r = 1`): Mane's C^1 structural stability theorem (1988, proved theorem),
- `H2` (`2 ≤ r`, including `r = ⊤`): the open higher-smoothness Palis-Smale conjecture.
-/

namespace OMA.R_opg_c_r_stability_conjecture_R1

open OMA.S_opg_c_r_stability_conjecture Manifold
open scoped ContDiff Manifold

private lemma perm_pow_apply {M : Type} (g : Equiv.Perm M) (n : ℕ) (x : M) :
    (g ^ n) x = ((g : M → M)^[n]) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply, Equiv.Perm.mul_apply, ih]

private lemma zero_dim_axiom_a (e : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (Space 0) M] (A : AmbientModel 0 e M) {r : ℕ∞} (f : Diffeomorphism 0 M r) :
    closure (periodic f.equiv) = nonwandering f.equiv ∧
    UniformlyHyperbolic A f (nonwandering f.equiv) := by
  have hsub0 : Subsingleton (Space 0) := ⟨fun u w => by ext i; exact Fin.elim0 i⟩
  have hdisc : DiscreteTopology M := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
    let c := chartAt (Space 0) x
    have hsrc : c.source = {x} := by
      ext y
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hy => ?_, fun hy => hy ▸ mem_chart_source (Space 0) x⟩
      exact c.injOn hy (mem_chart_source (Space 0) x) (hsub0.elim (c y) (c x))
    rw [← hsrc]
    exact c.open_source
  have hfin : Finite M := finite_of_compact_of_discrete
  have hper_univ : periodic (f.equiv : M → M) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn_pos, hn_eq⟩ := (isOfFinOrder_of_finite f.equiv).exists_pow_eq_one
    refine ⟨n, hn_pos, ?_⟩
    rw [← perm_pow_apply f.equiv n x, hn_eq]
    rfl
  have hnw_univ : nonwandering (f.equiv : M → M) = Set.univ := by
    refine Set.eq_univ_of_forall fun x U _ hxU => ?_
    have hx_per : x ∈ periodic (f.equiv : M → M) := by
      rw [hper_univ]
      exact Set.mem_univ x
    obtain ⟨n, hn_pos, hnx⟩ := hx_per
    exact ⟨n, hn_pos, x, hxU, hnx.symm ▸ hxU⟩
  refine ⟨by rw [hper_univ, hnw_univ, closure_univ], ?_⟩
  have hsubT : ∀ (x : M) (v : TangentSpace (Model 0) x), v = 0 :=
    fun _ v => hsub0.elim v 0
  have htop_eq_bot : ∀ x : M, (⊤ : Submodule ℝ (TangentSpace (Model 0) x)) = ⊥ := by
    intro x
    ext v
    simp [hsubT x v]
  have hproj_bot : ∀ x : M,
      A.tangentProjection x (⊥ : Submodule ℝ (TangentSpace (Model 0) x)) = 0 := by
    intro x
    apply ContinuousLinearMap.ext
    intro u
    unfold AmbientModel.tangentProjection
    set L : TangentSpace (Model 0) x →ₗ[ℝ] Space e :=
      ((mfderiv (Model 0) (Model e) A.embed x).toLinearMap :
        TangentSpace (Model 0) x →ₗ[ℝ] Space e)
    have hmem : ((⊥ : Submodule ℝ (TangentSpace (Model 0) x)).map L).starProjection u ∈
        (⊥ : Submodule ℝ (TangentSpace (Model 0) x)).map L :=
      Submodule.coe_mem _
    rcases Submodule.mem_map.mp hmem with ⟨v, _, hLv⟩
    rw [hsubT x v, map_zero] at hLv
    change ((⊥ : Submodule ℝ (TangentSpace (Model 0) x)).map L).starProjection u = 0
    exact hLv.symm
  have hproj_top : ∀ x : M,
      A.tangentProjection x (⊤ : Submodule ℝ (TangentSpace (Model 0) x)) = 0 := by
    intro x
    rw [htop_eq_bot x]
    exact hproj_bot x
  have hnorm_zero : ∀ (x : M) (v : TangentSpace (Model 0) x), A.tangentNorm x v = 0 := by
    intro x v
    rw [hsubT x v]
    unfold AmbientModel.tangentNorm
    let w : Space e := mfderiv (Model 0) (Model e) A.embed x 0
    have hw0 : w = 0 := (mfderiv (Model 0) (Model e) A.embed x).map_zero
    change ‖w‖ = 0
    rw [hw0, norm_zero]
  refine ⟨fun _ => ⊥, fun _ => ⊤, ?_, ?_, ?_, 1, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  · simp_rw [hproj_bot]
    exact continuousOn_const
  · simp_rw [hproj_top]
    exact continuousOn_const
  · intro x _
    dsimp only
    refine ⟨isCompl_bot_top, Submodule.map_bot _, ?_⟩
    rw [htop_eq_bot x, htop_eq_bot (f.equiv x), Submodule.map_bot]
  · intro n x _
    refine ⟨fun v _ => ?_, fun v _ => ?_⟩
    · rw [hnorm_zero, hnorm_zero, mul_zero]
    · rw [hnorm_zero, hnorm_zero, mul_zero]

private lemma chart_embed_fderiv_injective {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Space d) M] (A : AmbientModel d e M) (x : M) :
    DifferentiableAt ℝ (A.embed ∘ (chartAt (Space d) x).symm) (chartAt (Space d) x x) ∧
    Function.Injective
      (fderiv ℝ (A.embed ∘ (chartAt (Space d) x).symm) (chartAt (Space d) x x)).toLinearMap := by
  let c := chartAt (Space d) x
  let z₀ : Space d := c x
  let φ : Space d → Space e := A.embed ∘ c.symm
  let ψ : Space e → Space d := c ∘ A.retract
  have hφ_cd : ContDiffAt ℝ ∞ φ z₀ := by
    have h1 := (contMDiffAt_iff.mp (A.embedding.contMDiff x)).2
    simpa only [φ, c, z₀, Function.comp_def, chartAt_self_eq, mfld_simps,
      contDiffWithinAt_univ] using h1
  have hφ : DifferentiableAt ℝ φ z₀ := hφ_cd.differentiableAt (by simp)
  have hy₀_mem : A.embed x ∈ A.neighborhood := A.imageInNeighborhood ⟨x, rfl⟩
  have hret_md : ContMDiffAt (Model e) (Model d) ∞ A.retract (A.embed x) :=
    (A.smoothRetract (A.embed x) hy₀_mem).contMDiffAt (A.openNeighborhood.mem_nhds hy₀_mem)
  have hψ_cd : ContDiffAt ℝ ∞ ψ (A.embed x) := by
    have h2 := (contMDiffAt_iff.mp hret_md).2
    rw [A.leftInverse x] at h2
    simpa only [ψ, c, Function.comp_def, chartAt_self_eq, mfld_simps,
      contDiffWithinAt_univ] using h2
  have hφ_z₀ : φ z₀ = A.embed x := by
    simp only [φ, z₀, Function.comp_apply, c.left_inv (mem_chart_source (Space d) x)]
  have hψ : DifferentiableAt ℝ ψ (φ z₀) := by
    rw [hφ_z₀]
    exact hψ_cd.differentiableAt (by simp)
  have hev : (ψ ∘ φ) =ᶠ[nhds z₀] id := by
    have hz₀ : z₀ ∈ c.target := c.map_source (mem_chart_source (Space d) x)
    filter_upwards [c.open_target.mem_nhds hz₀] with z hz
    simp only [φ, ψ, Function.comp_apply, A.leftInverse (c.symm z), c.right_inv hz, id_eq]
  have hcomp : (fderiv ℝ ψ (φ z₀)).comp (fderiv ℝ φ z₀) = ContinuousLinearMap.id ℝ (Space d) :=
    (hψ.hasFDerivAt.comp z₀ hφ.hasFDerivAt).unique ((hasFDerivAt_id z₀).congr_of_eventuallyEq hev)
  refine ⟨hφ, fun u v huv => ?_⟩
  have h := congrArg (fderiv ℝ ψ (φ z₀)) huv
  simpa using (DFunLike.congr_fun hcomp u).symm.trans
    (h.trans (DFunLike.congr_fun hcomp v))

private lemma ambient_codim_pos {d e : ℕ} (hd : 1 ≤ d) {M : Type} [TopologicalSpace M]
    [CompactSpace M] [Nonempty M] [ChartedSpace (Space d) M] (A : AmbientModel d e M) :
    d + 1 ≤ e := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hde : d ≤ e := by
    have hinj := (chart_embed_fderiv_injective A x₀).2
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Space, finrank_euclideanSpace_fin] using hfr
  have hne : e ≠ d := by
    intro hed
    subst e
    let i₀ : Fin d := ⟨0, hd⟩
    let g : M → ℝ := fun y => (EuclideanSpace.proj i₀) (A.embed y)
    have hg_cont : Continuous g :=
      (EuclideanSpace.proj i₀).continuous.comp A.embedding.contMDiff.continuous
    obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_cont.continuousOn
    obtain ⟨hφ, hinj⟩ := chart_embed_fderiv_injective A x_max
    have hsurj : Function.Surjective
        (fderiv ℝ (A.embed ∘ (chartAt (Space d) x_max).symm)
          (chartAt (Space d) x_max x_max)).toLinearMap :=
      LinearMap.surjective_of_injective hinj
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single i₀ (1 : ℝ))
    let c := chartAt (Space d) x_max
    let z₀ : Space d := c x_max
    let G : Space d → ℝ := fun z => (EuclideanSpace.proj i₀) (A.embed (c.symm z))
    have hloc : IsLocalMax G z₀ := by
      have hz₀ : z₀ ∈ c.target := c.map_source (mem_chart_source (Space d) x_max)
      filter_upwards [c.open_target.mem_nhds hz₀] with z hz
      have h1 : g (c.symm z) ≤ g x_max := hmax (Set.mem_univ (c.symm z))
      have h2 : c.symm z₀ = x_max := c.left_inv (mem_chart_source (Space d) x_max)
      simpa only [G, g, h2] using h1
    have hG0 : fderiv ℝ G z₀ = 0 := hloc.fderiv_eq_zero
    have hG_comp : fderiv ℝ G z₀ =
        (EuclideanSpace.proj i₀ : Space d →L[ℝ] ℝ).comp (fderiv ℝ (A.embed ∘ c.symm) z₀) :=
      ((EuclideanSpace.proj i₀ : Space d →L[ℝ] ℝ).hasFDerivAt.comp z₀ hφ.hasFDerivAt).fderiv
    have eval_v : (fderiv ℝ G z₀) v = 1 := by
      rw [hG_comp, ContinuousLinearMap.comp_apply]
      change (EuclideanSpace.proj i₀ : Space d →L[ℝ] ℝ)
        ((fderiv ℝ (A.embed ∘ (chartAt (Space d) x_max).symm)
          (chartAt (Space d) x_max x_max)).toLinearMap v) = 1
      rw [hv]
      simp
    rw [hG0, zero_apply] at eval_v
    exact zero_ne_one eval_v
  omega

/-- Mane's C^1 structural stability theorem (1988): every C^1 structurally stable diffeomorphism
of a closed positive-dimensional smooth manifold embedded in codimension at least 1 satisfies
Axiom A (dense periodic points in the nonwandering set and uniform hyperbolicity on the
nonwandering set). -/
def H1 : Prop :=
  ∀ (d e : ℕ), 1 ≤ d → d + 1 ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [Nonempty M] [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M],
      ∀ (A : AmbientModel d e M) (f : Diffeomorphism d M 1),
        IsStructurallyStable A f →
        closure (periodic f.equiv) = nonwandering f.equiv ∧
        UniformlyHyperbolic A f (nonwandering f.equiv)

/-- Higher-smoothness Palis-Smale C^r structural stability conjecture (`2 ≤ r`, including `r = ⊤`):
every C^r structurally stable diffeomorphism of a closed positive-dimensional smooth manifold
embedded in codimension at least 1 satisfies Axiom A. -/
def H2 : Prop :=
  ∀ (d e : ℕ), 1 ≤ d → d + 1 ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [Nonempty M] [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M],
      ∀ (A : AmbientModel d e M) (r : ℕ∞), 2 ≤ r →
        ∀ f : Diffeomorphism d M r, IsStructurallyStable A f →
          closure (periodic f.equiv) = nonwandering f.equiv ∧
          UniformlyHyperbolic A f (nonwandering f.equiv)

theorem main : H1 → H2 → type_of% @OMA.S_opg_c_r_stability_conjecture.main := by
  intro h1 h2 d e M _ _ _ _ _ _ A r hr f hstab
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact zero_dim_axiom_a e M A f
  · have hcodim : d + 1 ≤ e := ambient_codim_pos hd A
    rcases eq_or_ne r 1 with rfl | hr1
    · exact h1 d e hd hcodim M A f hstab
    · have hr2 : (2 : ℕ∞) ≤ r := by
        cases r with
        | top => exact le_top
        | coe m =>
          have hm1 : 1 ≤ m := by exact_mod_cast hr
          have hm_ne : m ≠ 1 := fun hm => hr1 (by subst hm; rfl)
          exact_mod_cast (show 2 ≤ m by omega)
      exact h2 d e hd hcodim M A r hr2 f hstab

end OMA.R_opg_c_r_stability_conjecture_R1

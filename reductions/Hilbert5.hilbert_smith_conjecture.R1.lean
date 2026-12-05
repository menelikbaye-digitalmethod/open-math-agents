import FormalConjectures.HilbertProblems.«5»
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic
import Mathlib.Logic.Small.Set
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sequences

-- Reduction Hilbert5.hilbert_smith_conjecture.R1 of Hilbert–Smith conjecture
-- Credit: @Cameron-Lyons (building on the two-universe transfinite omega_1 descent and LieGroupPresentation pullback patterns of @tkaiman and @MechaNuggan in dimension_three.R1)

/-!
# Low-dimensional (`n ≤ 1`) manifold obstructions, two-universe `Type 0` descent & second-countable `ℤ_[p]` reduction for the Hilbert–Smith Conjecture

We prove unconditionally:
1. **Dimension `n = 0` (`hilbert_smith_dim_zero`)**:
   Every locally compact topological group `G : Type u` acting continuously and faithfully on a
   connected Hausdorff `0`-manifold `X : Type v` is discrete (`Subsingleton G`), hence admits a
   `0`-dimensional real-analytic Lie group structure (`admitsLieGroupStructure_of_discreteTopology`).
2. **Newman's Theorem in Dimension `n = 1` without second-countability (`newman_periodic_dim_one`)**:
   For any connected Hausdorff `1`-manifold `X` (not assumed second-countable), constructs an
   explicit compact-open neighborhood `U : Set C(X, X)` of `ContinuousMap.id X` using two nested
   intervals and two orientation-pinning points `c₀ ± r₀/2` that forces every `g` in any finite
   subgroup `F ≤ Equiv.Perm X` inside `U` to be strictly increasing on `[c₀ - r₀/2, c₀ + r₀/2]`,
   proves via finite-orbit infima and conjugation `g₀ * g * g₀⁻¹` that `F` fixes a neighborhood of
   `x₀`, and proves `interior (Fix F)` is clopen so `F = ⊥`.
3. **`p`-adic Exclusion in Dimension `n = 1` without second-countability
   (`not_faithfulVAdd_padicInt_dim_one`)**:
   Proves that `ℤ_[p]` cannot act continuously and faithfully on any connected Hausdorff
   `1`-manifold `X` (not assumed second-countable), completely resolving both manifold obstructions
   at `n = 1` so that `n = 1` Hilbert–Smith reduces solely to `H1` (Gleason–Yamabe).
4. **Hausdorffness of `G`, Two-Universe `(G : Type u, X : Type v) → Type 0` Descent, and
   `AdmitsLieGroupStructure` Pullback (`small_of_connected_t2_manifold`,
   `admitsLieGroupStructure_of_continuousMulEquiv`)**:
   Establishes `Small.{0} X` via transfinite `ω₁` chart-closure exhaustion, `Small.{0} G` and
   `T2Space` via faithful orbit evaluation, and real-analytic `LieGroupPresentation` pullback along
   continuous group isomorphisms `G' ≃ₜ* G` (adapting `@tkaiman` / `@MechaNuggan`'s 3-manifold
   descent without top-level `abbrev`s).
5. **Second-Countable Open Connected `ℤ_[p]`-Invariant Submanifold Descent
   (`not_faithfulVAdd_of_secondCountable_type0`)**:
   Upgrades the `p`-adic manifold obstruction for `n ≥ 2` from arbitrary connected Hausdorff `X` to
   `Y : Type 0` carrying `[SecondCountableTopology Y]`.
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_R1

open scoped Manifold ContDiff

theorem hilbert_smith_dim_zero {G : Type*} [Group G] [TopologicalSpace G]
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
    [MulAction G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G := by
  have hsub_eucl : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (EuclideanSpace.equiv (Fin 0) ℝ).injective.subsingleton
  have hopen_sing : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
    have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 0)) x
    have heq : e.source = ({x} : Set X) := by
      ext y
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ e.injOn hy hx (hsub_eucl.elim (e y) (e x)), ?_⟩
      rintro rfl
      exact hx
    simpa [heq] using e.open_source
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hclopen : IsClopen ({x₀} : Set X) := ⟨isClosed_singleton, hopen_sing x₀⟩
  have huniv : ({x₀} : Set X) = Set.univ := hclopen.eq_univ ⟨x₀, Set.mem_singleton x₀⟩
  have hall_eq : ∀ y : X, y = x₀ := fun y ↦
    Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ y)
  have : Subsingleton G :=
    ⟨fun g₁ g₂ ↦ eq_of_smul_eq_smul (fun x ↦ (hall_eq _).trans (hall_eq _).symm)⟩
  have : DiscreteTopology G := Subsingleton.discreteTopology
  exact admitsLieGroupStructure_of_discreteTopology

theorem fixed_perm_on_interval_of_strictMonoOn {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℝ) {c δ₁ δ₂ : ℝ}
    (hIcc₁ : Set.Icc (c - δ₁) (c + δ₁) ⊆ e.target)
    (F : Subgroup (Equiv.Perm X)) [Finite F]
    (hmap₁ : ∀ (g : F) (y : ℝ), y ∈ Set.Icc (c - δ₁) (c + δ₁) → g.1 (e.symm y) ∈ e.source)
    (hmono : ∀ g : F, StrictMonoOn (fun y ↦ e (g.1 (e.symm y))) (Set.Icc (c - δ₁) (c + δ₁)))
    (hmap₂ : ∀ (g : F) (y : ℝ), y ∈ Set.Icc (c - δ₂) (c + δ₂) →
      g.1 (e.symm y) ∈ e.source ∩ e ⁻¹' Set.Ioo (c - δ₁) (c + δ₁)) :
    ∀ x ∈ e.source ∩ e ⁻¹' Set.Ioo (c - δ₂) (c + δ₂), ∀ g : F, g.1 x = x := by
  let ψ : F → ℝ → ℝ := fun g y ↦ e (g.1 (e.symm y))
  intro x hx g
  let y₀ : ℝ := e x
  have hy₀ : y₀ ∈ Set.Icc (c - δ₂) (c + δ₂) := ⟨hx.2.1.le, hx.2.2.le⟩
  have hsymm_y₀ : e.symm y₀ = x := e.left_inv hx.1
  let f : F → ℝ := fun h ↦ ψ h y₀
  let S : Set ℝ := Set.range f
  have hS_comp : IsCompact S := (Set.finite_range f).isCompact
  have hS_ne : S.Nonempty := ⟨f 1, 1, rfl⟩
  have hS_sub : S ⊆ Set.Icc (c - δ₁) (c + δ₁) := by
    rintro _ ⟨h, rfl⟩
    exact ⟨(hmap₂ h y₀ hy₀).2.1.le, (hmap₂ h y₀ hy₀).2.2.le⟩
  let μ : ℝ := sInf S
  obtain ⟨g₀, hg₀⟩ := hS_comp.sInf_mem hS_ne
  have hμ_Icc : μ ∈ Set.Icc (c - δ₁) (c + δ₁) := hS_sub ⟨g₀, hg₀⟩
  have hsymm_μ : e.symm μ = g₀.1 (e.symm y₀) := by
    dsimp only [μ]
    rw [← hg₀]
    exact e.left_inv (hmap₂ g₀ y₀ hy₀).1
  have hψ_comp : ∀ h : F, ψ h μ = f (h * g₀) := by
    intro h
    dsimp [ψ, f]
    rw [hsymm_μ, ← Equiv.Perm.mul_apply]
  have hfix_μ : ∀ h : F, h.1 (e.symm μ) = e.symm μ := by
    intro h
    have hμ_le_pos : μ ≤ ψ h μ := by
      rw [hψ_comp h]
      exact csInf_le hS_comp.bddBelow ⟨h * g₀, rfl⟩
    have hinv_mem : ψ h⁻¹ μ ∈ S := by
      rw [hψ_comp h⁻¹]
      exact ⟨h⁻¹ * g₀, rfl⟩
    have hμ_le_inv : μ ≤ ψ h⁻¹ μ := csInf_le hS_comp.bddBelow hinv_mem
    have hinv_Icc : ψ h⁻¹ μ ∈ Set.Icc (c - δ₁) (c + δ₁) := hS_sub hinv_mem
    have hpos_le_μ : ψ h μ ≤ μ := by
      have hstep := (hmono h).monotoneOn hμ_Icc hinv_Icc hμ_le_inv
      have hcancel : ψ h (ψ h⁻¹ μ) = μ := by
        have hsrc : (h⁻¹ : F).1 (e.symm μ) ∈ e.source := by
          rw [hsymm_μ, ← Equiv.Perm.mul_apply]
          exact (hmap₂ (h⁻¹ * g₀) y₀ hy₀).1
        change e (h.1 (e.symm (e ((h⁻¹ : F).1 (e.symm μ))))) = μ
        rw [e.left_inv hsrc, ← Equiv.Perm.mul_apply]
        have hmul : (h : Equiv.Perm X) * (h⁻¹ : F).1 = 1 := mul_inv_cancel h.1
        rw [hmul, Equiv.Perm.one_apply, e.right_inv (hIcc₁ hμ_Icc)]
      change ψ h μ ≤ ψ h (ψ h⁻¹ μ) at hstep
      rwa [hcancel] at hstep
    have hψ_eq : ψ h μ = μ := le_antisymm hpos_le_μ hμ_le_pos
    have hsrc : h.1 (e.symm μ) ∈ e.source := hmap₁ h μ hμ_Icc
    have h := congrArg e.symm hψ_eq
    simpa [ψ, e.left_inv hsrc] using h
  have hconj := hfix_μ (g₀ * g * g₀⁻¹)
  rw [hsymm_μ, hsymm_y₀] at hconj
  change ((g₀.1 * g.1 * g₀.1⁻¹) (g₀.1 x)) = g₀.1 x at hconj
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hconj
  exact g₀.1.injective hconj

theorem newman_periodic_dim_one {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] :
    ∃ U : Set C(X, X), IsOpen U ∧ ContinuousMap.id X ∈ U ∧
      ∀ F : Subgroup (Equiv.Perm X), Finite F →
        (∀ e ∈ F, ∃ c : C(X, X), (c : X → X) = e ∧ c ∈ U) → F = ⊥ := by
  let L : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let e₀ : OpenPartialHomeomorph X ℝ :=
    (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).transHomeomorph L
  have hx₀_src : x₀ ∈ e₀.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x₀
  let c₀ : ℝ := e₀ x₀
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp e₀.open_target c₀ (e₀.map_source hx₀_src)
  have hIoo₀ : Set.Ioo (c₀ - r₀) (c₀ + r₀) ⊆ e₀.target := by
    simpa [Real.ball_eq_Ioo] using hball₀
  let δ₀ : ℝ := r₀ / 2
  have hδ₀_def : δ₀ = r₀ / 2 := rfl
  let δ₁ : ℝ := r₀ / 4
  have hδ₁_def : δ₁ = r₀ / 4 := rfl
  have hIcc_δ₀ : Set.Icc (c₀ - δ₀) (c₀ + δ₀) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  have hIcc_δ₁ : Set.Icc (c₀ - δ₁) (c₀ + δ₁) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₀ : Set X := e₀.symm '' Set.Icc (c₀ - δ₀) (c₀ + δ₀)
  let K₁ : Set X := e₀.symm '' Set.Icc (c₀ - δ₁) (c₀ + δ₁)
  let O₀ : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - r₀) (c₀ + r₀)
  let O₁ : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₀) (c₀ + δ₀)
  let pL : X := e₀.symm (c₀ - δ₀)
  let pR : X := e₀.symm (c₀ + δ₀)
  let OL : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - r₀) c₀
  let OR : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo c₀ (c₀ + r₀)
  have hK₀_comp : IsCompact K₀ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₀)
  have hK₁_comp : IsCompact K₁ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₁)
  have hO₀_open : IsOpen O₀ := e₀.isOpen_inter_preimage isOpen_Ioo
  have hO₁_open : IsOpen O₁ := e₀.isOpen_inter_preimage isOpen_Ioo
  have hOL_open : IsOpen OL := e₀.isOpen_inter_preimage isOpen_Ioo
  have hOR_open : IsOpen OR := e₀.isOpen_inter_preimage isOpen_Ioo
  let U : Set C(X, X) :=
    {f | Set.MapsTo f K₀ O₀} ∩ ({f | Set.MapsTo f K₁ O₁} ∩
      ({f | Set.MapsTo f {pL} OL} ∩ {f | Set.MapsTo f {pR} OR}))
  have hU_open : IsOpen U :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hK₀_comp hO₀_open).inter
      ((ContinuousMap.isOpen_setOfPred_mapsTo hK₁_comp hO₁_open).inter
        ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hOL_open).inter
          (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hOR_open)))
  have hid_U : ContinuousMap.id X ∈ U := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
      rw [ContinuousMap.id_apply]
      have hy_t : y ∈ e₀.target := hIcc_δ₀ ⟨h1, h2⟩
      exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
    · rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
      rw [ContinuousMap.id_apply]
      have hy_t : y ∈ e₀.target := hIcc_δ₁ ⟨h1, h2⟩
      exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx, ContinuousMap.id_apply]
      dsimp only [pL]
      have hy_t : c₀ - δ₀ ∈ e₀.target := hIcc_δ₀ ⟨le_rfl, by linarith⟩
      exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx, ContinuousMap.id_apply]
      dsimp only [pR]
      have hy_t : c₀ + δ₀ ∈ e₀.target := hIcc_δ₀ ⟨by linarith, le_rfl⟩
      exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  refine ⟨U, hU_open, hid_U, fun F hF_fin hFU ↦ ?_⟩
  have : Finite F := hF_fin
  choose c_map hc_eq hc_U using fun g : F ↦ hFU g.1 g.2
  have hg_cont : ∀ g : F, Continuous (g.1 : X → X) := fun g ↦ by
    rw [← hc_eq g]
    exact (c_map g).continuous
  have hmap₀ : ∀ (g : F) (y : ℝ), y ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) → g.1 (e₀.symm y) ∈ O₀ := by
    intro g y hy
    rw [← hc_eq g]
    exact (hc_U g).1 ⟨y, hy, rfl⟩
  have hmap₁ : ∀ (g : F) (y : ℝ), y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁) → g.1 (e₀.symm y) ∈ O₁ := by
    intro g y hy
    rw [← hc_eq g]
    exact (hc_U g).2.1 ⟨y, hy, rfl⟩
  have hmono₀ : ∀ g : F,
      StrictMonoOn (fun y ↦ e₀ (g.1 (e₀.symm y))) (Set.Icc (c₀ - δ₀) (c₀ + δ₀)) := by
    intro g
    have hcont_g : ContinuousOn (fun y ↦ e₀ (g.1 (e₀.symm y))) (Set.Icc (c₀ - δ₀) (c₀ + δ₀)) :=
      e₀.continuousOn.comp
        ((hg_cont g).comp_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₀))
        (fun y hy ↦ (hmap₀ g y hy).1)
    have hinj_g : Set.InjOn (fun y ↦ e₀ (g.1 (e₀.symm y))) (Set.Icc (c₀ - δ₀) (c₀ + δ₀)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 := e₀.injOn (hmap₀ g y₁ hy₁).1 (hmap₀ g y₂ hy₂).1 heq
      exact e₀.symm.injOn (hIcc_δ₀ hy₁) (hIcc_δ₀ hy₂) (g.1.injective h1)
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hcont_g hinj_g with hmon | hant
    · exact hmon
    · exfalso
      have hpL_OL : g.1 pL ∈ OL := by
        rw [← hc_eq g]
        exact (hc_U g).2.2.1 (Set.mem_singleton pL)
      have hpR_OR : g.1 pR ∈ OR := by
        rw [← hc_eq g]
        exact (hc_U g).2.2.2 (Set.mem_singleton pR)
      have hlt : c₀ - δ₀ < c₀ + δ₀ := by linarith
      have h := hant ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
      dsimp only at h
      have hL_lt : e₀ (g.1 pL) < c₀ := hpL_OL.2.2
      have hR_gt : c₀ < e₀ (g.1 pR) := hpR_OR.2.1
      change e₀ (g.1 pR) < e₀ (g.1 pL) at h
      linarith
  have hfix_nhds₀ := fixed_perm_on_interval_of_strictMonoOn e₀ hIcc_δ₀ F
    (fun g y hy ↦ (hmap₀ g y hy).1) hmono₀ hmap₁
  let FixF : Set X := {x : X | ∀ g : F, g.1 x = x}
  have hFixF_closed : IsClosed FixF := by
    have heq : FixF = ⋂ g : F, {x : X | g.1 x = x} := by ext x; simp [FixF]
    rw [heq]
    exact isClosed_iInter (fun g ↦ isClosed_eq (hg_cont g) continuous_id)
  let V : Set X := interior FixF
  have hB₀_open : IsOpen (e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₁) (c₀ + δ₁)) :=
    e₀.isOpen_inter_preimage isOpen_Ioo
  have hx₀_B₀ : x₀ ∈ e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₁) (c₀ + δ₁) :=
    ⟨hx₀_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
  have hx₀_V : x₀ ∈ V := mem_interior.mpr ⟨_, hfix_nhds₀, hB₀_open, hx₀_B₀⟩
  have hV_closed : IsClosed V := by
    rw [← closure_subset_iff_isClosed]
    intro x₁ hx₁_cl
    by_cases hx₁_V : x₁ ∈ V
    · exact hx₁_V
    · exfalso
      have hx₁_Fix : x₁ ∈ FixF := (closure_minimal interior_subset hFixF_closed) hx₁_cl
      let e₁ : OpenPartialHomeomorph X ℝ :=
        (chartAt (EuclideanSpace ℝ (Fin 1)) x₁).transHomeomorph L
      have hx₁_src : x₁ ∈ e₁.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x₁
      let c₁ : ℝ := e₁ x₁
      obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.isOpen_iff.mp e₁.open_target c₁ (e₁.map_source hx₁_src)
      have hIoo₁ : Set.Ioo (c₁ - r₁) (c₁ + r₁) ⊆ e₁.target := by
        simpa [Real.ball_eq_Ioo] using hball₁
      let B₁ : Set X := e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - r₁) (c₁ + r₁)
      have hB₁_open : IsOpen B₁ := e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B₁ : x₁ ∈ B₁ := ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      let W₁ : Set X := ⋂ g : F, (g.1 : X → X) ⁻¹' B₁
      have hW₁_open : IsOpen W₁ := isOpen_iInter_of_finite (fun g ↦ hB₁_open.preimage (hg_cont g))
      have hx₁_W₁ : x₁ ∈ W₁ := Set.mem_iInter.mpr (fun g ↦ by
        rw [Set.mem_preimage, hx₁_Fix g]; exact hx₁_B₁)
      have hc₁_pre : c₁ ∈ e₁.target ∩ e₁.symm ⁻¹' (W₁ ∩ B₁) := by
        refine ⟨e₁.map_source hx₁_src, ?_⟩
        change e₁.symm (e₁ x₁) ∈ W₁ ∩ B₁
        rw [e₁.left_inv hx₁_src]
        exact ⟨hx₁_W₁, hx₁_B₁⟩
      obtain ⟨η₁, hη₁, hball_η₁⟩ :=
        Metric.isOpen_iff.mp (e₁.symm.isOpen_inter_preimage (hW₁_open.inter hB₁_open)) c₁ hc₁_pre
      let τ₁ : ℝ := min (r₁ / 2) (η₁ / 2)
      have hτ₁_pos : 0 < τ₁ := lt_min (by positivity) (by positivity)
      have hτ₁_lt_r₁ : τ₁ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ₁_lt_η₁ : τ₁ < η₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hIcc_τ₁ : Set.Icc (c₁ - τ₁) (c₁ + τ₁) ⊆ e₁.target := fun y ⟨h1, h2⟩ ↦
        hIoo₁ ⟨by linarith, by linarith⟩
      have hmap_τ₁ : ∀ (g : F) (y : ℝ), y ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) →
          g.1 (e₁.symm y) ∈ B₁ := by
        intro g y ⟨h1, h2⟩
        have hy_ball : y ∈ Metric.ball c₁ η₁ := by
          rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩
        exact Set.mem_iInter.mp (hball_η₁ hy_ball).2.1 g
      let B_τ₁ : Set X := e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₁) (c₁ + τ₁)
      have hB_τ₁_open : IsOpen B_τ₁ := e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B_τ₁ : x₁ ∈ B_τ₁ :=
        ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      obtain ⟨x₂, hx₂_B, hx₂_V⟩ := mem_closure_iff.mp hx₁_cl B_τ₁ hB_τ₁_open hx₁_B_τ₁
      have hx₂_ne : x₂ ≠ x₁ := fun h ↦ hx₁_V (h ▸ hx₂_V)
      have hx₂_Fix : x₂ ∈ FixF := interior_subset hx₂_V
      let y₂ : ℝ := e₁ x₂
      have hy₂_Icc : y₂ ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) := ⟨hx₂_B.2.1.le, hx₂_B.2.2.le⟩
      have hc₁_Icc : c₁ ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) := ⟨by linarith, by linarith⟩
      have hy₂_ne : y₂ ≠ c₁ := fun h ↦ hx₂_ne (e₁.injOn hx₂_B.1 hx₁_src h)
      have hmono_x₁ : ∀ g : F,
          StrictMonoOn (fun y ↦ e₁ (g.1 (e₁.symm y))) (Set.Icc (c₁ - τ₁) (c₁ + τ₁)) := by
        intro g
        have hcont_g : ContinuousOn (fun y ↦ e₁ (g.1 (e₁.symm y))) (Set.Icc (c₁ - τ₁) (c₁ + τ₁)) :=
          e₁.continuousOn.comp
            ((hg_cont g).comp_continuousOn (e₁.continuousOn_invFun.mono hIcc_τ₁))
            (fun y hy ↦ (hmap_τ₁ g y hy).1)
        have hinj_g : Set.InjOn (fun y ↦ e₁ (g.1 (e₁.symm y))) (Set.Icc (c₁ - τ₁) (c₁ + τ₁)) := by
          intro z₁ hz₁ z₂ hz₂ heq
          have h1 := e₁.injOn (hmap_τ₁ g z₁ hz₁).1 (hmap_τ₁ g z₂ hz₂).1 heq
          exact e₁.symm.injOn (hIcc_τ₁ hz₁) (hIcc_τ₁ hz₂) (g.1.injective h1)
        rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hcont_g hinj_g with hmon | hant
        · exact hmon
        · exfalso
          have hfix_c₁ : e₁ (g.1 (e₁.symm c₁)) = c₁ := by
            change e₁ (g.1 (e₁.symm (e₁ x₁))) = c₁
            rw [e₁.left_inv hx₁_src, hx₁_Fix g]
          have hfix_y₂ : e₁ (g.1 (e₁.symm y₂)) = y₂ := by
            change e₁ (g.1 (e₁.symm (e₁ x₂))) = e₁ x₂
            rw [e₁.left_inv hx₂_B.1, hx₂_Fix g]
          rcases lt_or_gt_of_ne hy₂_ne with hlt | hgt
          · have h := hant hy₂_Icc hc₁_Icc hlt
            dsimp only at h
            rw [hfix_y₂, hfix_c₁] at h
            linarith
          · have h := hant hc₁_Icc hy₂_Icc hgt
            dsimp only at h
            rw [hfix_c₁, hfix_y₂] at h
            linarith
      let W₂ : Set X := ⋂ g : F, (g.1 : X → X) ⁻¹' B_τ₁
      have hW₂_open : IsOpen W₂ :=
        isOpen_iInter_of_finite (fun g ↦ hB_τ₁_open.preimage (hg_cont g))
      have hx₁_W₂ : x₁ ∈ W₂ := Set.mem_iInter.mpr (fun g ↦ by
        rw [Set.mem_preimage, hx₁_Fix g]; exact hx₁_B_τ₁)
      have hc₁_pre₂ : c₁ ∈ e₁.target ∩ e₁.symm ⁻¹' (W₂ ∩ B_τ₁) := by
        refine ⟨e₁.map_source hx₁_src, ?_⟩
        change e₁.symm (e₁ x₁) ∈ W₂ ∩ B_τ₁
        rw [e₁.left_inv hx₁_src]
        exact ⟨hx₁_W₂, hx₁_B_τ₁⟩
      obtain ⟨η₂, hη₂, hball_η₂⟩ :=
        Metric.isOpen_iff.mp (e₁.symm.isOpen_inter_preimage (hW₂_open.inter hB_τ₁_open)) c₁ hc₁_pre₂
      let τ₂ : ℝ := min (τ₁ / 2) (η₂ / 2)
      have hτ₂_pos : 0 < τ₂ := lt_min (by positivity) (by positivity)
      have hτ₂_lt_η₂ : τ₂ < η₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hmap_τ₂ : ∀ (g : F) (y : ℝ), y ∈ Set.Icc (c₁ - τ₂) (c₁ + τ₂) →
          g.1 (e₁.symm y) ∈ B_τ₁ := by
        intro g y ⟨h1, h2⟩
        have hy_ball : y ∈ Metric.ball c₁ η₂ := by
          rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩
        exact Set.mem_iInter.mp (hball_η₂ hy_ball).2.1 g
      have hfix_nhds₁ := fixed_perm_on_interval_of_strictMonoOn e₁ hIcc_τ₁ F
        (fun g y hy ↦ (hmap_τ₁ g y hy).1) hmono_x₁ hmap_τ₂
      have hB_τ₂_open : IsOpen (e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₂) (c₁ + τ₂)) :=
        e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B_τ₂ : x₁ ∈ e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₂) (c₁ + τ₂) :=
        ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      exact hx₁_V (mem_interior.mpr ⟨_, hfix_nhds₁, hB_τ₂_open, hx₁_B_τ₂⟩)
  have hclopen : IsClopen V := ⟨hV_closed, isOpen_interior⟩
  have hV_univ : V = Set.univ := hclopen.eq_univ ⟨x₀, hx₀_V⟩
  refine le_antisymm (fun g hg ↦ Subgroup.mem_bot.mpr ?_) bot_le
  ext x
  have hxV : x ∈ V := by rw [hV_univ]; trivial
  exact interior_subset hxV ⟨g, hg⟩

theorem padicInt_pow_succ_eq_two_mul (p : ℕ) [Fact p.Prime] (k : ℕ) (z : ℤ_[p]) :
    ∃ w : ℤ_[p], (p : ℤ_[p]) ^ (k + 1) * z = 2 * ((p : ℤ_[p]) ^ k * w) := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd' with rfl | hodd
  · refine ⟨z, ?_⟩
    push_cast
    ring
  · have hnorm_le : ‖(2 : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one (2 : ℤ_[p])
    have hnot_lt : ¬ ‖(2 : ℤ_[p])‖ < 1 := by
      intro hlt
      have hdvd_z : (p : ℤ) ∣ (2 : ℤ) :=
        (PadicInt.norm_int_lt_one_iff_dvd 2).mp (by simpa using hlt)
      have hdvd : p ∣ 2 := Int.ofNat_dvd.mp hdvd_z
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      rcases hodd with ⟨m, rfl⟩
      have hge2 := hp.two_le
      omega
    have hnorm_eq : ‖(2 : ℤ_[p])‖ = 1 := le_antisymm hnorm_le (not_lt.mp hnot_lt)
    obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr hnorm_eq
    refine ⟨(p : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) * z, ?_⟩
    have hmul : (u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) = 1 := Units.mul_inv u
    calc
      (p : ℤ_[p]) ^ (k + 1) * z
          = ((u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p])) * ((p : ℤ_[p]) ^ (k + 1) * z) := by
            rw [hmul, one_mul]
      _ = 2 * ((p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) * z)) := by
            rw [hu]
            ring

theorem exists_pow_vadd_compact_subset {X : Type*} [TopologicalSpace X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ k : ℕ, ∀ (z : ℤ_[p]) (x : X), x ∈ K → ((p : ℤ_[p]) ^ k * z) +ᵥ x ∈ U := by
  let N : Set (ℤ_[p] × X) := (fun q : ℤ_[p] × X ↦ q.1 +ᵥ q.2) ⁻¹' U
  have hN_open : IsOpen N := hU.preimage continuous_vadd
  have hsub : ({0} : Set ℤ_[p]) ×ˢ K ⊆ N := by
    rintro ⟨a, x⟩ hax
    have ha : a = 0 := Set.mem_singleton_iff.mp hax.1
    have hx : x ∈ K := hax.2
    subst ha
    change (0 : ℤ_[p]) +ᵥ x ∈ U
    rw [zero_vadd]
    exact hKU hx
  obtain ⟨V, W, hV_open, _, h0V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN_open hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (Set.mem_singleton 0))
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨k, fun z x hxK ↦ ?_⟩
  have hnorm_pow : ‖(p : ℤ_[p]) ^ k‖ = ((p : ℝ)⁻¹) ^ k := by
    rw [PadicInt.norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
  have hnorm_prod : ‖(p : ℤ_[p]) ^ k * z‖ < ε := by
    calc
      ‖(p : ℤ_[p]) ^ k * z‖ ≤ ‖(p : ℤ_[p]) ^ k‖ * ‖z‖ := norm_mul_le _ _
      _ ≤ ((p : ℝ)⁻¹) ^ k * 1 := by
            rw [hnorm_pow]
            exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one z) (by positivity)
      _ = ((p : ℝ)⁻¹) ^ k := mul_one _
      _ < ε := hk
  have hzV : (p : ℤ_[p]) ^ k * z ∈ V := by
    apply hball
    simpa [Metric.mem_ball, dist_zero_right] using hnorm_prod
  exact @hVW ((p : ℤ_[p]) ^ k * z, x) ⟨hzV, hKW hxK⟩

theorem coord_conj_strictMono_or_strictAnti {X : Type*} [TopologicalSpace X]
    {p : ℕ} [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    (e : OpenPartialHomeomorph X ℝ) {c δ : ℝ} (hδ : 0 < δ)
    (hIcc : Set.Icc (c - δ) (c + δ) ⊆ e.target) (a : ℤ_[p])
    (hmap : ∀ y ∈ Set.Icc (c - δ) (c + δ), a +ᵥ e.symm y ∈ e.source) :
    StrictMonoOn (fun y ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) ∨
      StrictAntiOn (fun y ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) := by
  have hcont_vadd : ContinuousOn (fun y : ℝ ↦ a +ᵥ e.symm y) (Set.Icc (c - δ) (c + δ)) :=
    (continuous_const.vadd continuous_id).comp_continuousOn (e.continuousOn_invFun.mono hIcc)
  have hcont : ContinuousOn (fun y : ℝ ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) :=
    e.continuousOn.comp hcont_vadd hmap
  have hinj : Set.InjOn (fun y : ℝ ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hv : a +ᵥ e.symm y₁ = a +ᵥ e.symm y₂ := e.injOn (hmap y₁ hy₁) (hmap y₂ hy₂) heq
    have hsymm : e.symm y₁ = e.symm y₂ := by
      have h := congrArg ((-a) +ᵥ ·) hv
      simpa [neg_vadd_vadd] using h
    exact e.symm.injOn (hIcc hy₁) (hIcc hy₂) hsymm
  exact ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hcont hinj

theorem fixed_on_interval_of_strictMonoOn {X : Type*} [TopologicalSpace X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    (e : OpenPartialHomeomorph X ℝ) {c δ₁ δ₂ : ℝ}
    (hIcc₁ : Set.Icc (c - δ₁) (c + δ₁) ⊆ e.target) (m : ℕ)
    (hmap₁ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c - δ₁) (c + δ₁) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y ∈ e.source)
    (hmono : ∀ z : ℤ_[p],
      StrictMonoOn (fun y ↦ e (((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y)) (Set.Icc (c - δ₁) (c + δ₁)))
    (hmap₂ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c - δ₂) (c + δ₂) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y ∈ e.source ∩ e ⁻¹' Set.Ioo (c - δ₁) (c + δ₁)) :
    ∀ (x : X), x ∈ e.source ∩ e ⁻¹' Set.Ioo (c - δ₂) (c + δ₂) →
      ∀ z : ℤ_[p], ((p : ℤ_[p]) ^ m * z) +ᵥ x = x := by
  let ψ : ℤ_[p] → ℝ → ℝ := fun a y ↦ e (a +ᵥ e.symm y)
  intro x hx z
  let y₀ : ℝ := e x
  have hy₀ : y₀ ∈ Set.Icc (c - δ₂) (c + δ₂) := ⟨hx.2.1.le, hx.2.2.le⟩
  have hsymm_y₀ : e.symm y₀ = x := e.left_inv hx.1
  let f : ℤ_[p] → ℝ := fun w ↦ ψ ((p : ℤ_[p]) ^ m * w) y₀
  have hf_cont : Continuous f := by
    have hinner : Continuous (fun w : ℤ_[p] ↦ ((p : ℤ_[p]) ^ m * w) +ᵥ e.symm y₀) :=
      (continuous_const.mul continuous_id).vadd continuous_const
    exact e.continuousOn.comp_continuous hinner (fun w ↦ (hmap₂ w y₀ hy₀).1)
  let S : Set ℝ := Set.range f
  have hS_comp : IsCompact S := isCompact_range hf_cont
  have hS_ne : S.Nonempty := ⟨f 0, 0, rfl⟩
  have hS_sub : S ⊆ Set.Icc (c - δ₁) (c + δ₁) := by
    rintro _ ⟨w, rfl⟩
    have hw := (hmap₂ w y₀ hy₀).2
    exact ⟨hw.1.le, hw.2.le⟩
  let μ : ℝ := sInf S
  have hμ_mem : μ ∈ S := hS_comp.sInf_mem hS_ne
  obtain ⟨z₀, hz₀⟩ := hμ_mem
  have hμ_Icc : μ ∈ Set.Icc (c - δ₁) (c + δ₁) := hS_sub ⟨z₀, hz₀⟩
  have hsymm_μ : e.symm μ = ((p : ℤ_[p]) ^ m * z₀) +ᵥ e.symm y₀ := by
    rw [← hz₀]
    exact e.left_inv (hmap₂ z₀ y₀ hy₀).1
  have hψ_comp : ∀ w : ℤ_[p], ψ ((p : ℤ_[p]) ^ m * w) μ = f (w + z₀) := by
    intro w
    dsimp [ψ, f]
    rw [hsymm_μ, vadd_vadd, ← mul_add]
  have hμ_le_pos : μ ≤ ψ ((p : ℤ_[p]) ^ m * z) μ := by
    rw [hψ_comp z]
    exact csInf_le hS_comp.bddBelow ⟨z + z₀, rfl⟩
  have hneg_mem : ψ ((p : ℤ_[p]) ^ m * (-z)) μ ∈ S := by
    rw [hψ_comp (-z)]
    exact ⟨-z + z₀, rfl⟩
  have hμ_le_neg : μ ≤ ψ ((p : ℤ_[p]) ^ m * (-z)) μ :=
    csInf_le hS_comp.bddBelow hneg_mem
  have hneg_Icc : ψ ((p : ℤ_[p]) ^ m * (-z)) μ ∈ Set.Icc (c - δ₁) (c + δ₁) :=
    hS_sub hneg_mem
  have hpos_le_μ : ψ ((p : ℤ_[p]) ^ m * z) μ ≤ μ := by
    have hstep := (hmono z).monotoneOn hμ_Icc hneg_Icc hμ_le_neg
    have hcancel : ψ ((p : ℤ_[p]) ^ m * z) (ψ ((p : ℤ_[p]) ^ m * (-z)) μ) = μ := by
      have hsrc : ((p : ℤ_[p]) ^ m * (-z)) +ᵥ e.symm μ ∈ e.source := by
        rw [hsymm_μ, vadd_vadd, ← mul_add]
        exact (hmap₂ (-z + z₀) y₀ hy₀).1
      dsimp [ψ]
      rw [e.left_inv hsrc, vadd_vadd]
      have hzero : (p : ℤ_[p]) ^ m * z + (p : ℤ_[p]) ^ m * (-z) = 0 := by ring
      rw [hzero, zero_vadd, e.right_inv (hIcc₁ hμ_Icc)]
    change ψ ((p : ℤ_[p]) ^ m * z) μ ≤ ψ ((p : ℤ_[p]) ^ m * z) (ψ ((p : ℤ_[p]) ^ m * (-z)) μ) at hstep
    rwa [hcancel] at hstep
  have hψ_eq : ψ ((p : ℤ_[p]) ^ m * z) μ = μ := le_antisymm hpos_le_μ hμ_le_pos
  have hvadd_μ : ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm μ = e.symm μ := by
    have hsrc : ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm μ ∈ e.source := hmap₁ z μ hμ_Icc
    have h := congrArg e.symm hψ_eq
    simpa [ψ, e.left_inv hsrc] using h
  rw [hsymm_μ, vadd_vadd, add_comm, ← vadd_vadd] at hvadd_μ
  have hvadd_y₀ : ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y₀ = e.symm y₀ := by
    have h := congrArg ((-((p : ℤ_[p]) ^ m * z₀)) +ᵥ ·) hvadd_μ
    simpa [neg_vadd_vadd] using h
  rwa [hsymm_y₀] at hvadd_y₀

theorem not_faithfulVAdd_padicInt_dim_one {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  intro hfaith
  let L : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let e₀ : OpenPartialHomeomorph X ℝ :=
    (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).transHomeomorph L
  have hx₀_src : x₀ ∈ e₀.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x₀
  let c₀ : ℝ := e₀ x₀
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp e₀.open_target c₀ (e₀.map_source hx₀_src)
  have hIoo₀ : Set.Ioo (c₀ - r₀) (c₀ + r₀) ⊆ e₀.target := by
    simpa [Real.ball_eq_Ioo] using hball₀
  let O₀ : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - r₀) (c₀ + r₀)
  have hO₀_open : IsOpen O₀ := e₀.isOpen_inter_preimage isOpen_Ioo
  let δ₀ : ℝ := r₀ / 2
  have hδ₀_def : δ₀ = r₀ / 2 := rfl
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hIcc_δ₀ : Set.Icc (c₀ - δ₀) (c₀ + δ₀) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₀ : Set X := e₀.symm '' Set.Icc (c₀ - δ₀) (c₀ + δ₀)
  have hK₀_comp : IsCompact K₀ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₀)
  have hK₀_sub : K₀ ⊆ O₀ := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have hy_t : y ∈ e₀.target := hIcc_δ₀ ⟨h1, h2⟩
    exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨k₁, hk₁⟩ := exists_pow_vadd_compact_subset p hK₀_comp hO₀_open hK₀_sub
  let O₁ : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₀) (c₀ + δ₀)
  have hO₁_open : IsOpen O₁ := e₀.isOpen_inter_preimage isOpen_Ioo
  let δ₁ : ℝ := r₀ / 4
  have hδ₁_def : δ₁ = r₀ / 4 := rfl
  have hIcc_δ₁ : Set.Icc (c₀ - δ₁) (c₀ + δ₁) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₁ : Set X := e₀.symm '' Set.Icc (c₀ - δ₁) (c₀ + δ₁)
  have hK₁_comp : IsCompact K₁ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₁)
  have hK₁_sub : K₁ ⊆ O₁ := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have hy_t : y ∈ e₀.target := hIcc_δ₁ ⟨h1, h2⟩
    exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨k₂, hk₂⟩ := exists_pow_vadd_compact_subset p hK₁_comp hO₁_open hK₁_sub
  let k : ℕ := max k₁ k₂
  let δ₂ : ℝ := r₀ / 8
  have hδ₂_def : δ₂ = r₀ / 8 := rfl
  have hIcc_δ₂ : Set.Icc (c₀ - δ₂) (c₀ + δ₂) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₂ : Set X := e₀.symm '' Set.Icc (c₀ - δ₂) (c₀ + δ₂)
  have hK₂_comp : IsCompact K₂ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₂)
  let O₁' : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₁) (c₀ + δ₁)
  have hO₁'_open : IsOpen O₁' := e₀.isOpen_inter_preimage isOpen_Ioo
  have hK₂_sub : K₂ ⊆ O₁' := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have hy_t : y ∈ e₀.target := hIcc_δ₂ ⟨h1, h2⟩
    exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨k₃, hk₃⟩ := exists_pow_vadd_compact_subset p hK₂_comp hO₁'_open hK₂_sub
  let m : ℕ := max (k + 1) k₃
  have hk₁_from_k : ∀ (w : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) →
      ((p : ℤ_[p]) ^ k * w) +ᵥ e₀.symm y ∈ O₀ := by
    intro w y hy
    have hpow : (p : ℤ_[p]) ^ k * w = (p : ℤ_[p]) ^ k₁ * ((p : ℤ_[p]) ^ (k - k₁) * w) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_left k₁ k₂)]
    rw [hpow]
    exact hk₁ _ _ ⟨y, hy, rfl⟩
  have hk₂_from_k : ∀ (w : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁) →
      ((p : ℤ_[p]) ^ k * w) +ᵥ e₀.symm y ∈ O₁ := by
    intro w y hy
    have hpow : (p : ℤ_[p]) ^ k * w = (p : ℤ_[p]) ^ k₂ * ((p : ℤ_[p]) ^ (k - k₂) * w) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_right k₁ k₂)]
    rw [hpow]
    exact hk₂ _ _ ⟨y, hy, rfl⟩
  have hmono_m : ∀ z : ℤ_[p],
      StrictMonoOn (fun y ↦ e₀ (((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y))
        (Set.Icc (c₀ - δ₁) (c₀ + δ₁)) := by
    intro z
    have hpow_m : (p : ℤ_[p]) ^ m * z =
        (p : ℤ_[p]) ^ (k + 1) * ((p : ℤ_[p]) ^ (m - (k + 1)) * z) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_left (k + 1) k₃)]
    obtain ⟨w, hw⟩ := padicInt_pow_succ_eq_two_mul p k ((p : ℤ_[p]) ^ (m - (k + 1)) * z)
    let a : ℤ_[p] := (p : ℤ_[p]) ^ k * w
    have hmz_eq : (p : ℤ_[p]) ^ m * z = a + a := by
      rw [hpow_m, hw, two_mul]
    have hdich := coord_conj_strictMono_or_strictAnti e₀ hδ₀_pos hIcc_δ₀ a
      (fun y hy ↦ (hk₁_from_k w y hy).1)
    have ha_Icc : ∀ y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁),
        e₀ (a +ᵥ e₀.symm y) ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) := fun y hy ↦
      ⟨(hk₂_from_k w y hy).2.1.le, (hk₂_from_k w y hy).2.2.le⟩
    have hcomp : ∀ y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁),
        e₀ (((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y) = e₀ (a +ᵥ e₀.symm (e₀ (a +ᵥ e₀.symm y))) := by
      intro y hy
      rw [hmz_eq, ← vadd_vadd, e₀.left_inv (hk₂_from_k w y hy).1]
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    dsimp only
    rw [hcomp y₁ hy₁, hcomp y₂ hy₂]
    have hy₁_sub : y₁ ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) := ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
    have hy₂_sub : y₂ ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) := ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
    rcases hdich with hmon | hant
    · exact hmon (ha_Icc y₁ hy₁) (ha_Icc y₂ hy₂) (hmon hy₁_sub hy₂_sub hy₁₂)
    · exact hant (ha_Icc y₂ hy₂) (ha_Icc y₁ hy₁) (hant hy₁_sub hy₂_sub hy₁₂)
  have hmap₁_m : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y ∈ e₀.source := by
    intro z y hy
    have hpow : (p : ℤ_[p]) ^ m * z =
        (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) ^ (m - k) * z) := by
      rw [← mul_assoc, ← pow_add,
          Nat.add_sub_of_le ((Nat.le_succ k).trans (le_max_left (k + 1) k₃))]
    rw [hpow]
    exact (hk₂_from_k _ y hy).1
  have hmap₂_m : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₂) (c₀ + δ₂) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y ∈ e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₁) (c₀ + δ₁) := by
    intro z y hy
    have hpow : (p : ℤ_[p]) ^ m * z =
        (p : ℤ_[p]) ^ k₃ * ((p : ℤ_[p]) ^ (m - k₃) * z) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_right (k + 1) k₃)]
    rw [hpow]
    exact hk₃ _ _ ⟨y, hy, rfl⟩
  have hfix_nhds₀ := fixed_on_interval_of_strictMonoOn p e₀ hIcc_δ₁ m hmap₁_m hmono_m hmap₂_m
  let F : Set X := {x : X | ∀ z : ℤ_[p], ((p : ℤ_[p]) ^ m * z) +ᵥ x = x}
  have hF_closed : IsClosed F := by
    have heq : F = ⋂ z : ℤ_[p], {x : X | ((p : ℤ_[p]) ^ m * z) +ᵥ x = x} := by ext x; simp [F]
    rw [heq]
    exact isClosed_iInter (fun z ↦ isClosed_eq (continuous_const.vadd continuous_id) continuous_id)
  let U : Set X := interior F
  have hO₂_open : IsOpen (e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₂) (c₀ + δ₂)) :=
    e₀.isOpen_inter_preimage isOpen_Ioo
  have hx₀_O₂ : x₀ ∈ e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₂) (c₀ + δ₂) :=
    ⟨hx₀_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
  have hx₀_U : x₀ ∈ U := mem_interior.mpr ⟨_, hfix_nhds₀, hO₂_open, hx₀_O₂⟩
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro x₁ hx₁_cl
    by_cases hx₁_U : x₁ ∈ U
    · exact hx₁_U
    · exfalso
      have hx₁_F : x₁ ∈ F := (closure_minimal interior_subset hF_closed) hx₁_cl
      let e₁ : OpenPartialHomeomorph X ℝ :=
        (chartAt (EuclideanSpace ℝ (Fin 1)) x₁).transHomeomorph L
      have hx₁_src : x₁ ∈ e₁.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x₁
      let c₁ : ℝ := e₁ x₁
      obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.isOpen_iff.mp e₁.open_target c₁ (e₁.map_source hx₁_src)
      have hIoo₁ : Set.Ioo (c₁ - r₁) (c₁ + r₁) ⊆ e₁.target := by
        simpa [Real.ball_eq_Ioo] using hball₁
      let B₁ : Set X := e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - r₁) (c₁ + r₁)
      have hB₁_open : IsOpen B₁ := e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B₁ : x₁ ∈ B₁ := ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      let N₁ : Set (ℤ_[p] × X) :=
        (fun q : ℤ_[p] × X ↦ ((p : ℤ_[p]) ^ m * q.1) +ᵥ q.2) ⁻¹' B₁
      have hN₁_open : IsOpen N₁ :=
        hB₁_open.preimage ((continuous_const.mul continuous_fst).vadd continuous_snd)
      have hsub₁ : (Set.univ : Set ℤ_[p]) ×ˢ ({x₁} : Set X) ⊆ N₁ := by
        rintro ⟨z, y⟩ hzy
        have hy : y = x₁ := Set.mem_singleton_iff.mp hzy.2
        subst y
        change ((p : ℤ_[p]) ^ m * z) +ᵥ x₁ ∈ B₁
        rw [hx₁_F z]
        exact hx₁_B₁
      obtain ⟨V₁, W₁, _, hW₁_open, huniv_V₁, hx₁_W₁, hVW₁⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton hN₁_open hsub₁
      have hc₁_pre : c₁ ∈ e₁.target ∩ e₁.symm ⁻¹' (W₁ ∩ B₁) := by
        refine ⟨e₁.map_source hx₁_src, ?_⟩
        change e₁.symm (e₁ x₁) ∈ W₁ ∩ B₁
        rw [e₁.left_inv hx₁_src]
        exact ⟨hx₁_W₁ (Set.mem_singleton x₁), hx₁_B₁⟩
      obtain ⟨η₁, hη₁, hball_η₁⟩ :=
        Metric.isOpen_iff.mp (e₁.symm.isOpen_inter_preimage (hW₁_open.inter hB₁_open)) c₁ hc₁_pre
      let τ₁ : ℝ := min (r₁ / 2) (η₁ / 2)
      have hτ₁_pos : 0 < τ₁ := lt_min (by positivity) (by positivity)
      have hτ₁_lt_r₁ : τ₁ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ₁_lt_η₁ : τ₁ < η₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hIcc_τ₁ : Set.Icc (c₁ - τ₁) (c₁ + τ₁) ⊆ e₁.target := fun y ⟨h1, h2⟩ ↦
        hIoo₁ ⟨by linarith, by linarith⟩
      have hmap_τ₁ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) →
          ((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y ∈ B₁ := by
        intro z y ⟨h1, h2⟩
        have hy_ball : y ∈ Metric.ball c₁ η₁ := by
          rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩
        exact @hVW₁ (z, e₁.symm y) ⟨huniv_V₁ (Set.mem_univ z), (hball_η₁ hy_ball).2.1⟩
      let B_τ₁ : Set X := e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₁) (c₁ + τ₁)
      have hB_τ₁_open : IsOpen B_τ₁ := e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B_τ₁ : x₁ ∈ B_τ₁ :=
        ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      obtain ⟨x₂, hx₂_B, hx₂_U⟩ := mem_closure_iff.mp hx₁_cl B_τ₁ hB_τ₁_open hx₁_B_τ₁
      have hx₂_ne : x₂ ≠ x₁ := fun h ↦ hx₁_U (h ▸ hx₂_U)
      have hx₂_F : x₂ ∈ F := interior_subset hx₂_U
      let y₂ : ℝ := e₁ x₂
      have hy₂_Icc : y₂ ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) := ⟨hx₂_B.2.1.le, hx₂_B.2.2.le⟩
      have hc₁_Icc : c₁ ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) := ⟨by linarith, by linarith⟩
      have hy₂_ne : y₂ ≠ c₁ := fun h ↦ hx₂_ne (e₁.injOn hx₂_B.1 hx₁_src h)
      have hmono_x₁ : ∀ z : ℤ_[p],
          StrictMonoOn (fun y ↦ e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y))
            (Set.Icc (c₁ - τ₁) (c₁ + τ₁)) := by
        intro z
        rcases coord_conj_strictMono_or_strictAnti e₁ hτ₁_pos hIcc_τ₁ ((p : ℤ_[p]) ^ m * z)
            (fun y hy ↦ (hmap_τ₁ z y hy).1) with hmon | hant
        · exact hmon
        · exfalso
          have hfix_c₁ : e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm c₁) = c₁ := by
            change e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm (e₁ x₁)) = c₁
            rw [e₁.left_inv hx₁_src, hx₁_F z]
          have hfix_y₂ : e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y₂) = y₂ := by
            change e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm (e₁ x₂)) = e₁ x₂
            rw [e₁.left_inv hx₂_B.1, hx₂_F z]
          rcases lt_or_gt_of_ne hy₂_ne with hlt | hgt
          · have h := hant hy₂_Icc hc₁_Icc hlt
            dsimp only at h
            rw [hfix_y₂, hfix_c₁] at h
            linarith
          · have h := hant hc₁_Icc hy₂_Icc hgt
            dsimp only at h
            rw [hfix_c₁, hfix_y₂] at h
            linarith
      let N₂ : Set (ℤ_[p] × X) :=
        (fun q : ℤ_[p] × X ↦ ((p : ℤ_[p]) ^ m * q.1) +ᵥ q.2) ⁻¹' B_τ₁
      have hN₂_open : IsOpen N₂ :=
        hB_τ₁_open.preimage ((continuous_const.mul continuous_fst).vadd continuous_snd)
      have hsub₂ : (Set.univ : Set ℤ_[p]) ×ˢ ({x₁} : Set X) ⊆ N₂ := by
        rintro ⟨z, y⟩ hzy
        have hy : y = x₁ := Set.mem_singleton_iff.mp hzy.2
        subst y
        change ((p : ℤ_[p]) ^ m * z) +ᵥ x₁ ∈ B_τ₁
        rw [hx₁_F z]
        exact hx₁_B_τ₁
      obtain ⟨V₂, W₂, _, hW₂_open, huniv_V₂, hx₁_W₂, hVW₂⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton hN₂_open hsub₂
      have hc₁_pre₂ : c₁ ∈ e₁.target ∩ e₁.symm ⁻¹' (W₂ ∩ B_τ₁) := by
        refine ⟨e₁.map_source hx₁_src, ?_⟩
        change e₁.symm (e₁ x₁) ∈ W₂ ∩ B_τ₁
        rw [e₁.left_inv hx₁_src]
        exact ⟨hx₁_W₂ (Set.mem_singleton x₁), hx₁_B_τ₁⟩
      obtain ⟨η₂, hη₂, hball_η₂⟩ :=
        Metric.isOpen_iff.mp (e₁.symm.isOpen_inter_preimage (hW₂_open.inter hB_τ₁_open)) c₁ hc₁_pre₂
      let τ₂ : ℝ := min (τ₁ / 2) (η₂ / 2)
      have hτ₂_pos : 0 < τ₂ := lt_min (by positivity) (by positivity)
      have hτ₂_lt_η₂ : τ₂ < η₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hmap_τ₂ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₁ - τ₂) (c₁ + τ₂) →
          ((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y ∈ B_τ₁ := by
        intro z y ⟨h1, h2⟩
        have hy_ball : y ∈ Metric.ball c₁ η₂ := by
          rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩
        exact @hVW₂ (z, e₁.symm y) ⟨huniv_V₂ (Set.mem_univ z), (hball_η₂ hy_ball).2.1⟩
      have hfix_nhds₁ := fixed_on_interval_of_strictMonoOn p e₁ hIcc_τ₁ m
        (fun z y hy ↦ (hmap_τ₁ z y hy).1) hmono_x₁ hmap_τ₂
      have hB_τ₂_open : IsOpen (e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₂) (c₁ + τ₂)) :=
        e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B_τ₂ : x₁ ∈ e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₂) (c₁ + τ₂) :=
        ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      exact hx₁_U (mem_interior.mpr ⟨_, hfix_nhds₁, hB_τ₂_open, hx₁_B_τ₂⟩)
  have hclopen : IsClopen U := ⟨hU_closed, isOpen_interior⟩
  have hU_univ : U = Set.univ := hclopen.eq_univ ⟨x₀, hx₀_U⟩
  have hpm_fix : ∀ x : X, ((p : ℤ_[p]) ^ m) +ᵥ x = (0 : ℤ_[p]) +ᵥ x := by
    intro x
    have hxU : x ∈ U := by rw [hU_univ]; trivial
    have h1 := interior_subset hxU 1
    rw [mul_one] at h1
    rw [h1, zero_vadd]
  have hpm_zero : (p : ℤ_[p]) ^ m = 0 := hfaith.eq_of_vadd_eq_vadd hpm_fix
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero m hp_ne hpm_zero

theorem secondCountable_iUnion_open {X : Type*} [TopologicalSpace X] {ι : Type*} [Countable ι]
    {V : ι → Set X} (hV_open : ∀ i, IsOpen (V i))
    (hV_sc : ∀ i, SecondCountableTopology (V i)) :
    SecondCountableTopology (⋃ i, V i : Set X) := by
  let W : Set X := ⋃ i, V i
  let C_fam : ∀ i : ι, Set (Set W) := fun i ↦
    (fun s : Set (V i) ↦ (Subtype.val : W → X) ⁻¹' ((Subtype.val : V i → X) '' s)) ''
      (@TopologicalSpace.countableBasis (V i) _ (hV_sc i))
  let C : Set (Set W) := ⋃ i : ι, C_fam i
  have hC_count : C.Countable :=
    Set.countable_iUnion (fun i ↦
      (@TopologicalSpace.countable_countableBasis (V i) _ (hV_sc i)).image _)
  have hC_basis : TopologicalSpace.IsTopologicalBasis C := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u hu
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      obtain ⟨s, hs, rfl⟩ := hi
      have hs_open : IsOpen s :=
        @TopologicalSpace.isOpen_of_mem_countableBasis (V i) _ (hV_sc i) s hs
      have himg_open : IsOpen ((Subtype.val : V i → X) '' s) :=
        (hV_open i).isOpenMap_subtype_val s hs_open
      exact himg_open.preimage continuous_subtype_val
    · intro w O hwO hO_open
      obtain ⟨O_X, hOX_open, rfl⟩ := isOpen_induced_iff.mp hO_open
      obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp w.2
      let w_i : V i := ⟨w.1, hwi⟩
      let O_i : Set (V i) := (Subtype.val : V i → X) ⁻¹' O_X
      have hOi_open : IsOpen O_i := hOX_open.preimage continuous_subtype_val
      have hwi_Oi : w_i ∈ O_i := hwO
      have hbasis_i := @TopologicalSpace.isBasis_countableBasis (V i) _ (hV_sc i)
      obtain ⟨s, hs_B, hwi_s, hs_sub⟩ :=
        hbasis_i.mem_nhds_iff.mp (hOi_open.mem_nhds hwi_Oi)
      refine ⟨(Subtype.val : W → X) ⁻¹' ((Subtype.val : V i → X) '' s),
        Set.mem_iUnion.mpr ⟨i, s, hs_B, rfl⟩, ⟨w_i, hwi_s, rfl⟩, ?_⟩
      rintro z ⟨z_i, hzi_s, hzi_eq⟩
      change z.1 ∈ O_X
      rw [← hzi_eq]
      exact hs_sub hzi_s
  exact @TopologicalSpace.IsTopologicalBasis.secondCountableTopology W _ C hC_basis hC_count

theorem secondCountable_union_open {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA_open : IsOpen A) (hB_open : IsOpen B)
    (hA_sc : SecondCountableTopology A) (hB_sc : SecondCountableTopology B) :
    SecondCountableTopology (A ∪ B : Set X) := by
  have heq : A ∪ B = ⋃ b : Bool, (if b then A else B) := by
    ext x; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
  rw [heq]
  refine secondCountable_iUnion_open (fun b ↦ ?_) (fun b ↦ ?_)
  · cases b <;> assumption
  · cases b <;> assumption

theorem exists_open_connected_secondCountable_nhds {X : Type*} [TopologicalSpace X] (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x : X) :
    ∃ B : Set X, IsOpen B ∧ IsConnected B ∧ SecondCountableTopology B ∧ x ∈ B := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let b : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (e x) r
  let B : Set X := e.source ∩ e ⁻¹' b
  have hB_open : IsOpen B := e.isOpen_inter_preimage Metric.isOpen_ball
  have hxB : x ∈ B := ⟨hx, Metric.mem_ball_self hr⟩
  have hB_eq_img : B = e.symm '' b := by
    ext z
    constructor
    · rintro ⟨hz_src, hz_b⟩
      exact ⟨e z, hz_b, e.left_inv hz_src⟩
    · rintro ⟨y, hy_b, rfl⟩
      have hy_t : y ∈ e.target := hball hy_b
      exact ⟨e.map_target hy_t, by rw [Set.mem_preimage, e.right_inv hy_t]; exact hy_b⟩
  have hb_conn : IsConnected b :=
    (convex_ball (e x) r).isConnected ⟨e x, Metric.mem_ball_self hr⟩
  have hB_conn : IsConnected B := by
    rw [hB_eq_img]
    exact hb_conn.image e.symm (e.continuousOn_invFun.mono hball)
  let hhomeo : B ≃ₜ b :=
    { toFun := fun z ↦ ⟨e z.1, z.2.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, e.map_target (hball y.2), by
        rw [Set.mem_preimage, e.right_inv (hball y.2)]
        exact y.2⟩
      left_inv := fun z ↦ Subtype.ext (e.left_inv z.2.1)
      right_inv := fun y ↦ Subtype.ext (e.right_inv (hball y.2))
      continuous_toFun :=
        (e.continuousOn.comp_continuous continuous_subtype_val (fun z ↦ z.2.1)).subtype_mk _
      continuous_invFun :=
        (e.continuousOn_invFun.comp_continuous continuous_subtype_val
          (fun y ↦ hball y.2)).subtype_mk _ }
  have hB_sc : SecondCountableTopology B := by
    convert TopologicalSpace.secondCountableTopology_induced B b hhomeo
    exact hhomeo.isInducing.eq_induced
  exact ⟨B, hB_open, hB_conn, hB_sc, hxB⟩

theorem exists_open_connected_secondCountable_pair {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x₀ y : X) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ SecondCountableTopology V ∧ x₀ ∈ V ∧ y ∈ V := by
  let S : Set X :=
    {z : X | ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ SecondCountableTopology V ∧ x₀ ∈ V ∧ z ∈ V}
  have hx₀S : x₀ ∈ S := by
    obtain ⟨B, hBo, hBc, hBsc, hx₀B⟩ := exists_open_connected_secondCountable_nhds n x₀
    exact ⟨B, hBo, hBc, hBsc, hx₀B, hx₀B⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z ⟨V, hVo, hVc, hVsc, hx₀V, hzV⟩
    obtain ⟨B, hBo, hBc, hBsc, hzB⟩ := exists_open_connected_secondCountable_nhds n z
    refine ⟨B, ?_, hBo, hzB⟩
    intro w hwB
    have hunion_eq : V ∪ B = ⋃ b : Bool, (if b then V else B) := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
    have hunion_pre : IsPreconnected (V ∪ B) := by
      rw [hunion_eq]
      refine isPreconnected_iUnion ⟨z, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b <;> assumption
      · cases b
        · exact hBc.isPreconnected
        · exact hVc.isPreconnected
    exact ⟨V ∪ B, hVo.union hBo, ⟨⟨x₀, Or.inl hx₀V⟩, hunion_pre⟩,
      secondCountable_union_open hVo hBo hVsc hBsc, Or.inl hx₀V, Or.inr hwB⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro z hzSc
    obtain ⟨B, hBo, hBc, hBsc, hzB⟩ := exists_open_connected_secondCountable_nhds n z
    refine ⟨B, ?_, hBo, hzB⟩
    intro w hwB hwS
    obtain ⟨V, hVo, hVc, hVsc, hx₀V, hwV⟩ := hwS
    have hunion_eq : V ∪ B = ⋃ b : Bool, (if b then V else B) := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
    have hunion_pre : IsPreconnected (V ∪ B) := by
      rw [hunion_eq]
      refine isPreconnected_iUnion ⟨w, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b <;> assumption
      · cases b
        · exact hBc.isPreconnected
        · exact hVc.isPreconnected
    exact hzSc ⟨V ∪ B, hVo.union hBo, ⟨⟨x₀, Or.inl hx₀V⟩, hunion_pre⟩,
      secondCountable_union_open hVo hBo hVsc hBsc, Or.inl hx₀V, Or.inr hzB⟩
  have hS_clopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_univ : S = Set.univ := hS_clopen.eq_univ ⟨x₀, hx₀S⟩
  have hyS : y ∈ S := by rw [hS_univ]; trivial
  exact hyS

theorem small_of_t2_secondCountable {W : Type*} [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] : Small.{0} W := by
  let B : Set (Set W) := TopologicalSpace.countableBasis W
  obtain ⟨idx, hidx_inj⟩ :=
    Set.countable_iff_exists_injOn.mp (TopologicalSpace.countable_countableBasis W)
  let φ : W → Set ℕ := fun w ↦ {m : ℕ | ∃ u ∈ B, idx u = m ∧ w ∈ u}
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ heq
    by_contra hw_ne
    obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hw₁_U₁, hw₂_U₂, hdisj⟩ := t2_separation hw_ne
    obtain ⟨u, hu_B, hw₁_u, hu_sub⟩ :=
      (TopologicalSpace.isBasis_countableBasis W).mem_nhds_iff.mp (hU₁_open.mem_nhds hw₁_U₁)
    have hmem₁ : idx u ∈ φ w₁ := ⟨u, hu_B, rfl, hw₁_u⟩
    rw [heq] at hmem₁
    obtain ⟨u', hu'_B, hidx_eq, hw₂_u'⟩ := hmem₁
    have hu_eq : u' = u := hidx_inj hu'_B hu_B hidx_eq
    rw [hu_eq] at hw₂_u'
    exact Set.disjoint_left.mp hdisj (hu_sub hw₂_u') hw₂_U₂
  exact @small_of_injective W (Set ℕ) inferInstance φ hφ_inj

theorem not_faithfulVAdd_of_secondCountable_type0 (n : ℕ)
    (h_sc0 : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
      [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      ¬ FaithfulVAdd ℤ_[p] Y)
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  intro hfaith
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hex_witness : ∀ k : ℕ, ∃ y : X, ((p : ℤ_[p]) ^ k) +ᵥ y ≠ y := by
    intro k
    by_contra hall
    push Not at hall
    have hvadd : ∀ y : X, ((p : ℤ_[p]) ^ k) +ᵥ y = (0 : ℤ_[p]) +ᵥ y := fun y ↦ by
      rw [hall y, zero_vadd]
    exact pow_ne_zero k hp_ne (hfaith.eq_of_vadd_eq_vadd hvadd)
  choose y hy using hex_witness
  choose V₀ hV₀_open hV₀_conn hV₀_sc hx₀_V₀ hy_V₀ using
    fun k : ℕ ↦ exists_open_connected_secondCountable_pair n x₀ (y k)
  let A₀ : Set X := ⋃ k : ℕ, V₀ k
  have hA₀_open : IsOpen A₀ := isOpen_iUnion hV₀_open
  have hx₀_A₀ : x₀ ∈ A₀ := Set.mem_iUnion.mpr ⟨0, hx₀_V₀ 0⟩
  have hA₀_conn : IsConnected A₀ :=
    ⟨⟨x₀, hx₀_A₀⟩,
      isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr hx₀_V₀⟩ (fun k ↦ (hV₀_conn k).isPreconnected)⟩
  have hA₀_sc : SecondCountableTopology A₀ := secondCountable_iUnion_open hV₀_open hV₀_sc
  choose C hC_open hC_conn hC_sc hx₀_C hmx₀_C using
    fun m : ℤ ↦ exists_open_connected_secondCountable_pair n x₀ ((m : ℤ_[p]) +ᵥ x₀)
  let vaddHomeo : ℤ_[p] → X ≃ₜ X := fun a ↦
    { toFun := fun x ↦ a +ᵥ x
      invFun := fun x ↦ (-a) +ᵥ x
      left_inv := fun x ↦ neg_vadd_vadd a x
      right_inv := fun x ↦ vadd_neg_vadd a x
      continuous_toFun := continuous_const.vadd continuous_id
      continuous_invFun := continuous_const.vadd continuous_id }
  let step : Set X → Set X := fun S ↦
    S ∪ ⋃ m : ℤ, (((m : ℤ_[p]) +ᵥ ·) '' S ∪ C m)
  have hstep : ∀ {S : Set X},
      IsOpen S → IsConnected S → SecondCountableTopology S → x₀ ∈ S →
      IsOpen (step S) ∧ IsConnected (step S) ∧ SecondCountableTopology (step S) ∧ x₀ ∈ step S := by
    intro S hSo hSc hSsc hx₀S
    let T : ℤ → Set X := fun m ↦ ((m : ℤ_[p]) +ᵥ ·) '' S
    have hTo : ∀ m : ℤ, IsOpen (T m) := fun m ↦ (vaddHomeo (m : ℤ_[p])).isOpenMap S hSo
    have hTc : ∀ m : ℤ, IsConnected (T m) := fun m ↦
      hSc.image _ (continuous_const.vadd continuous_id).continuousOn
    have hTsc : ∀ m : ℤ, SecondCountableTopology (T m) := fun m ↦ by
      let hsub : S ≃ₜ T m := (vaddHomeo (m : ℤ_[p])).image S
      convert TopologicalSpace.secondCountableTopology_induced (T m) S hsub.symm
      exact hsub.symm.isInducing.eq_induced
    let U_m : ℤ → Set X := fun m ↦ T m ∪ C m
    have hUmo : ∀ m : ℤ, IsOpen (U_m m) := fun m ↦ (hTo m).union (hC_open m)
    have hUmsc : ∀ m : ℤ, SecondCountableTopology (U_m m) := fun m ↦
      secondCountable_union_open (hTo m) (hC_open m) (hTsc m) (hC_sc m)
    have hUmc : ∀ m : ℤ, IsConnected (U_m m) := fun m ↦ by
      have heq : U_m m = ⋃ b : Bool, (if b then T m else C m) := by
        ext u; simp only [U_m, Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
      have hmx₀_Tm : (m : ℤ_[p]) +ᵥ x₀ ∈ T m := ⟨x₀, hx₀S, rfl⟩
      refine ⟨⟨x₀, Or.inr (hx₀_C m)⟩, ?_⟩
      rw [heq]
      refine isPreconnected_iUnion
        ⟨(m : ℤ_[p]) +ᵥ x₀, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b
        · exact hmx₀_C m
        · exact hmx₀_Tm
      · cases b
        · exact (hC_conn m).isPreconnected
        · exact (hTc m).isPreconnected
    have hstep_open : IsOpen (step S) := hSo.union (isOpen_iUnion hUmo)
    have hstep_sc : SecondCountableTopology (step S) :=
      secondCountable_union_open hSo (isOpen_iUnion hUmo) hSsc
        (secondCountable_iUnion_open hUmo hUmsc)
    have hU_union_conn : IsConnected (⋃ m : ℤ, U_m m) :=
      ⟨⟨x₀, Set.mem_iUnion.mpr ⟨0, Or.inr (hx₀_C 0)⟩⟩,
        isPreconnected_iUnion
          ⟨x₀, Set.mem_iInter.mpr (fun m ↦ Or.inr (hx₀_C m))⟩
          (fun m ↦ (hUmc m).isPreconnected)⟩
    have hstep_eq : step S = ⋃ b : Bool, (if b then S else ⋃ m : ℤ, U_m m) := by
      ext u; simp [step, U_m, T, Bool.exists_bool, or_comm]
    have hstep_conn : IsConnected (step S) := by
      refine ⟨⟨x₀, Or.inl hx₀S⟩, ?_⟩
      rw [hstep_eq]
      refine isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b
        · exact Set.mem_iUnion.mpr ⟨0, Or.inr (hx₀_C 0)⟩
        · exact hx₀S
      · cases b
        · exact hU_union_conn.isPreconnected
        · exact hSc.isPreconnected
    exact ⟨hstep_open, hstep_conn, hstep_sc, Or.inl hx₀S⟩
  have hiter : ∀ d : ℕ, IsOpen (step^[d] A₀) ∧ IsConnected (step^[d] A₀) ∧
      SecondCountableTopology (step^[d] A₀) ∧ x₀ ∈ step^[d] A₀ := by
    intro d
    induction d with
    | zero => exact ⟨hA₀_open, hA₀_conn, hA₀_sc, hx₀_A₀⟩
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact hstep ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  let W_set : Set X := ⋃ d : ℕ, step^[d] A₀
  have hW_open : IsOpen W_set := isOpen_iUnion (fun d ↦ (hiter d).1)
  have hW_conn : IsConnected W_set :=
    ⟨⟨x₀, Set.mem_iUnion.mpr ⟨0, hx₀_A₀⟩⟩,
      isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr (fun d ↦ (hiter d).2.2.2)⟩
        (fun d ↦ (hiter d).2.1.isPreconnected)⟩
  have hW_sc : SecondCountableTopology W_set :=
    secondCountable_iUnion_open (fun d ↦ (hiter d).1) (fun d ↦ (hiter d).2.2.1)
  have hW_int : ∀ (m : ℤ) (w : X), w ∈ W_set → (m : ℤ_[p]) +ᵥ w ∈ W_set := by
    intro m w hw
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hw
    refine Set.mem_iUnion.mpr ⟨d + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl ⟨w, hd, rfl⟩⟩)
  have hW_inv : ∀ (z : ℤ_[p]) (w : X), w ∈ W_set → z +ᵥ w ∈ W_set := by
    intro z w hw
    let x : X := z +ᵥ w
    have hneg : (-z) +ᵥ x ∈ W_set := by simpa [x, neg_vadd_vadd] using hw
    let P : Set ℤ_[p] := (fun a : ℤ_[p] ↦ a +ᵥ x) ⁻¹' W_set
    have hP_open : IsOpen P := hW_open.preimage (continuous_id.vadd continuous_const)
    have hneg_cl : (-z : ℤ_[p]) ∈ closure (Set.range (Int.cast : ℤ → ℤ_[p])) :=
      PadicInt.denseRange_intCast (-z)
    obtain ⟨_, hP_mem, m, rfl⟩ := mem_closure_iff.mp hneg_cl P hP_open hneg
    have hmx : (m : ℤ_[p]) +ᵥ x ∈ W_set := hP_mem
    have hback := hW_int (-m) ((m : ℤ_[p]) +ᵥ x) hmx
    have hsum : ((-m : ℤ) : ℤ_[p]) + (m : ℤ_[p]) = 0 := by push_cast; ring
    rwa [vadd_vadd, hsum, zero_vadd] at hback
  let W_opens : TopologicalSpace.Opens X := ⟨W_set, hW_open⟩
  have : ConnectedSpace W_opens := isConnected_iff_connectedSpace.mp hW_conn
  have : SecondCountableTopology W_opens := hW_sc
  let : AddAction ℤ_[p] W_opens :=
    { vadd := fun z w ↦ ⟨z +ᵥ w.1, hW_inv z w.1 w.2⟩
      zero_vadd := fun w ↦ Subtype.ext (zero_vadd ℤ_[p] w.1)
      add_vadd := fun z₁ z₂ w ↦ Subtype.ext (add_vadd z₁ z₂ w.1) }
  have : ContinuousVAdd ℤ_[p] W_opens :=
    ⟨((continuous_fst.vadd (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  have hW_faith : FaithfulVAdd ℤ_[p] W_opens := by
    refine ⟨fun {z₁ z₂} h ↦ ?_⟩
    let z : ℤ_[p] := z₁ - z₂
    have hz_fix : ∀ w : X, w ∈ W_set → z +ᵥ w = w := by
      intro w hw
      have hw' : (-z₂) +ᵥ w ∈ W_set := hW_inv (-z₂) w hw
      have heq := congrArg Subtype.val (h ⟨(-z₂) +ᵥ w, hw'⟩)
      change z₁ +ᵥ ((-z₂) +ᵥ w) = z₂ +ᵥ ((-z₂) +ᵥ w) at heq
      rw [vadd_vadd, vadd_neg_vadd] at heq
      simpa [z, sub_eq_add_neg] using heq
    by_contra hne
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
    have hspec := PadicInt.unitCoeff_spec hz_ne
    let k : ℕ := z.valuation
    let u : ℤ_[p]ˣ := PadicInt.unitCoeff hz_ne
    have hyk_W : y k ∈ W_set :=
      Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨k, hy_V₀ k⟩⟩
    let S_fix : Set ℤ_[p] := {a : ℤ_[p] | (a * z) +ᵥ y k = y k}
    have hS_closed : IsClosed S_fix :=
      isClosed_eq ((continuous_id.mul continuous_const).vadd continuous_const) continuous_const
    have hnat_mem : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ S_fix := by
      rintro _ ⟨m, rfl⟩
      induction m with
      | zero =>
        change ((0 : ℕ) : ℤ_[p]) * z +ᵥ y k = y k
        simp
      | succ m ih =>
        change ((m + 1 : ℕ) : ℤ_[p]) * z +ᵥ y k = y k
        have hexp : ((m + 1 : ℕ) : ℤ_[p]) * z = z + (m : ℤ_[p]) * z := by push_cast; ring
        rw [hexp, add_vadd]
        have hm_eq : ((m : ℤ_[p]) * z) +ᵥ y k = y k := ih
        rw [hm_eq]
        exact hz_fix (y k) hyk_W
    have huinv_mem : (↑(u⁻¹) : ℤ_[p]) ∈ S_fix :=
      (closure_minimal hnat_mem hS_closed) (PadicInt.denseRange_natCast (↑(u⁻¹) : ℤ_[p]))
    have hpk_eq : (↑(u⁻¹) : ℤ_[p]) * z = (p : ℤ_[p]) ^ k := by
      calc
        (↑(u⁻¹) : ℤ_[p]) * z = (↑(u⁻¹) : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by
          rw [← hspec]
        _ = ((↑(u⁻¹) : ℤ_[p]) * (u : ℤ_[p])) * (p : ℤ_[p]) ^ k := by ring
        _ = (p : ℤ_[p]) ^ k := by rw [Units.inv_mul u, one_mul]
    have hfix_yk : ((p : ℤ_[p]) ^ k) +ᵥ y k = y k := by
      change ((↑(u⁻¹) : ℤ_[p]) * z) +ᵥ y k = y k at huinv_mem
      rwa [hpk_eq] at huinv_mem
    exact hy k hfix_yk
  have : Small.{0} W_opens := small_of_t2_secondCountable
  let e : W_opens ≃ Shrink.{0} W_opens := equivShrink.{0} W_opens
  let Y : Type := Shrink.{0} W_opens
  let tY : TopologicalSpace Y := TopologicalSpace.induced e.symm inferInstance
  let he : W_opens ≃ₜ Y :=
    { toEquiv := e
      continuous_toFun := by
        rw [continuous_induced_rng]
        change Continuous (e.symm ∘ e)
        simpa [Function.comp_def] using continuous_id'
      continuous_invFun := continuous_induced_dom }
  have : T2Space Y := he.t2Space
  have : ConnectedSpace Y := he.surjective.connectedSpace he.continuous
  have : SecondCountableTopology Y :=
    TopologicalSpace.secondCountableTopology_induced Y W_opens e.symm
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) Y := he.chartedSpace
  let : AddAction ℤ_[p] Y :=
    { vadd := fun z y ↦ e (z +ᵥ e.symm y)
      zero_vadd := fun y ↦ by simp
      add_vadd := fun z₁ z₂ y ↦ by simp [add_vadd] }
  have : ContinuousVAdd ℤ_[p] Y :=
    ⟨he.continuous.comp (continuous_fst.vadd (he.symm.continuous.comp continuous_snd))⟩
  have hY_faith : FaithfulVAdd ℤ_[p] Y := by
    refine ⟨fun {z₁ z₂} h ↦ hW_faith.eq_of_vadd_eq_vadd (fun w ↦ ?_)⟩
    have hw := h (e w)
    change e (z₁ +ᵥ e.symm (e w)) = e (z₂ +ᵥ e.symm (e w)) at hw
    rw [e.symm_apply_apply] at hw
    exact e.injective hw
  exact h_sc0 p hY_faith

theorem firstCountable_of_chartedSpace (n : ℕ) {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hnhds : nhds x = Filter.comap c (nhds (c x)) ⊓ Filter.principal c.source := by
    apply le_antisymm
    · exact le_inf
        (c.continuousAt (mem_chart_source _ x)).tendsto.le_comap
        (Filter.le_principal_iff.mpr (chart_source_mem_nhds _ x))
    · intro s hs
      have hsymm : ContinuousAt c.symm (c x) := c.continuousAt_symm (mem_chart_target _ x)
      have hpre : c.symm ⁻¹' s ∈ nhds (c x) := by
        have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source _ x)
        exact hsymm.preimage_mem_nhds (by rwa [hcx])
      refine Filter.mem_of_superset
        (Filter.inter_mem_inf (Filter.preimage_mem_comap hpre)
          (Filter.mem_principal_self c.source)) ?_
      intro y ⟨hy1, hy2⟩
      have hinv : c.symm (c y) = y := c.left_inv hy2
      simpa [hinv] using hy1
  rw [hnhds]
  infer_instance

theorem small_closure_of_firstCountable_t2 {X : Type*}
    [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    {S : Set X} [Small.{0} S] : Small.{0} (closure S) := by
  have hex : ∀ y : closure S, ∃ u : ℕ → S, Filter.Tendsto (fun k ↦ (u k : X)) Filter.atTop (nhds y.1) := by
    intro y
    obtain ⟨v, hvS, hvT⟩ := mem_closure_iff_seq_limit.mp y.2
    exact ⟨fun k ↦ ⟨v k, hvS k⟩, hvT⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ hEq
    apply Subtype.ext
    exact tendsto_nhds_unique (hf y₁) (by rw [hEq]; exact hf y₂)
  exact small_of_injective hf_inj

theorem small_of_connected_t2_manifold (n : ℕ) {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] : Small.{0} X := by
  have : FirstCountableTopology X := firstCountable_of_chartedSpace n
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let step (α : Ordinal.{0}) (f : ∀ β < α, Set X) : Set X :=
    {x₀} ∪ closure (⋃ β : Set.Iio α, ⋃ x ∈ f β.1 β.2,
      (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
  let A : Ordinal.{0} → Set X := WellFoundedLT.fix step
  have hA_eq (α : Ordinal.{0}) :
      A α = {x₀} ∪ closure (⋃ β : Set.Iio α, ⋃ x ∈ A β.1,
        (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :=
    WellFoundedLT.fix_eq step α
  have hsrc_small (x : X) : Small.{0} (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by
    let c := chartAt (EuclideanSpace ℝ (Fin n)) x
    refine small_of_injective (f := fun y : c.source ↦ c y.1) ?_
    intro y₁ y₂ hEq
    dsimp only at hEq
    apply Subtype.ext
    have h1 := c.left_inv y₁.2
    have h2 := c.left_inv y₂.2
    rw [← h1, ← h2, hEq]
  have hA_small : ∀ α : Ordinal.{0}, Small.{0} (A α) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [hA_eq α]
      have hinner : ∀ β : Set.Iio α,
          Small.{0} (⋃ x ∈ A β.1, (chartAt (EuclideanSpace ℝ (Fin n)) x).source) := by
        intro β
        have hβ : Small.{0} (A β.1) := ih β.1 β.2
        exact @small_biUnion.{0} _ _ (A β.1) hβ
          (fun x _ ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) (fun x _ ↦ hsrc_small x)
      have hunion : Small.{0} (⋃ β : Set.Iio α, ⋃ x ∈ A β.1,
          (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :=
        @small_iUnion.{0} _ _ (Ordinal.small_Iio α) _ hinner
      have hcl : Small.{0} (closure (⋃ β : Set.Iio α, ⋃ x ∈ A β.1,
          (chartAt (EuclideanSpace ℝ (Fin n)) x).source)) :=
        @small_closure_of_firstCountable_t2 _ _ _ _ _ hunion
      have hsing : Small.{0} ({x₀} : Set X) := inferInstance
      exact @small_union.{0} _ _ _ hsing hcl
  let om1 : Ordinal.{0} := Ordinal.omega 1
  have hom1_lim : Order.IsSuccLimit om1 := Cardinal.isSuccLimit_omega 1
  let U : Set X := ⋃ α : Set.Iio om1, A α.1
  have h0_lt : (0 : Ordinal.{0}) < om1 := hom1_lim.bot_lt
  have hU_ne : U.Nonempty := by
    refine ⟨x₀, Set.mem_iUnion.mpr ⟨⟨0, h0_lt⟩, ?_⟩⟩
    rw [hA_eq 0]
    exact Or.inl rfl
  have hU_open : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨⟨α, hα⟩, hxα⟩ := Set.mem_iUnion.mp hx
    have hsucc : Order.succ α < om1 := hom1_lim.succ_lt hα
    refine ⟨(chartAt (EuclideanSpace ℝ (Fin n)) x).source, ?_,
      (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source, mem_chart_source _ x⟩
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨Order.succ α, hsucc⟩, ?_⟩
    rw [hA_eq (Order.succ α)]
    refine Or.inr (subset_closure ?_)
    exact Set.mem_iUnion.mpr ⟨⟨α, Order.lt_succ α⟩, Set.mem_biUnion hxα hy⟩
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨u, huU, huT⟩ := mem_closure_iff_seq_limit.mp hy
    have hchoose : ∀ k : ℕ, ∃ α : Ordinal.{0}, α < om1 ∧ u k ∈ A α := by
      intro k
      obtain ⟨⟨α, hα⟩, hmem⟩ := Set.mem_iUnion.mp (huU k)
      exact ⟨α, hα, hmem⟩
    choose α hα_lt huα using hchoose
    let β : Ordinal.{0} := ⨆ k : ℕ, α k
    have hβ_lt : β < om1 := Ordinal.iSup_lt_omega_one hα_lt
    have hβ_bdd : BddAbove (Set.range α) := ⟨om1, by rintro _ ⟨k, rfl⟩; exact (hα_lt k).le⟩
    have hsucc : Order.succ β < om1 := hom1_lim.succ_lt hβ_lt
    refine Set.mem_iUnion.mpr ⟨⟨Order.succ β, hsucc⟩, ?_⟩
    rw [hA_eq (Order.succ β)]
    refine Or.inr ?_
    refine mem_closure_iff_seq_limit.mpr ⟨u, fun k ↦ ?_, huT⟩
    have hk_lt : α k < Order.succ β := Order.lt_succ_of_le (le_ciSup hβ_bdd k)
    exact Set.mem_iUnion.mpr
      ⟨⟨α k, hk_lt⟩, Set.mem_biUnion (huα k) (mem_chart_source _ (u k))⟩
  have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ hU_ne
  have hU_small : Small.{0} U :=
    @small_iUnion.{0} _ _ (Ordinal.small_Iio om1) _ (fun α ↦ hA_small α.1)
  rw [hU_univ] at hU_small
  exact small_of_surjective (f := fun x : (Set.univ : Set X) ↦ x.1)
    (fun x ↦ ⟨⟨x, Set.mem_univ x⟩, rfl⟩)

theorem admitsLieGroupStructure_of_continuousMulEquiv
    {G : Type*} [Group G] [TopologicalSpace G]
    {G' : Type*} [Group G'] [TopologicalSpace G']
    (φ : G' ≃ₜ* G) (hG' : AdmitsLieGroupStructure G') :
    AdmitsLieGroupStructure G := by
  obtain ⟨m, ⟨p⟩⟩ := hG'
  let L := p.carrier
  let _ : TopologicalSpace L := p.topologicalSpace
  let _ : Group L := p.group
  have _ : T2Space L := p.t2Space
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) L := p.chartedSpace
  have _ : IsManifold (𝓡 m) ω L := p.isManifold
  have _ : LieGroup (𝓡 m) ω L := p.lieGroup
  let ψ : G ≃ₜ* L := φ.symm.trans p.equiv
  let e : G ≃ₜ L := ψ.toHomeomorph
  have _ : T2Space G := e.isEmbedding.t2Space
  let csG : ChartedSpace (EuclideanSpace ℝ (Fin m)) G :=
    { atlas := { c' | ∃ c ∈ atlas (EuclideanSpace ℝ (Fin m)) L,
          c' = e.toOpenPartialHomeomorph.trans c }
      chartAt := fun g ↦
        e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin m)) (e g))
      mem_chart_source := fun g ↦ by simp
      chart_mem_atlas := fun g ↦
        ⟨chartAt (EuclideanSpace ℝ (Fin m)) (e g),
          chart_mem_atlas (EuclideanSpace ℝ (Fin m)) (e g), rfl⟩ }
  have hManG : IsManifold (𝓡 m) ω G := by
    refine isManifold_of_contDiffOn (𝓡 m) ω G ?_
    intro c₁' c₂' hc₁' hc₂'
    rcases hc₁' with ⟨c₁, hc₁, rfl⟩
    rcases hc₂' with ⟨c₂, hc₂, rfl⟩
    have hmem := (contDiffGroupoid ω (𝓡 m)).compatible hc₁ hc₂
    have hcd : ContDiffOn ℝ ω
        ((c₁.symm.trans c₂) : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
        (c₁.symm.trans c₂).source := by
      simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hmem.1
    have hsrc : ((e.toOpenPartialHomeomorph.trans c₁).symm.trans
        (e.toOpenPartialHomeomorph.trans c₂)).source = (c₁.symm.trans c₂).source := by
      ext y; simp
    have hfun : ∀ y ∈ (c₁.symm.trans c₂).source,
        ((e.toOpenPartialHomeomorph.trans c₁).symm.trans
          (e.toOpenPartialHomeomorph.trans c₂)) y = (c₁.symm.trans c₂) y := by
      intro y _; simp
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    rw [hsrc]
    exact hcd.congr hfun
  have hψ : ContMDiff (𝓡 m) (𝓡 m) ω e := by
    intro g
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hpt : extChartAt (𝓡 m) g g = chartAt (EuclideanSpace ℝ (Fin m)) (e g) (e g) := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin m)) (e g)).target ∈
        nhds (extChartAt (𝓡 m) g g) := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin m)) (e g)).open_target.mem_nhds (mem_chart_target _ _)
    refine (contDiffWithinAt_id (𝕜 := ℝ) (n := ω) (s := Set.range (𝓡 m))).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin m)) (e g))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin m)) (e g)).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin m)) (e g)).right_inv hy]
    · change (chartAt (EuclideanSpace ℝ (Fin m)) (e g))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin m)) (e g)).symm
          ((chartAt (EuclideanSpace ℝ (Fin m)) (e g)) (e g))))) =
        (chartAt (EuclideanSpace ℝ (Fin m)) (e g)) (e g)
      simp [(chartAt (EuclideanSpace ℝ (Fin m)) (e g)).left_inv (mem_chart_source _ _)]
  have hψs : ContMDiff (𝓡 m) (𝓡 m) ω e.symm := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hpt : extChartAt (𝓡 m) x x = chartAt (EuclideanSpace ℝ (Fin m)) x x := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin m)) x).target ∈
        nhds (extChartAt (𝓡 m) x x) := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin m)) x).open_target.mem_nhds (mem_chart_target _ _)
    refine (contDiffWithinAt_id (𝕜 := ℝ) (n := ω) (s := Set.range (𝓡 m))).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin m)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin m)) x).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin m)) x).right_inv hy]
    · change (chartAt (EuclideanSpace ℝ (Fin m)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin m)) x).symm
          ((chartAt (EuclideanSpace ℝ (Fin m)) x) x)))) =
        (chartAt (EuclideanSpace ℝ (Fin m)) x) x
      simp [(chartAt (EuclideanSpace ℝ (Fin m)) x).left_inv (mem_chart_source _ _)]
  have hmul : ContMDiff ((𝓡 m).prod (𝓡 m)) (𝓡 m) ω (fun q : G × G ↦ q.1 * q.2) := by
    have heq : (fun q : G × G ↦ q.1 * q.2) =
        (e.symm ∘ (fun q : L × L ↦ q.1 * q.2) ∘ Prod.map e e) := by
      funext ⟨a, b⟩; simp [e, Prod.map]
    rw [heq]
    exact hψs.comp ((contMDiff_mul (I := 𝓡 m) (n := ω)).comp (hψ.prodMap hψ))
  have hinv : ContMDiff (𝓡 m) (𝓡 m) ω (fun a : G ↦ a⁻¹) := by
    have heq : (fun a : G ↦ a⁻¹) = (e.symm ∘ (fun z : L ↦ z⁻¹) ∘ e) := by
      funext a; simp [e]
    rw [heq]
    exact hψs.comp ((contMDiff_inv (𝓡 m) ω).comp hψ)
  have hLieG : LieGroup (𝓡 m) ω G :=
    { contMDiff_mul := hmul
      contMDiff_inv := hinv }
  exact ⟨m, ⟨{
    carrier := G
    topologicalSpace := inferInstance
    group := inferInstance
    t2Space := inferInstance
    chartedSpace := csG
    isManifold := hManG
    lieGroup := hLieG
    equiv := ContinuousMulEquiv.refl G
  }⟩⟩

/-- **Gleason–Yamabe + Pontryagin duality dichotomy (`Type 0`)**:
every locally compact Hausdorff topological group that does not admit a Lie group structure
either has nontrivial finite subgroups inside every open neighborhood of `1`, or admits a
continuous injective homomorphism from the additive `p`-adic integers `ℤ_[p]` for some prime `p`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
    ¬ AdmitsLieGroupStructure G →
      (∀ V : Set G, IsOpen V → (1 : G) ∈ V →
        ∃ F : Subgroup G, F ≠ ⊥ ∧ Finite F ∧ (F : Set G) ⊆ V) ∨
      (∃ (p : ℕ) (_ : Fact p.Prime) (f : ℤ_[p] → G),
        (∀ a b, f (a + b) = f a * f b) ∧ Continuous f ∧ Function.Injective f)

/-- **Newman's theorem on periodic homeomorphisms of manifolds (`Type 0`, `n ≥ 2`)**:
for every `n ≥ 2` and every connected Hausdorff topological `n`-manifold `X` in `Type 0`, there
exists a compact-open neighborhood `U` of `id` in `C(X, X)` that contains no nontrivial finite
subgroup of homeomorphisms of `X`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
      ∃ U : Set C(X, X), IsOpen U ∧ ContinuousMap.id X ∈ U ∧
        ∀ F : Subgroup (Equiv.Perm X), Finite F →
          (∀ e ∈ F, ∃ c : C(X, X), (c : X → X) = e ∧ c ∈ U) → F = ⊥

/-- **Second-countable `p`-adic Hilbert–Smith exclusion (`Type 0`, `n ≥ 2`)**:
for every `n ≥ 2`, the `p`-adic integers `ℤ_[p]` cannot act continuously and faithfully on any
connected, Hausdorff, second-countable `n`-manifold `Y` in `Type 0`. -/
def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      ¬ FaithfulVAdd ℤ_[p] Y

theorem main : H1 → H2 → H3 → type_of% @Hilbert5.hilbert_smith_conjecture := by
  intro h1 h2 h3 G _ _ n X _ _ _ _ _ hLC _ _ _
  by_cases hn0 : n = 0
  · subst hn0
    exact hilbert_smith_dim_zero (X := X)
  · have hSmallX : Small.{0} X := small_of_connected_t2_manifold n
    let actX (g : G) (x : X) : X := g • x
    have hactX_inj : Function.Injective actX := fun _ _ h ↦ eq_of_smul_eq_smul (congrFun h)
    have : Small.{0} G := small_of_injective hactX_inj
    let X' : Type := Shrink.{0} X
    let eX : X' ≃ X := (equivShrink.{0} X).symm
    let _ : TopologicalSpace X' := TopologicalSpace.induced eX inferInstance
    let eX_hom : X' ≃ₜ X :=
      { toEquiv := eX
        continuous_toFun := continuous_induced_dom
        continuous_invFun := by
          rw [continuous_induced_rng]
          change Continuous (eX ∘ eX.symm)
          simpa [Function.comp_def] using continuous_id' }
    have _ : T2Space X' := eX_hom.isEmbedding.t2Space
    have _ : ConnectedSpace X' := eX_hom.symm.surjective.connectedSpace eX_hom.symm.continuous
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := eX_hom.symm.chartedSpace
    let G' : Type := Shrink.{0} G
    let φ_mul : G' ≃* G := Shrink.mulEquiv
    let _ : TopologicalSpace G' := TopologicalSpace.induced φ_mul inferInstance
    let φ : G' ≃ₜ* G :=
      { toMulEquiv := φ_mul
        continuous_toFun := continuous_induced_dom
        continuous_invFun := by
          rw [continuous_induced_rng]
          change Continuous (φ_mul ∘ φ_mul.symm)
          simpa [Function.comp_def] using continuous_id' }
    have _ : IsTopologicalGroup G' :=
      { continuous_mul := by
          have heq : (fun p : G' × G' ↦ p.1 * p.2) =
              (φ.symm ∘ (fun q : G × G ↦ q.1 * q.2) ∘ Prod.map φ φ) := by
            funext ⟨a, b⟩; simp [Prod.map]
          rw [heq]
          exact φ.symm.continuous.comp (continuous_mul.comp (φ.continuous.prodMap φ.continuous))
        continuous_inv := by
          have heq : (fun a : G' ↦ a⁻¹) = (φ.symm ∘ (fun g : G ↦ g⁻¹) ∘ φ) := by
            funext a; simp
          rw [heq]
          exact φ.symm.continuous.comp (continuous_inv.comp φ.continuous) }
    have _ : LocallyCompactSpace G' := φ.toHomeomorph.locallyCompactSpace_iff.mpr hLC
    let _ : MulAction G' X' :=
      { smul := fun g' x' ↦ eX.symm ((φ g') • (eX x'))
        one_smul := fun x' ↦ by show eX.symm ((φ 1) • eX x') = x'; simp
        mul_smul := fun g₁' g₂' x' ↦ by
          show eX.symm ((φ (g₁' * g₂')) • eX x') =
            eX.symm ((φ g₁') • eX (eX.symm ((φ g₂') • eX x')))
          simp [map_mul, mul_smul] }
    have _ : ContinuousSMul G' X' :=
      ⟨eX_hom.symm.continuous.comp
        (continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk
          (eX_hom.continuous.comp continuous_snd)))⟩
    have hFaith' : FaithfulSMul G' X' :=
      ⟨fun {g₁ g₂} h ↦ φ.injective (eq_of_smul_eq_smul fun x ↦ by
        have hx := congrArg eX (h (eX.symm x))
        change eX (eX.symm ((φ g₁) • eX (eX.symm x))) =
          eX (eX.symm ((φ g₂) • eX (eX.symm x))) at hx
        simpa using hx)⟩
    let evalAct (g' : G') (x' : X') : X' := g' • x'
    have heval_cont : Continuous evalAct :=
      continuous_pi fun _ ↦ continuous_id.smul continuous_const
    have heval_inj : Function.Injective evalAct := fun _ _ h ↦ eq_of_smul_eq_smul (congrFun h)
    have _ : T2Space G' := T2Space.of_injective_continuous heval_inj heval_cont
    have hLieG' : AdmitsLieGroupStructure G' := by
      by_contra hnotLie
      rcases h1 G' hnotLie with hfin_small | ⟨p, hp, f, hfmul, hfcont, hfinj⟩
      · have hnewman : ∃ U : Set C(X', X'), IsOpen U ∧ ContinuousMap.id X' ∈ U ∧
            ∀ F : Subgroup (Equiv.Perm X'), Finite F →
              (∀ e ∈ F, ∃ c : C(X', X'), (c : X' → X') = e ∧ c ∈ U) → F = ⊥ := by
          by_cases hn1 : n = 1
          · subst hn1
            exact newman_periodic_dim_one
          · exact h2 n (by omega) X'
        obtain ⟨U, hU_open, hidU, hU_newman⟩ := hnewman
        let actC : G' → C(X', X') := fun g' ↦ ⟨fun x' ↦ g' • x', continuous_const_smul g'⟩
        have hactC_cont : Continuous actC :=
          ContinuousMap.continuous_of_continuous_uncurry actC continuous_smul
        have h1U : actC 1 ∈ U := by
          have h1eq : actC 1 = ContinuousMap.id X' := by
            apply ContinuousMap.ext; intro x'; exact one_smul G' x'
          rwa [h1eq]
        obtain ⟨F, hF_ne, hF_fin, hF_sub⟩ :=
          hfin_small (actC ⁻¹' U) (hU_open.preimage hactC_cont) h1U
        let ρ : G' →* Equiv.Perm X' := MulAction.toPermHom G' X'
        have hmap_fin : Finite (F.map ρ) :=
          Set.Finite.to_subtype ((Set.toFinite (F : Set G')).image ρ)
        have hmap_bot : F.map ρ = ⊥ := by
          apply hU_newman (F.map ρ) hmap_fin
          rintro _ ⟨g', hg', rfl⟩
          exact ⟨actC g', rfl, hF_sub hg'⟩
        apply hF_ne
        apply le_antisymm _ bot_le
        intro g' hg'
        have hmem : ρ g' ∈ F.map ρ := ⟨g', hg', rfl⟩
        rw [hmap_bot] at hmem
        have heq : ρ g' = 1 := Subgroup.mem_bot.mp hmem
        apply MulAction.toPerm_injective (β := X')
        change ρ g' = ρ 1
        simpa only [map_one] using heq
      · have hf0 : f 0 = 1 := by
          have h00 := hfmul 0 0
          rw [add_zero] at h00
          exact mul_left_cancel (a := f 0) (by simpa using h00.symm)
        let _ : AddAction ℤ_[p] X' :=
          { vadd := fun z x' ↦ f z • x'
            zero_vadd := fun x' ↦ by show f 0 • x' = x'; rw [hf0, one_smul]
            add_vadd := fun z₁ z₂ x' ↦ by
              show f (z₁ + z₂) • x' = f z₁ • (f z₂ • x')
              rw [hfmul, mul_smul] }
        have _ : ContinuousVAdd ℤ_[p] X' :=
          ⟨continuous_smul.comp ((hfcont.comp continuous_fst).prodMk continuous_snd)⟩
        have hFVAdd : FaithfulVAdd ℤ_[p] X' :=
          ⟨fun {z₁ z₂} h ↦ hfinj (eq_of_smul_eq_smul h)⟩
        by_cases hn1 : n = 1
        · subst hn1
          exact not_faithfulVAdd_padicInt_dim_one p hFVAdd
        · exact not_faithfulVAdd_of_secondCountable_type0 n (h3 n (by omega)) p hFVAdd
    exact admitsLieGroupStructure_of_continuousMulEquiv φ hLieG'

end OMA.R_Hilbert5_hilbert_smith_conjecture_R1

import FormalConjectures.Wikipedia.BingBorsuk
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Substantive Reduction of the Bing–Borsuk Conjecture (`BingBorsuk.bing_borsuk_conjecture.R1`)

Credit: @Cameron-Lyons

This file proves five unconditional topological theorems reducing `BingBorsuk.bing_borsuk_conjecture`:

1. **Kuratowski–Wojdysławski closed isometric embedding (`exists_closedEmbedding_convex_lp`)**:
   every nonempty metric space `X` embeds isometrically as a closed subspace of the convex hull of
   its Kuratowski image inside `ℓ^∞(X, ℝ)`.
2. **Local connectedness of metrizable ANRs (`locallyConnectedSpace_of_metrizable_anr`)**:
   combining (1) with neighborhood retraction onto `X` shows that every metrizable
   `IsAbsoluteNeighborhoodRetract X` is locally connected (`LocallyConnectedSpace X`).
3. **Unconditional empty-space and dimension-`0` theorems (`chartedSpace_of_isEmpty`,
   `bing_borsuk_dim_zero`)**: every empty space and every `0`-dimensional metrizable ANR has open
   singleton components and hence admits a `ChartedSpace (Fin 0 → ℝ) X` manifold structure.
4. **Clopen connected-component descent (`anr_of_isClopen`, `homogeneousSpace_connectedComponent`,
   `hasLebesgueCoveringDimensionEq_connectedComponent`)**: for `n ≥ 1`, passing from `X` to a
   connected component `Y = ↥(connectedComponent x₀)` preserves metrizability, homogeneity, the
   normal-space ANR property, and exact Lebesgue covering dimension `n`.
5. **Homogeneous single-chart criterion (`chartedSpace_of_open_homeomorph_component`)**:
   transitivity of `HomogeneousSpace X` constructs a global `ChartedSpace (Fin n → ℝ) X` atlas on
   `X` from a single nonempty open subset `U ⊆ Y` homeomorphic to `Fin n → ℝ`, splitting `n ≥ 1`
   into `H1` (`n = 1 ∨ n = 2`, solved by Bing–Borsuk 1965) and `H2` (`3 ≤ n`, open core).
-/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R1

open Set Filter Topology TopologicalSpace
open scoped ENNReal Manifold

theorem exists_closedEmbedding_convex_lp {X : Type*} [MetricSpace X] (x₀ : X) :
    ∃ (C : Set (lp (fun _ : X => ℝ) ∞)), Convex ℝ C ∧
      ∃ e : X → C, Topology.IsClosedEmbedding e := by
  let k_emb : X → lp (fun _ : X => ℝ) ∞ := fun a =>
    ⟨fun y => dist a y - dist x₀ y, by
      apply memℓp_infty
      exact ⟨dist a x₀, by rintro _ ⟨y, rfl⟩; exact abs_dist_sub_le a x₀ y⟩⟩
  have hk_coe : ∀ a y : X, (k_emb a : X → ℝ) y = dist a y - dist x₀ y := fun _ _ => rfl
  have hk_isom : Isometry k_emb := by
    refine Isometry.of_dist_eq fun a b => le_antisymm ?_ ?_
    · rw [dist_eq_norm]
      refine lp.norm_le_of_forall_le dist_nonneg fun y => ?_
      simp only [lp.coeFn_sub, Pi.sub_apply, hk_coe, Real.norm_eq_abs]
      convert abs_dist_sub_le a b y using 2
      ring
    · rw [dist_eq_norm]
      have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (k_emb a - k_emb b) b
      simp only [lp.coeFn_sub, Pi.sub_apply, hk_coe, dist_self, zero_sub, sub_neg_eq_add,
        sub_add_cancel, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h1
      exact h1
  let C : Set (lp (fun _ : X => ℝ) ∞) := convexHull ℝ (Set.range k_emb)
  have hC_conv : Convex ℝ C := convex_convexHull ℝ (Set.range k_emb)
  let e : X → C := fun a => ⟨k_emb a, subset_convexHull ℝ (Set.range k_emb) ⟨a, rfl⟩⟩
  have he_isom : Isometry e := Isometry.of_dist_eq fun a b => hk_isom.dist_eq a b
  have he_closed : IsClosed (Set.range e) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    rw [Metric.mem_closure_iff] at hz
    obtain ⟨ι, hfin, w, a_pt, hw0, hw1, ha_mem, hz_eq⟩ :=
      mem_convexHull_iff_exists_fintype.mp z.2
    let _ : Fintype ι := hfin
    choose p hp using fun i : ι => ha_mem i
    have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ i : ι, w i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw0 i)
      linarith
    obtain ⟨i₀, hwi₀⟩ := hex_pos
    have hdist0 : dist z (e (p i₀)) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
      rw [zero_add]
      let δ := min (w i₀ * (ε / 2)) (ε / 2)
      have hδ : 0 < δ := lt_min (mul_pos hwi₀ (half_pos hε)) (half_pos hε)
      obtain ⟨_, ⟨q, rfl⟩, hzq⟩ := hz δ hδ
      have hnorm_lt : ‖z.1 - k_emb q‖ < δ := by
        rw [← dist_eq_norm]
        exact hzq
      have heval_le : |(z.1 - k_emb q : X → ℝ) q| ≤ ‖z.1 - k_emb q‖ := by
        simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (z.1 - k_emb q) q
      have hz_eval : (z.1 - k_emb q : X → ℝ) q = ∑ i : ι, w i * dist (p i) q := by
        have hcoe_sum : (z.1 : X → ℝ) q = ∑ i : ι, w i * (k_emb (p i) : X → ℝ) q := by
          classical
          rw [← hz_eq]
          simp_rw [← hp]
          have hval : ∀ s : Finset ι,
              ((∑ i ∈ s, w i • k_emb (p i) : lp (fun _ : X => ℝ) ∞) : X → ℝ) q =
                ∑ i ∈ s, w i * (k_emb (p i) : X → ℝ) q := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert j s hj ih =>
              rw [Finset.sum_insert hj, Finset.sum_insert hj, lp.coeFn_add, Pi.add_apply,
                lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih]
          exact hval Finset.univ
        simp only [Pi.sub_apply, hcoe_sum, hk_coe, dist_self, zero_sub,
          sub_neg_eq_add]
        have hsplit : ∑ i : ι, w i * (dist (p i) q - dist x₀ q) =
            (∑ i : ι, w i * dist (p i) q) - (∑ i : ι, w i) * dist x₀ q := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hsplit, hw1, one_mul, sub_add_cancel]
      have hterm_le : w i₀ * dist (p i₀) q ≤ ∑ i : ι, w i * dist (p i) q :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hw0 i) dist_nonneg) (Finset.mem_univ i₀)
      have hprod_lt : w i₀ * dist (p i₀) q < w i₀ * (ε / 2) := by
        have h1 : ∑ i : ι, w i * dist (p i) q ≤ |(z.1 - k_emb q : X → ℝ) q| := by
          rw [← hz_eval]; exact le_abs_self _
        exact lt_of_le_of_lt (hterm_le.trans (h1.trans heval_le))
          (lt_of_lt_of_le hnorm_lt (min_le_left _ _))
      have hpq_lt : dist (p i₀) q < ε / 2 := lt_of_mul_lt_mul_left hprod_lt hwi₀.le
      have he_pq : dist (e q) (e (p i₀)) < ε / 2 := by
        rw [he_isom.dist_eq, dist_comm]; exact hpq_lt
      have hzq_half : dist z (e q) < ε / 2 := lt_of_lt_of_le hzq (min_le_right _ _)
      linarith [dist_triangle z (e q) (e (p i₀))]
    have hzeq : z = e (p i₀) := dist_eq_zero.mp hdist0
    exact ⟨p i₀, hzeq.symm⟩
  exact ⟨C, hC_conv, e, ⟨he_isom.isEmbedding, he_closed⟩⟩

theorem locallyConnectedSpace_of_metrizable_anr (X : Type) [TopologicalSpace X]
    [MetrizableSpace X] [IsAbsoluteNeighborhoodRetract X] :
    LocallyConnectedSpace X := by
  by_cases hEmp : IsEmpty X
  · have : IsEmpty X := hEmp
    exact locallyConnectedSpace_iff_connected_subsets.mpr fun x => isEmptyElim x
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hEmp
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    obtain ⟨C, hC_conv, e, he_closed⟩ := exists_closedEmbedding_convex_lp x₀
    obtain ⟨U, r, hU_open, hrange_U, hr_cont, hr_ret⟩ :=
      IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract C e he_closed
    rw [locallyConnectedSpace_iff_connected_subsets]
    intro x W hW
    have hex_U : e x ∈ U := hrange_U ⟨x, rfl⟩
    have hr_at : ContinuousAt r (e x) := hr_cont.continuousAt (hU_open.mem_nhds hex_U)
    have hpre : U ∩ r ⁻¹' W ∈ 𝓝 (e x) :=
      Filter.inter_mem (hU_open.mem_nhds hex_U) (hr_at.preimage_mem_nhds (by rwa [hr_ret x]))
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.mp hpre
    let B : Set C := Metric.ball (e x) δ
    let S : Set (lp (fun _ : X => ℝ) ∞) := C ∩ Metric.ball (e x).1 δ
    have hS_conv : Convex ℝ S := hC_conv.inter (convex_ball (e x).1 δ)
    have hS_pre : IsPreconnected S := hS_conv.isPreconnected
    let inc : S → C := fun y => ⟨y.1, y.2.1⟩
    have hinc_cont : Continuous inc := continuous_subtype_val.subtype_mk _
    have hB_eq : B = inc '' Set.univ := by
      ext z
      simp only [B, Metric.mem_ball, Set.image_univ, Set.mem_range]
      constructor
      · intro hz
        exact ⟨⟨z.1, z.2, hz⟩, rfl⟩
      · rintro ⟨⟨y, hyC, hyB⟩, rfl⟩
        exact hyB
    have hB_pre : IsPreconnected B := by
      rw [hB_eq]
      have : PreconnectedSpace S := Subtype.preconnectedSpace hS_pre
      exact isPreconnected_univ.image inc hinc_cont.continuousOn
    refine ⟨r '' B, ?_, hB_pre.image r (hr_cont.mono fun z hz => (hball_sub hz).1), ?_⟩
    · have hopen_pre : IsOpen (e ⁻¹' B) := Metric.isOpen_ball.preimage he_closed.continuous
      have hx_pre : x ∈ e ⁻¹' B := Metric.mem_ball_self hδ
      refine Filter.mem_of_superset (hopen_pre.mem_nhds hx_pre) fun y hy => ?_
      exact ⟨e y, hy, hr_ret y⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hball_sub hz).2

theorem chartedSpace_of_isEmpty {X : Type*} [TopologicalSpace X] (hEmp : IsEmpty X) (n : ℕ) :
    Nonempty (ChartedSpace (Fin n → ℝ) X) := by
  have : IsEmpty X := hEmp
  exact ⟨{
    atlas := ∅
    chartAt := isEmptyElim
    mem_chart_source := isEmptyElim
    chart_mem_atlas := isEmptyElim
  }⟩

lemma subsingleton_of_isPreconnected_dim_zero {X : Type*} [TopologicalSpace X] [T1Space X]
    (hdim : HasLebesgueCoveringDimensionLE X 0) {S : Set X} (hS : IsPreconnected S) :
    S.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  let 𝓤 : Set (Set X) := {{x}ᶜ, {y}ᶜ}
  have h𝓤_fin : 𝓤.Finite := (Set.finite_singleton _).insert _
  have h𝓤_open : ∀ U ∈ 𝓤, IsOpen U := by
    rintro U (rfl | rfl) <;> exact isOpen_compl_singleton
  have h𝓤_cov : ⋃₀ 𝓤 = Set.univ := by
    ext z
    simp only [𝓤, Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_univ, iff_true]
    by_cases hzx : z = x
    · exact Or.inr (hzx ▸ hxy)
    · exact Or.inl hzx
  obtain ⟨𝓥, _, h𝓥_open, h𝓥_cov, h𝓥_ref, h𝓥_mult⟩ := hdim 𝓤 h𝓤_fin h𝓤_open h𝓤_cov
  have hx_cov : x ∈ ⋃₀ 𝓥 := h𝓥_cov.symm ▸ Set.mem_univ x
  obtain ⟨Vx, hVx_mem, hxVx⟩ := Set.mem_sUnion.mp hx_cov
  have hVxc_eq : Vxᶜ = ⋃₀ (𝓥 \ {Vx}) := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hznot
      have hz_cov : z ∈ ⋃₀ 𝓥 := h𝓥_cov.symm ▸ Set.mem_univ z
      obtain ⟨W, hW_mem, hzW⟩ := Set.mem_sUnion.mp hz_cov
      exact ⟨W, ⟨hW_mem, fun hWV => hznot (hWV ▸ hzW)⟩, hzW⟩
    · rintro ⟨W, ⟨hW_mem, hW_ne⟩, hzW⟩ hzVx
      have hpair_sub : ({Vx, W} : Set (Set X)) ⊆ {V ∈ 𝓥 | z ∈ V} := by
        rintro U (rfl | rfl)
        · exact ⟨hVx_mem, hzVx⟩
        · exact ⟨hW_mem, hzW⟩
      have hcard_pair : ({Vx, W} : Set (Set X)).encard = 2 := Set.encard_pair (Ne.symm hW_ne)
      have hle := (Set.encard_le_encard hpair_sub).trans (h𝓥_mult z)
      rw [hcard_pair] at hle
      norm_num at hle
  have hVxc_open : IsOpen Vxᶜ := by
    rw [hVxc_eq]
    exact isOpen_sUnion fun W hW => h𝓥_open W hW.1
  obtain ⟨U₀, hU₀_mem, hVx_sub⟩ := h𝓥_ref Vx hVx_mem
  have hy_not_Vx : y ∈ Vxᶜ := by
    rcases hU₀_mem with rfl | hsingleton
    · exact absurd (hVx_sub hxVx) (by simp)
    · rw [Set.mem_singleton_iff] at hsingleton
      subst hsingleton
      intro hyVx
      exact (hVx_sub hyVx) rfl
  have hinter_ne := hS Vx Vxᶜ (h𝓥_open Vx hVx_mem) hVxc_open
    (fun z _ => Classical.em (z ∈ Vx)) ⟨x, hx, hxVx⟩ ⟨y, hy, hy_not_Vx⟩
  simp [Set.inter_compl_self] at hinter_ne

theorem bing_borsuk_dim_zero (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X]
    (hdim : HasLebesgueCoveringDimensionEq X 0) :
    Nonempty (ChartedSpace (Fin 0 → ℝ) X) := by
  have : LocallyConnectedSpace X := locallyConnectedSpace_of_metrizable_anr X
  have hopen_sing : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    have hsub : (connectedComponent x).Subsingleton :=
      subsingleton_of_isPreconnected_dim_zero hdim.1 isPreconnected_connectedComponent
    have heq : connectedComponent x = {x} :=
      hsub.eq_singleton_of_mem mem_connectedComponent
    simpa [heq] using (isOpen_connectedComponent (x := x))
  let ch : X → OpenPartialHomeomorph X (Fin 0 → ℝ) := fun x =>
    { toFun := fun _ => 0
      invFun := fun _ => x
      source := {x}
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => Set.mem_singleton x
      left_inv' := fun y hy => (Set.mem_singleton_iff.mp hy).symm
      right_inv' := fun v _ => Subsingleton.elim 0 v
      open_source := hopen_sing x
      open_target := isOpen_univ
      continuousOn_toFun := continuousOn_const
      continuousOn_invFun := continuousOn_const }
  exact ⟨{
    atlas := Set.range ch
    chartAt := ch
    mem_chart_source := fun x => Set.mem_singleton x
    chart_mem_atlas := fun x => ⟨x, rfl⟩
  }⟩

theorem normalSpace_sum {Y W : Type*} [TopologicalSpace Y] [NormalSpace Y]
    [TopologicalSpace W] [NormalSpace W] :
    NormalSpace (Y ⊕ W) := by
  refine ⟨fun s t hs ht hst => ?_⟩
  have hs₁ : IsClosed (Sum.inl ⁻¹' s) := hs.preimage continuous_inl
  have ht₁ : IsClosed (Sum.inl ⁻¹' t) := ht.preimage continuous_inl
  have hst₁ : Disjoint (Sum.inl ⁻¹' s) (Sum.inl ⁻¹' t) := hst.preimage Sum.inl
  obtain ⟨U₁, V₁, hU₁, hV₁, hsU₁, htV₁, hUV₁⟩ := NormalSpace.normal _ _ hs₁ ht₁ hst₁
  have hs₂ : IsClosed (Sum.inr ⁻¹' s) := hs.preimage continuous_inr
  have ht₂ : IsClosed (Sum.inr ⁻¹' t) := ht.preimage continuous_inr
  have hst₂ : Disjoint (Sum.inr ⁻¹' s) (Sum.inr ⁻¹' t) := hst.preimage Sum.inr
  obtain ⟨U₂, V₂, hU₂, hV₂, hsU₂, htV₂, hUV₂⟩ := NormalSpace.normal _ _ hs₂ ht₂ hst₂
  refine ⟨Sum.inl '' U₁ ∪ Sum.inr '' U₂, Sum.inl '' V₁ ∪ Sum.inr '' V₂,
    (isOpenMap_inl _ hU₁).union (isOpenMap_inr _ hU₂),
    (isOpenMap_inl _ hV₁).union (isOpenMap_inr _ hV₂), ?_, ?_, ?_⟩
  · rintro (y | w) hmem
    · exact Or.inl ⟨y, hsU₁ hmem, rfl⟩
    · exact Or.inr ⟨w, hsU₂ hmem, rfl⟩
  · rintro (y | w) hmem
    · exact Or.inl ⟨y, htV₁ hmem, rfl⟩
    · exact Or.inr ⟨w, htV₂ hmem, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ (⟨y, hyU, rfl⟩ | ⟨w, hwU, rfl⟩) (⟨y', hyV, heq⟩ | ⟨w', hwV, heq⟩)
    · cases heq; exact Set.disjoint_left.mp hUV₁ hyU hyV
    · cases heq
    · cases heq
    · cases heq; exact Set.disjoint_left.mp hUV₂ hwU hwV

theorem anr_of_isClopen {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] {C : Set X} (hC : IsClopen C) (hC_ne : C.Nonempty) :
    IsAbsoluteNeighborhoodRetract ↥C := by
  classical
  refine ⟨fun Y _ _ e he => ?_⟩
  let W := ↥(Cᶜ)
  have : NormalSpace (Y ⊕ W) := normalSpace_sum
  let e_X : X → Y ⊕ W := fun x =>
    if hx : x ∈ C then Sum.inl (e ⟨x, hx⟩) else Sum.inr ⟨x, hx⟩
  have he_X_cont : Continuous e_X := by
    rw [continuous_def]
    intro O hO
    have hpre : e_X ⁻¹' O =
        (Subtype.val : ↥C → X) '' (e ⁻¹' (Sum.inl ⁻¹' O)) ∪
          (Subtype.val : W → X) '' (Sum.inr ⁻¹' O) := by
      ext x
      by_cases hx : x ∈ C
      · simp only [e_X, dif_pos hx, Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
        constructor
        · intro h; exact Or.inl ⟨x, hx, h, rfl⟩
        · rintro (⟨x', hx', h, rfl⟩ | ⟨x', hx', _, rfl⟩)
          · exact h
          · exact absurd hx hx'
      · simp only [e_X, dif_neg hx, Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
        constructor
        · intro h; exact Or.inr ⟨x, hx, h, rfl⟩
        · rintro (⟨x', hx', _, rfl⟩ | ⟨x', hx', h, rfl⟩)
          · exact absurd hx' hx
          · exact h
    rw [hpre]
    exact (hC.isOpen.isOpenMap_subtype_val _ ((hO.preimage continuous_inl).preimage he.continuous)).union
      (hC.compl.isOpen.isOpenMap_subtype_val _ (hO.preimage continuous_inr))
  have he_X_inj : Function.Injective e_X := by
    intro x₁ x₂ h
    by_cases hx₁ : x₁ ∈ C <;> by_cases hx₂ : x₂ ∈ C
    · simp only [e_X, dif_pos hx₁, dif_pos hx₂, Sum.inl.injEq] at h
      exact congrArg Subtype.val (he.injective h)
    · simp [e_X, dif_pos hx₁, dif_neg hx₂] at h
    · simp [e_X, dif_neg hx₁, dif_pos hx₂] at h
    · simp only [e_X, dif_neg hx₁, dif_neg hx₂, Sum.inr.injEq] at h
      exact congrArg Subtype.val h
  have he_X_closedMap : IsClosedMap e_X := by
    intro F hF
    have himg : e_X '' F =
        Sum.inl '' (e '' ((Subtype.val : ↥C → X) ⁻¹' F)) ∪
          Sum.inr '' ((Subtype.val : W → X) ⁻¹' F) := by
      ext z
      rcases z with y | w
      · simp only [Set.mem_image, Set.mem_union, reduceCtorEq, and_false, exists_false, or_false,
          Set.mem_preimage, Subtype.exists, Sum.inl.injEq]
        constructor
        · rintro ⟨x, hxF, h⟩
          by_cases hxC : x ∈ C
          · simp only [e_X, dif_pos hxC, Sum.inl.injEq] at h
            exact ⟨y, ⟨x, hxC, hxF, h⟩, rfl⟩
          · simp [e_X, dif_neg hxC] at h
        · rintro ⟨_, ⟨x, hxC, hxF, rfl⟩, rfl⟩
          exact ⟨x, hxF, by simp [e_X, dif_pos hxC]⟩
      · simp only [Set.mem_image, Set.mem_union, reduceCtorEq, and_false, exists_false, false_or,
          Set.mem_preimage, Subtype.exists, Sum.inr.injEq]
        constructor
        · rintro ⟨x, hxF, h⟩
          by_cases hxC : x ∈ C
          · simp [e_X, dif_pos hxC] at h
          · simp only [e_X, dif_neg hxC, Sum.inr.injEq] at h
            exact ⟨x, hxC, hxF, h⟩
        · rintro ⟨x, hxC, hxF, hw⟩
          rw [← hw]
          exact ⟨x, hxF, by simp [e_X, dif_neg hxC]⟩
    rw [himg]
    exact (isClosedMap_inl _ (he.isClosedMap _ (hF.preimage continuous_subtype_val))).union
      (isClosedMap_inr _ (hF.preimage continuous_subtype_val))
  have he_X : Topology.IsClosedEmbedding e_X :=
    .of_continuous_injective_isClosedMap he_X_cont he_X_inj he_X_closedMap
  obtain ⟨UZ, rZ, hUZ_open, hrange_UZ, hrZ_cont, hrZ_ret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract (Y ⊕ W) e_X he_X
  let U₀ : Set Y := Sum.inl ⁻¹' UZ
  have hU₀_open : IsOpen U₀ := hUZ_open.preimage continuous_inl
  let f₀ : Y → X := fun y => rZ (Sum.inl y)
  have hf₀_cont : ContinuousOn f₀ U₀ :=
    hrZ_cont.comp continuous_inl.continuousOn fun _ hy => hy
  let UY : Set Y := U₀ ∩ f₀ ⁻¹' C
  have hUY_open : IsOpen UY := hf₀_cont.isOpen_inter_preimage hU₀_open hC.isOpen
  obtain ⟨x₀, hx₀C⟩ := hC_ne
  let rY : Y → ↥C := fun y => if hy : f₀ y ∈ C then ⟨f₀ y, hy⟩ else ⟨x₀, hx₀C⟩
  have hrange_UY : Set.range e ⊆ UY := by
    rintro _ ⟨c, rfl⟩
    have hec : Sum.inl (e c) = e_X c.1 := by simp [e_X, dif_pos c.2]
    refine ⟨?_, ?_⟩
    · change Sum.inl (e c) ∈ UZ
      rw [hec]; exact hrange_UZ ⟨c.1, rfl⟩
    · change rZ (Sum.inl (e c)) ∈ C
      rw [hec, hrZ_ret c.1]; exact c.2
  have hrY_cont : ContinuousOn rY UY := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (hf₀_cont.mono Set.inter_subset_left).congr fun y hy => ?_
    have hyC : f₀ y ∈ C := hy.2
    dsimp only [Function.comp_apply, rY]
    rw [dif_pos hyC]
  have hrY_ret : ∀ c : ↥C, rY (e c) = c := by
    intro c
    have hec : Sum.inl (e c) = e_X c.1 := by simp [e_X, dif_pos c.2]
    have hf₀_c : f₀ (e c) = c.1 := by change rZ (Sum.inl (e c)) = c.1; rw [hec, hrZ_ret c.1]
    apply Subtype.ext
    dsimp only [rY]
    rw [dif_pos (hf₀_c.symm ▸ c.2)]
    exact hf₀_c
  exact ⟨UY, rY, hUY_open, hrange_UY, hrY_cont, hrY_ret⟩

lemma map_mem_connectedComponent {X : Type*} [TopologicalSpace X] {x y : X}
    (f : X ≃ₜ X) (hf : f x = y) {z : X} (hz : z ∈ connectedComponent x) :
    f z ∈ connectedComponent y := by
  have hconn : IsPreconnected (f '' connectedComponent x) :=
    isPreconnected_connectedComponent.image f f.continuous.continuousOn
  have hsub : f '' connectedComponent x ⊆ connectedComponent y := by
    rw [← hf]
    exact hconn.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
  exact hsub ⟨z, hz, rfl⟩

lemma exists_homeomorph_component_of_map {X : Type*} [TopologicalSpace X] {x y : X}
    (f : X ≃ₜ X) (hf : f x = y) :
    ∃ e : ↥(connectedComponent x) ≃ₜ ↥(connectedComponent y),
      ∀ z : ↥(connectedComponent x), (e z).1 = f z.1 := by
  have hsymm : f.symm y = x := by rw [← hf, f.symm_apply_apply]
  exact ⟨{
    toFun := fun z => ⟨f z.1, map_mem_connectedComponent f hf z.2⟩
    invFun := fun w => ⟨f.symm w.1, map_mem_connectedComponent f.symm hsymm w.2⟩
    left_inv := fun z => Subtype.ext (f.symm_apply_apply z.1)
    right_inv := fun w => Subtype.ext (f.apply_symm_apply w.1)
    continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _
  }, fun _ => rfl⟩

theorem homogeneousSpace_connectedComponent {X : Type*} [TopologicalSpace X]
    [HomogeneousSpace X] (x₀ : X) :
    HomogeneousSpace ↥(connectedComponent x₀) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, hf⟩ := HomogeneousSpace.is_transitive a.1 b.1
  have ha_eq : connectedComponent a.1 = connectedComponent x₀ :=
    (connectedComponent_eq a.2).symm
  have hb_eq : connectedComponent b.1 = connectedComponent x₀ :=
    (connectedComponent_eq b.2).symm
  have hfwd : ∀ z : ↥(connectedComponent x₀), f z.1 ∈ connectedComponent x₀ := by
    intro z
    have hz_a : z.1 ∈ connectedComponent a.1 := by rw [ha_eq]; exact z.2
    have hfz_b : f z.1 ∈ connectedComponent b.1 := map_mem_connectedComponent f hf hz_a
    rwa [hb_eq] at hfz_b
  have hbwd : ∀ w : ↥(connectedComponent x₀), f.symm w.1 ∈ connectedComponent x₀ := by
    intro w
    have hsymm : f.symm b.1 = a.1 := by rw [← hf, f.symm_apply_apply]
    have hw_b : w.1 ∈ connectedComponent b.1 := by rw [hb_eq]; exact w.2
    have hfw_a : f.symm w.1 ∈ connectedComponent a.1 := map_mem_connectedComponent f.symm hsymm hw_b
    rwa [ha_eq] at hfw_a
  refine ⟨{
    toFun := fun z => ⟨f z.1, hfwd z⟩
    invFun := fun w => ⟨f.symm w.1, hbwd w⟩
    left_inv := fun z => Subtype.ext (f.symm_apply_apply z.1)
    right_inv := fun w => Subtype.ext (f.apply_symm_apply w.1)
    continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _
  }, Subtype.ext hf⟩

lemma hasLebesgueCoveringDimensionLE_of_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) {m : ℕ}
    (hA : HasLebesgueCoveringDimensionLE A m) :
    HasLebesgueCoveringDimensionLE B m := by
  intro 𝓤 h𝓤_fin h𝓤_open h𝓤_cov
  let 𝓤A : Set (Set A) := (fun U => h ⁻¹' U) '' 𝓤
  have h𝓤A_fin : 𝓤A.Finite := h𝓤_fin.image _
  have h𝓤A_open : ∀ U ∈ 𝓤A, IsOpen U := by
    rintro _ ⟨U, hU, rfl⟩
    exact (h𝓤_open U hU).preimage h.continuous
  have h𝓤A_cov : ⋃₀ 𝓤A = Set.univ := by
    ext a
    simp only [𝓤A, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_preimage,
      Set.mem_univ, iff_true]
    have hb : h a ∈ ⋃₀ 𝓤 := h𝓤_cov.symm ▸ Set.mem_univ (h a)
    exact Set.mem_sUnion.mp hb
  obtain ⟨𝓥A, h𝓥A_fin, h𝓥A_open, h𝓥A_cov, h𝓥A_ref, h𝓥A_mult⟩ :=
    hA 𝓤A h𝓤A_fin h𝓤A_open h𝓤A_cov
  let 𝓥 : Set (Set B) := (fun V => h.symm ⁻¹' V) '' 𝓥A
  refine ⟨𝓥, h𝓥A_fin.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    exact (h𝓥A_open V hV).preimage h.symm.continuous
  · ext b
    simp only [𝓥, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_preimage,
      Set.mem_univ, iff_true]
    have ha : h.symm b ∈ ⋃₀ 𝓥A := h𝓥A_cov.symm ▸ Set.mem_univ (h.symm b)
    exact Set.mem_sUnion.mp ha
  · rintro _ ⟨V, hV, rfl⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hVU⟩ := h𝓥A_ref V hV
    refine ⟨U, hU, fun b hb => ?_⟩
    have := hVU hb
    simpa using this
  · intro b
    have himg : {W ∈ 𝓥 | b ∈ W} = (fun V => h.symm ⁻¹' V) '' {V ∈ 𝓥A | h.symm b ∈ V} := by
      ext W
      simp only [𝓥, Set.mem_sep_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨V, hV, rfl⟩, hbV⟩
        exact ⟨V, ⟨hV, hbV⟩, rfl⟩
      · rintro ⟨V, ⟨hV, hbV⟩, rfl⟩
        exact ⟨⟨V, hV, rfl⟩, hbV⟩
    rw [himg]
    exact (Set.encard_image_le _ _).trans (h𝓥A_mult (h.symm b))

theorem hasLebesgueCoveringDimensionLE_iff_connectedComponent {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] [HomogeneousSpace X] (x₀ : X) (m : ℕ) :
    HasLebesgueCoveringDimensionLE X m ↔
      HasLebesgueCoveringDimensionLE ↥(connectedComponent x₀) m := by
  classical
  let C₀ := connectedComponent x₀
  constructor
  · intro hX 𝓤₀ h𝓤₀_fin h𝓤₀_open h𝓤₀_cov
    let liftU : Set ↥C₀ → Set X := fun U => (Subtype.val : ↥C₀ → X) '' U
    let 𝓤 : Set (Set X) := insert C₀ᶜ (liftU '' 𝓤₀)
    have h𝓤_fin : 𝓤.Finite := (h𝓤₀_fin.image liftU).insert C₀ᶜ
    have h𝓤_open : ∀ U ∈ 𝓤, IsOpen U := by
      rintro U (rfl | ⟨U₀, hU₀, rfl⟩)
      · exact isClosed_connectedComponent.isOpen_compl
      · exact isOpen_connectedComponent.isOpenMap_subtype_val U₀ (h𝓤₀_open U₀ hU₀)
    have h𝓤_cov : ⋃₀ 𝓤 = Set.univ := by
      ext x
      simp only [𝓤, Set.sUnion_insert, Set.mem_union, Set.mem_compl_iff, Set.mem_sUnion,
        Set.mem_image, exists_exists_and_eq_and, Set.mem_univ, iff_true]
      by_cases hx : x ∈ C₀
      · right
        have hc : (⟨x, hx⟩ : ↥C₀) ∈ ⋃₀ 𝓤₀ := h𝓤₀_cov.symm ▸ Set.mem_univ _
        obtain ⟨U₀, hU₀, hxc⟩ := Set.mem_sUnion.mp hc
        exact ⟨U₀, hU₀, ⟨x, hx⟩, hxc, rfl⟩
      · exact Or.inl hx
    obtain ⟨𝓥, h𝓥_fin, h𝓥_open, h𝓥_cov, h𝓥_ref, h𝓥_mult⟩ :=
      hX 𝓤 h𝓤_fin h𝓤_open h𝓤_cov
    let 𝓥' : Set (Set X) := {V ∈ 𝓥 | (V ∩ C₀).Nonempty}
    let res : Set X → Set ↥C₀ := fun V => (Subtype.val : ↥C₀ → X) ⁻¹' V
    refine ⟨res '' 𝓥', (h𝓥_fin.subset fun _ h => h.1).image res, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨V, hV, rfl⟩
      exact (h𝓥_open V hV.1).preimage continuous_subtype_val
    · ext c
      simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, res, Set.mem_preimage,
        Set.mem_univ, iff_true]
      have hc_cov : c.1 ∈ ⋃₀ 𝓥 := h𝓥_cov.symm ▸ Set.mem_univ c.1
      obtain ⟨V, hV, hcV⟩ := Set.mem_sUnion.mp hc_cov
      exact ⟨V, ⟨hV, ⟨c.1, hcV, c.2⟩⟩, hcV⟩
    · rintro _ ⟨V, ⟨hV_mem, z, hzV, hzC⟩, rfl⟩
      obtain ⟨U, hU_mem, hVU⟩ := h𝓥_ref V hV_mem
      rcases hU_mem with rfl | ⟨U₀, hU₀_mem, rfl⟩
      · exact absurd hzC (hVU hzV)
      · refine ⟨U₀, hU₀_mem, fun c hc => ?_⟩
        obtain ⟨c', hc'U₀, hc'_eq⟩ := hVU hc
        have : c' = c := Subtype.ext hc'_eq
        rwa [← this]
    · intro c
      have hsub : {W₀ ∈ res '' 𝓥' | c ∈ W₀} ⊆ res '' {V ∈ 𝓥 | c.1 ∈ V} := by
        rintro _ ⟨⟨V, ⟨hV_mem, _⟩, rfl⟩, hcV⟩
        exact ⟨V, ⟨hV_mem, hcV⟩, rfl⟩
      exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans (h𝓥_mult c.1))
  · intro hC₀ 𝓤 h𝓤_fin h𝓤_open h𝓤_cov
    have : Finite 𝓤 := h𝓤_fin.to_subtype
    let Comps : Set (Set X) := Set.range (connectedComponent : X → Set X)
    have hComp_dim : ∀ C : Comps, HasLebesgueCoveringDimensionLE ↥C.1 m := by
      intro C
      obtain ⟨xC, hxC⟩ := C.2
      obtain ⟨f, hf⟩ := HomogeneousSpace.is_transitive x₀ xC
      obtain ⟨e₀, _⟩ := exists_homeomorph_component_of_map f hf
      let eC : ↥C₀ ≃ₜ ↥C.1 := e₀.trans (Homeomorph.setCongr hxC)
      exact hasLebesgueCoveringDimensionLE_of_homeomorph eC hC₀
    have hComp_ref : ∀ C : Comps,
        ∃ (𝓦 : Set (Set ↥C.1)) (ch : 𝓦 → 𝓤),
          (∀ W : 𝓦, IsOpen W.1) ∧
          ⋃₀ 𝓦 = Set.univ ∧
          (∀ W : 𝓦, W.1 ⊆ (Subtype.val : ↥C.1 → X) ⁻¹' (ch W).1) ∧
          (∀ c : ↥C.1, {W ∈ 𝓦 | c ∈ W}.encard ≤ (m + 1 : ℕ)) := by
      intro C
      let 𝓤C : Set (Set ↥C.1) := (fun U => (Subtype.val : ↥C.1 → X) ⁻¹' U) '' 𝓤
      have h𝓤C_cov : ⋃₀ 𝓤C = Set.univ := by
        ext c
        simp only [𝓤C, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_preimage,
          Set.mem_univ, iff_true]
        have hc : c.1 ∈ ⋃₀ 𝓤 := h𝓤_cov.symm ▸ Set.mem_univ c.1
        exact Set.mem_sUnion.mp hc
      obtain ⟨𝓦, _, h𝓦_open, h𝓦_cov, h𝓦_ref, h𝓦_mult⟩ :=
        hComp_dim C 𝓤C (h𝓤_fin.image _)
          (by rintro _ ⟨U, hU, rfl⟩; exact (h𝓤_open U hU).preimage continuous_subtype_val)
          h𝓤C_cov
      have hex_U : ∀ W : 𝓦, ∃ U : 𝓤, W.1 ⊆ (Subtype.val : ↥C.1 → X) ⁻¹' U.1 := by
        intro W
        obtain ⟨_, ⟨U, hU, rfl⟩, hsub⟩ := h𝓦_ref W.1 W.2
        exact ⟨⟨U, hU⟩, hsub⟩
      choose ch hch using hex_U
      exact ⟨𝓦, ch, fun W => h𝓦_open W.1 W.2, h𝓦_cov, hch, h𝓦_mult⟩
    choose 𝓦 ch h𝓦_open h𝓦_cov hch_sub h𝓦_mult using hComp_ref
    let V_of : 𝓤 → Set X := fun U =>
      ⋃ (C : Comps) (W : 𝓦 C) (_ : ch C W = U), (Subtype.val : ↥C.1 → X) '' W.1
    let 𝓥 : Set (Set X) := Set.range V_of
    refine ⟨𝓥, Set.finite_range V_of, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨U, rfl⟩
      refine isOpen_iUnion fun C => isOpen_iUnion fun W => isOpen_iUnion fun _ => ?_
      obtain ⟨xC, hxC⟩ := C.2
      have hopen_C : IsOpen C.1 := hxC ▸ isOpen_connectedComponent
      exact hopen_C.isOpenMap_subtype_val W.1 (h𝓦_open C W)
    · refine Set.eq_univ_of_forall fun x => ?_
      let Cx : Comps := ⟨connectedComponent x, x, rfl⟩
      let cx : ↥Cx.1 := ⟨x, mem_connectedComponent⟩
      have hx_cov : cx ∈ ⋃₀ 𝓦 Cx := (h𝓦_cov Cx).symm ▸ Set.mem_univ cx
      obtain ⟨W, hW_mem, hxW⟩ := Set.mem_sUnion.mp hx_cov
      let Wx : 𝓦 Cx := ⟨W, hW_mem⟩
      refine Set.mem_sUnion.mpr ⟨V_of (ch Cx Wx), ⟨ch Cx Wx, rfl⟩, ?_⟩
      exact Set.mem_iUnion.mpr ⟨Cx, Set.mem_iUnion.mpr ⟨Wx, Set.mem_iUnion.mpr ⟨rfl, cx, hxW, rfl⟩⟩⟩
    · rintro _ ⟨U, rfl⟩
      refine ⟨U.1, U.2, ?_⟩
      rintro x hx
      simp only [V_of, Set.mem_iUnion, Set.mem_image] at hx
      obtain ⟨C, W, hWU, c, hcW, rfl⟩ := hx
      have hsub : c.1 ∈ (ch C W).1 := hch_sub C W hcW
      rwa [hWU] at hsub
    · intro x
      let Cx : Comps := ⟨connectedComponent x, x, rfl⟩
      let cx : ↥Cx.1 := ⟨x, mem_connectedComponent⟩
      let mapSet : Set ↥Cx.1 → Set X := fun W =>
        if hW : W ∈ 𝓦 Cx then V_of (ch Cx ⟨W, hW⟩) else ∅
      have hsub_img : {V ∈ 𝓥 | x ∈ V} ⊆ mapSet '' {W ∈ 𝓦 Cx | cx ∈ W} := by
        rintro _ ⟨⟨U, rfl⟩, hxV⟩
        simp only [V_of, Set.mem_iUnion, Set.mem_image] at hxV
        obtain ⟨C, W, hWU, c, hcW, hcx⟩ := hxV
        obtain ⟨xC, hxC_eq⟩ := C.2
        have hC_eq : C.1 = Cx.1 := by
          rw [← hxC_eq]
          have hx_in_xC : x ∈ connectedComponent xC := hxC_eq.symm ▸ (hcx ▸ c.2)
          exact connectedComponent_eq hx_in_xC
        have hC_sub : C = Cx := Subtype.ext hC_eq
        subst hC_sub
        have hc_eq : c = cx := Subtype.ext hcx
        rw [hc_eq] at hcW
        refine ⟨W.1, ⟨W.2, hcW⟩, ?_⟩
        dsimp only [mapSet]
        rw [dif_pos W.2, Subtype.eta, hWU]
      exact (Set.encard_le_encard hsub_img).trans
        ((Set.encard_image_le _ _).trans (h𝓦_mult Cx cx))

theorem hasLebesgueCoveringDimensionEq_connectedComponent {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] [HomogeneousSpace X] (x₀ : X) {n : ℕ}
    (hdim : HasLebesgueCoveringDimensionEq X n) :
    HasLebesgueCoveringDimensionEq ↥(connectedComponent x₀) n := by
  refine ⟨(hasLebesgueCoveringDimensionLE_iff_connectedComponent x₀ n).mp hdim.1,
    fun m hm hle => hdim.2 m hm
      ((hasLebesgueCoveringDimensionLE_iff_connectedComponent x₀ m).mpr hle)⟩

theorem chartedSpace_of_open_homeomorph_component {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] [HomogeneousSpace X] (x₀ : X) {n : ℕ}
    {U : Set ↥(connectedComponent x₀)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (φ : ↥U ≃ₜ (Fin n → ℝ)) :
    Nonempty (ChartedSpace (Fin n → ℝ) X) := by
  classical
  let C₀ := connectedComponent x₀
  let U' : Set X := (Subtype.val : ↥C₀ → X) '' U
  have hU'_open : IsOpen U' := isOpen_connectedComponent.isOpenMap_subtype_val U hU_open
  have hmem_U' : ∀ x ∈ U', ∃ hxC : x ∈ C₀, (⟨x, hxC⟩ : ↥C₀) ∈ U := by
    rintro x ⟨c, hcU, rfl⟩
    exact ⟨c.2, hcU⟩
  let ψ : ↥U' ≃ₜ ↥U :=
    { toFun := fun x => ⟨⟨x.1, (hmem_U' x.1 x.2).choose⟩, (hmem_U' x.1 x.2).choose_spec⟩
      invFun := fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun u => by ext; rfl
      continuous_toFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let φ' : ↥U' ≃ₜ (Fin n → ℝ) := ψ.trans φ
  obtain ⟨u₀, hu₀U⟩ := hU_ne
  let p₀ : X := u₀.1
  have hp₀_U' : p₀ ∈ U' := ⟨u₀, hu₀U, rfl⟩
  let e₀ : OpenPartialHomeomorph X (Fin n → ℝ) :=
    { toFun := fun x => if hx : x ∈ U' then φ' ⟨x, hx⟩ else 0
      invFun := fun v => (φ'.symm v).1
      source := U'
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun v _ => (φ'.symm v).2
      left_inv' := fun x hx => by
        simp only [dif_pos hx]
        exact congrArg Subtype.val (φ'.symm_apply_apply ⟨x, hx⟩)
      right_inv' := fun v _ => by
        simp only [dif_pos (φ'.symm v).2, Subtype.eta, φ'.apply_symm_apply]
      open_source := hU'_open
      open_target := isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine φ'.continuous.congr fun x => ?_
        dsimp only [Set.domRestrict]
        rw [dif_pos x.2]
      continuousOn_invFun :=
        (continuous_subtype_val.comp φ'.symm.continuous).continuousOn }
  have hex_hom : ∀ x : X, ∃ h : X ≃ₜ X, h x = p₀ :=
    fun x => HomogeneousSpace.is_transitive x p₀
  choose h_at hh_at using hex_hom
  let ch : X → OpenPartialHomeomorph X (Fin n → ℝ) :=
    fun x => (h_at x).toOpenPartialHomeomorph.trans e₀
  exact ⟨{
    atlas := Set.range ch
    chartAt := ch
    mem_chart_source := fun x => by
      simp [ch, hh_at x, e₀, hp₀_U']
    chart_mem_atlas := fun x => ⟨x, rfl⟩
  }⟩

/-- **Low-dimensional Bing–Borsuk theorem (`n = 1` or `n = 2`, solved by Bing–Borsuk 1965)**:
every connected `n`-dimensional metrizable homogeneous ANR with `n ∈ {1, 2}` contains a nonempty
open subset homeomorphic to `Fin n → ℝ`. -/
def H1 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 2) →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [IsAbsoluteNeighborhoodRetract Y],
      HasLebesgueCoveringDimensionEq Y n →
      ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ Nonempty (U ≃ₜ (Fin n → ℝ))

/-- **Higher-dimensional Bing–Borsuk conjecture (`n ≥ 3`, open core)**:
every connected `n`-dimensional metrizable homogeneous ANR with `3 ≤ n` contains a nonempty
open subset homeomorphic to `Fin n → ℝ`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [IsAbsoluteNeighborhoodRetract Y],
      HasLebesgueCoveringDimensionEq Y n →
      ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ Nonempty (U ≃ₜ (Fin n → ℝ))

theorem main : H1 → H2 → type_of% @BingBorsuk.bing_borsuk_conjecture := by
  intro h1 h2 n X _ _ _ _ hdim
  by_cases hEmp : IsEmpty X
  · exact chartedSpace_of_isEmpty hEmp n
  · by_cases hn0 : n = 0
    · subst hn0
      exact bing_borsuk_dim_zero X hdim
    · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hEmp
      have : LocallyConnectedSpace X := locallyConnectedSpace_of_metrizable_anr X
      let Y : Type := ↥(connectedComponent x₀)
      have : ConnectedSpace Y := Subtype.connectedSpace isConnected_connectedComponent
      have : HomogeneousSpace Y := homogeneousSpace_connectedComponent x₀
      have : IsAbsoluteNeighborhoodRetract Y :=
        anr_of_isClopen isClopen_connectedComponent ⟨x₀, mem_connectedComponent⟩
      have hdimY : HasLebesgueCoveringDimensionEq Y n :=
        hasLebesgueCoveringDimensionEq_connectedComponent x₀ hdim
      by_cases hn12 : n = 1 ∨ n = 2
      · obtain ⟨U, hU_open, hU_ne, ⟨φ⟩⟩ := h1 n hn12 Y hdimY
        exact chartedSpace_of_open_homeomorph_component x₀ hU_open hU_ne φ
      · have hn3 : 3 ≤ n := by omega
        obtain ⟨U, hU_open, hU_ne, ⟨φ⟩⟩ := h2 n hn3 Y hdimY
        exact chartedSpace_of_open_homeomorph_component x₀ hU_open hU_ne φ

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R1

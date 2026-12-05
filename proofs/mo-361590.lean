import OMAStatements.S_mo_361590
import Mathlib

namespace OMA.P_mo_361590

open Set Metric Finset Filter Topology
open scoped BigOperators
open OMA.S_mo_361590
open OMA.S_mo_361590.SemidiskOpt
open OMA.S_mo_361590.ApertureBounds
open OMA.S_mo_361590.ApertureEncoding
open OMA.S_mo_361590.Containers

/-! ### Section 1: Semidisk optimization (Conjuncts 1 and 2) -/

section SemidiskSection
open scoped InnerProductSpace

private lemma oriented_imp_not_mem_interior (S : Finset Plane) (c : Plane)
    (h : Oriented (S : Set Plane) c) : c ∉ interior (convexHull ℝ (S : Set Plane)) := by
  obtain ⟨u, hu, hle⟩ := h
  have hsub : convexHull ℝ (S : Set Plane) ⊆ {y : Plane | ⟪u, y - c⟫_ℝ ≤ 0} := by
    refine convexHull_min hle ?_
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    have hEq : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hEq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith
  intro hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set t : ℝ := δ / (2 * ‖u‖)
  have ht_pos : 0 < t := by positivity
  have hmem : c + t • u ∈ Metric.ball c δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have : t * ‖u‖ = δ / 2 := by
      dsimp [t]
      field_simp [hu_pos.ne']
    linarith
  have hle0 := hsub (interior_subset (hball hmem))
  simp only [mem_ofPred_eq, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle0
  have hpos : 0 < t * ‖u‖ ^ 2 := by positivity
  linarith

private lemma mem_interior_comb {K : Set Plane} (hK : Convex ℝ K)
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ interior K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  rw [mem_interior]
  refine ⟨Metric.ball ((1 - t) • x + t • y) (t * r), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity)⟩
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  set z : Plane := y + t⁻¹ • (w - ((1 - t) • x + t • y))
  have hz_ball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * ‖w - ((1 - t) • x + t • y)‖ < t⁻¹ * (t * r) := by
            gcongr
      _ = r := by field_simp [ht0.ne']
  have hzK : z ∈ K := interior_subset (hball hz_ball)
  have hw_eq : w = (1 - t) • x + t • z := by
    dsimp [z]
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hw_eq]
  exact hK hx hzK (by linarith) ht0.le (by ring)

private lemma not_mem_interior_imp_oriented (S : Finset Plane) (hS : S.Nonempty) (c : Plane)
    (hc : c ∉ interior (convexHull ℝ (S : Set Plane))) : Oriented (S : Set Plane) c := by
  set K : Set Plane := convexHull ℝ (S : Set Plane)
  have hKconv : Convex ℝ K := convex_convexHull ℝ (S : Set Plane)
  have hKcomp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  have hKclosed : IsClosed K := hKcomp.isClosed
  by_cases hint : (interior K).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hint
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKconv.interior isOpen_interior hc
    let u : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
    have hfu : ∀ z, f z = ⟪u, z⟫_ℝ := fun z => by
      simp [u]
    have hu_ne : u ≠ 0 := by
      intro h0
      have hlt := hf y₀ hy₀
      rw [hfu, hfu, h0, inner_zero_left, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    refine ⟨u, hu_ne, ?_⟩
    intro x hx
    have hxK : x ∈ K := subset_convexHull ℝ (S : Set Plane) hx
    have hle_c : ⟪u, x⟫_ℝ ≤ ⟪u, c⟫_ℝ := by
      by_contra hgt
      push Not at hgt
      set d : ℝ := ⟪u, x⟫_ℝ - ⟪u, c⟫_ℝ
      have hd : 0 < d := sub_pos.mpr hgt
      have hlt0 : ⟪u, y₀⟫_ℝ < ⟪u, c⟫_ℝ := by
        simpa [hfu] using hf y₀ hy₀
      set e : ℝ := ⟪u, c⟫_ℝ - ⟪u, y₀⟫_ℝ
      have he : 0 < e := sub_pos.mpr hlt0
      set t : ℝ := d / (2 * (d + e))
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ 1 := by
        dsimp [t]
        rw [div_le_one (by positivity)]
        linarith
      have hmem : (1 - t) • x + t • y₀ ∈ interior K := mem_interior_comb hKconv hxK hy₀ ht0 ht1
      have hlt_comb : ⟪u, (1 - t) • x + t • y₀⟫_ℝ < ⟪u, c⟫_ℝ := by
        simpa [hfu] using hf _ hmem
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hlt_comb
      have hcalc : (1 - t) * ⟪u, x⟫_ℝ + t * ⟪u, y₀⟫_ℝ - ⟪u, c⟫_ℝ = d - t * (d + e) := by
        dsimp [d, e]; ring
      have htd : t * (d + e) = d / 2 := by
        dsimp [t]; field_simp [(show d + e ≠ 0 by linarith)]
      linarith
    rw [inner_sub_right]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hint
    by_cases hcK : c ∈ K
    · set V : Submodule ℝ Plane := vectorSpan ℝ (S : Set Plane)
      have hV_ne_top : V ≠ ⊤ := by
        intro htop
        obtain ⟨x₀, hx₀⟩ := hS
        have hspan : Submodule.span ℝ ((fun x : Plane => x - x₀) '' (S : Set Plane)) = ⊤ := by
          rw [← htop]
          dsimp [V]
          rw [vectorSpan_eq_span_vsub_set_right ℝ (show x₀ ∈ (S : Set Plane) from hx₀)]
          rfl
        have hfin2 : Module.finrank ℝ Plane = 2 := by simp [Plane]
        have hli : ∃ x₁ ∈ (S : Set Plane), ∃ x₂ ∈ (S : Set Plane),
            LinearIndependent ℝ ![x₁ - x₀, x₂ - x₀] := by
          have hne0 : ∃ x₁ ∈ (S : Set Plane), x₁ - x₀ ≠ 0 := by
            by_contra hall
            push Not at hall
            have hbot : Submodule.span ℝ ((fun x : Plane => x - x₀) '' (S : Set Plane)) = ⊥ := by
              rw [Submodule.span_eq_bot]
              rintro _ ⟨x, hx, rfl⟩
              exact hall x hx
            rw [hspan] at hbot
            have : Module.finrank ℝ (⊤ : Submodule ℝ Plane) = 0 := by
              rw [hbot]; simp
            rw [finrank_top, hfin2] at this
            omega
          obtain ⟨x₁, hx₁, hv₁⟩ := hne0
          have hne1 : ∃ x₂ ∈ (S : Set Plane), x₂ - x₀ ∉ Submodule.span ℝ ({x₁ - x₀} : Set Plane) := by
            by_contra hall
            push Not at hall
            have hle_sp : Submodule.span ℝ ((fun x : Plane => x - x₀) '' (S : Set Plane)) ≤
                Submodule.span ℝ ({x₁ - x₀} : Set Plane) := by
              rw [Submodule.span_le]
              rintro _ ⟨x, hx, rfl⟩
              exact hall x hx
            rw [hspan] at hle_sp
            have hfr := Submodule.finrank_mono hle_sp
            rw [finrank_top, hfin2] at hfr
            have hle1 : Module.finrank ℝ (Submodule.span ℝ ({x₁ - x₀} : Set Plane)) ≤ 1 := by
              exact le_trans (finrank_span_le_card _) (by simp)
            omega
          obtain ⟨x₂, hx₂, hv₂⟩ := hne1
          refine ⟨x₁, hx₁, x₂, hx₂, ?_⟩
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have h0 : g 0 • (x₁ - x₀) + g 1 • (x₂ - x₀) = 0 := by
            simpa [Fin.sum_univ_two] using hg
          have hg1 : g 1 = 0 := by
            by_contra h1
            have hmem : x₂ - x₀ ∈ Submodule.span ℝ ({x₁ - x₀} : Set Plane) := by
              have hEq : x₂ - x₀ = (-(g 1)⁻¹ * g 0) • (x₁ - x₀) := by
                have h2 : g 1 • (x₂ - x₀) = -(g 0 • (x₁ - x₀)) := eq_neg_of_add_eq_zero_right h0
                calc x₂ - x₀ = (g 1)⁻¹ • (g 1 • (x₂ - x₀)) := by
                        rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
                  _ = (g 1)⁻¹ • (-(g 0 • (x₁ - x₀))) := by rw [h2]
                  _ = (-(g 1)⁻¹ * g 0) • (x₁ - x₀) := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
              rw [hEq]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
            exact hv₂ hmem
          have hg0 : g 0 = 0 := by
            rw [hg1, zero_smul, add_zero] at h0
            exact (smul_eq_zero.mp h0).resolve_right hv₁
          intro i
          fin_cases i
          · exact hg0
          · exact hg1
        obtain ⟨x₁, hx₁, x₂, hx₂, hli⟩ := hli
        let L : (Fin 2 → ℝ) →ₗ[ℝ] Plane :=
          { toFun := fun a => a 0 • (x₁ - x₀) + a 1 • (x₂ - x₀)
            map_add' := fun a b => by simp [add_smul]; abel
            map_smul' := fun r a => by simp [smul_add, smul_smul] }
        have hL_inj : Function.Injective L := by
          rw [injective_iff_map_eq_zero]
          intro a ha
          have h0 := Fintype.linearIndependent_iff.mp hli a
            (by simpa [L, Fin.sum_univ_two] using ha)
          exact funext h0
        have hL_bij : Function.Bijective L :=
          ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (by simp [Plane])).mp hL_inj⟩
        let e : (Fin 2 → ℝ) ≃L[ℝ] Plane := (LinearEquiv.ofBijective L hL_bij).toContinuousLinearEquiv
        let U : Set (Fin 2 → ℝ) := {a | 0 < a 0 ∧ 0 < a 1 ∧ a 0 + a 1 < 1}
        have hUopen : IsOpen U := by
          have h1 : IsOpen {a : Fin 2 → ℝ | 0 < a 0} := isOpen_lt continuous_const (continuous_apply 0)
          have h2 : IsOpen {a : Fin 2 → ℝ | 0 < a 1} := isOpen_lt continuous_const (continuous_apply 1)
          have h3 : IsOpen {a : Fin 2 → ℝ | a 0 + a 1 < 1} :=
            isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const
          exact h1.inter (h2.inter h3)
        let W : Set Plane := (fun z => x₀ + z) '' (e '' U)
        have hWopen : IsOpen W := by
          have h1 : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hUopen
          exact (Homeomorph.addLeft x₀).isOpenMap _ h1
        have hWsub : W ⊆ K := by
          rintro _ ⟨_, ⟨a, ⟨ha0, ha1, ha01⟩, rfl⟩, rfl⟩
          have heval : e a = a 0 • (x₁ - x₀) + a 1 • (x₂ - x₀) := rfl
          have hrew : x₀ + e a = (1 - a 0 - a 1) • x₀ + a 0 • x₁ + a 1 • x₂ := by
            rw [heval, smul_sub, smul_sub]
            module
          dsimp only
          rw [hrew]
          have h0K : x₀ ∈ K := subset_convexHull ℝ (S : Set Plane) hx₀
          have h1K : x₁ ∈ K := subset_convexHull ℝ (S : Set Plane) hx₁
          have h2K : x₂ ∈ K := subset_convexHull ℝ (S : Set Plane) hx₂
          have h12 : (1 - a 0 - a 1) • x₀ + a 0 • x₁ + a 1 • x₂ =
              (1 - a 1) • (((1 - a 0 - a 1) / (1 - a 1)) • x₀ + (a 0 / (1 - a 1)) • x₁) + a 1 • x₂ := by
            have hne : 1 - a 1 ≠ 0 := by linarith
            rw [smul_add, smul_smul, smul_smul]
            congr 1
            · congr 1
              · congr 1; field_simp [hne]
              · congr 1; field_simp [hne]
          rw [h12]
          have hne : 0 < 1 - a 1 := by linarith
          have h01 : 0 ≤ 1 - a 0 - a 1 := by linarith
          refine hKconv (hKconv h0K h1K (div_nonneg h01 hne.le) (div_nonneg ha0.le hne.le) ?_)
            h2K hne.le ha1.le (by ring)
          field_simp [hne.ne']
          ring
        have hmemW : x₀ + e ![1 / 3, 1 / 3] ∈ W := by
          refine ⟨e ![1 / 3, 1 / 3], ⟨![1 / 3, 1 / 3], ?_, rfl⟩, rfl⟩
          norm_num [U]
        have hmemInt : x₀ + e ![1 / 3, 1 / 3] ∈ interior K :=
          interior_maximal hWsub hWopen hmemW
        rw [hint] at hmemInt
        exact hmemInt
      have hVorth : Vᗮ ≠ ⊥ := by
        intro hbot
        apply hV_ne_top
        have := congrArg Submodule.orthogonal hbot
        simpa [Submodule.orthogonal_orthogonal] using this
      obtain ⟨u, huV, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVorth
      refine ⟨u, hu_ne, ?_⟩
      intro x hx
      have hKaff : K ⊆ (affineSpan ℝ (S : Set Plane) : Set Plane) :=
        convexHull_min (subset_affineSpan ℝ (S : Set Plane)) (affineSpan ℝ (S : Set Plane)).convex
      have hsub : x - c ∈ V := by
        have hxA : x ∈ affineSpan ℝ (S : Set Plane) := subset_affineSpan ℝ _ hx
        have hcA : c ∈ affineSpan ℝ (S : Set Plane) := hKaff hcK
        have hmem := AffineSubspace.vsub_mem_direction hxA hcA
        rw [direction_affineSpan] at hmem
        simpa [V, vsub_eq_sub] using hmem
      have h0 : ⟪u, x - c⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact huV (x - c) hsub
      linarith
    · obtain ⟨f, α, hlt, hgt⟩ := geometric_hahn_banach_closed_point hKconv hKclosed hcK
      let u : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
      have hfu : ∀ z, f z = ⟪u, z⟫_ℝ := fun z => by simp [u]
      obtain ⟨x₀, hx₀⟩ := hS
      have hu_ne : u ≠ 0 := by
        intro h0
        have h1 : ⟪u, x₀⟫_ℝ < α := by simpa [hfu] using hlt x₀ (subset_convexHull ℝ _ hx₀)
        have h2 : α < ⟪u, c⟫_ℝ := by simpa [hfu] using hgt
        rw [h0, inner_zero_left] at h1 h2
        linarith
      refine ⟨u, hu_ne, ?_⟩
      intro x hx
      have h1 : ⟪u, x⟫_ℝ < α := by simpa [hfu] using hlt x (subset_convexHull ℝ _ hx)
      have h2 : α < ⟪u, c⟫_ℝ := by simpa [hfu] using hgt
      rw [inner_sub_right]
      linarith

private lemma oriented_iff_not_mem_interior (S : Finset Plane) (hS : S.Nonempty) (c : Plane) :
    Oriented (S : Set Plane) c ↔ c ∉ interior (convexHull ℝ (S : Set Plane)) :=
  ⟨oriented_imp_not_mem_interior S c, not_mem_interior_imp_oriented S hS c⟩

private lemma continuous_radius (S : Finset Plane) (hS : S.Nonempty) :
    Continuous (radius S hS) := by
  refine Metric.continuous_iff.mpr fun c ε hε => ⟨ε, hε, fun c' hc' => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hle : radius S hS c ≤ radius S hS c' + dist c c' := by
      unfold radius
      refine Finset.sup'_le hS _ fun x hx => ?_
      linarith [dist_triangle c c' x, Finset.le_sup' (dist c') hx]
    linarith [dist_comm c c']
  · have hle : radius S hS c' ≤ radius S hS c + dist c' c := by
      unfold radius
      refine Finset.sup'_le hS _ fun x hx => ?_
      linarith [dist_triangle c' c x, Finset.le_sup' (dist c) hx]
    linarith

private lemma semidisk_min_on_frontier (S : Finset Plane) (hS : S.Nonempty) :
    ∃ b ∈ frontier (convexHull ℝ (S : Set Plane)),
      Encloses (S : Set Plane) b (radius S hS b) ∧
      ∀ (c : Plane) (r : ℝ), Encloses (S : Set Plane) c r → radius S hS b ≤ r := by
  set K : Set Plane := convexHull ℝ (S : Set Plane)
  have hKconv : Convex ℝ K := convex_convexHull ℝ (S : Set Plane)
  have hKcomp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  have hKclosed : IsClosed K := hKcomp.isClosed
  have hfr_eq : frontier K = K \ interior K := by
    rw [frontier, hKclosed.closure_eq]
  have hfr_comp : IsCompact (frontier K) :=
    hKcomp.of_isClosed_subset isClosed_frontier (by rw [hfr_eq]; exact sdiff_subset)
  have hfr_ne : (frontier K).Nonempty := by
    obtain ⟨b₀, hb₀S, hb₀max⟩ := S.exists_max_image (fun x : Plane => x 0) hS
    refine ⟨b₀, ?_⟩
    rw [hfr_eq]
    refine ⟨subset_convexHull ℝ (S : Set Plane) hb₀S, ?_⟩
    refine oriented_imp_not_mem_interior S b₀ ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun x : Plane => x 0) h0
      simp at this
    · intro x hx
      have h1 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x - b₀⟫_ℝ = (x - b₀) 0 := by
        simp [EuclideanSpace.inner_single_left]
      rw [h1]
      have hle := hb₀max x hx
      change x 0 - b₀ 0 ≤ 0
      linarith
  obtain ⟨b, hb_fr, hb_min⟩ := hfr_comp.exists_isMinOn hfr_ne (continuous_radius S hS).continuousOn
  refine ⟨b, hb_fr, ?_, ?_⟩
  · refine ⟨?_, fun x hx => Finset.le_sup' (dist b) hx⟩
    rw [oriented_iff_not_mem_interior S hS b]
    rw [hfr_eq] at hb_fr
    exact hb_fr.2
  · intro c r ⟨hOr, hdist⟩
    have hc_not_int : c ∉ interior K := (oriented_iff_not_mem_interior S hS c).mp hOr
    have hrad_le_r : radius S hS c ≤ r := Finset.sup'_le hS _ fun x hx => hdist x hx
    suffices hle : radius S hS b ≤ radius S hS c by linarith
    by_cases hcK : c ∈ K
    · exact hb_min (by rw [hfr_eq]; exact ⟨hcK, hc_not_int⟩)
    · have ⟨x₀, hx₀⟩ := hS
      have hKne : K.Nonempty := ⟨x₀, subset_convexHull ℝ (S : Set Plane) hx₀⟩
      obtain ⟨p, hpK, hpmin⟩ :=
        hKcomp.exists_isMinOn hKne (continuous_const.dist continuous_id).continuousOn
      have hp_fr : p ∈ frontier K := by
        rw [hfr_eq]
        refine ⟨hpK, fun hpint => ?_⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hpint
        have hcp : 0 < ‖c - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hcK (h ▸ hpK))
        set t : ℝ := min (1 / 2) (δ / (2 * ‖c - p‖))
        have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        set q : Plane := (1 - t) • p + t • c
        have hq_ball : q ∈ Metric.ball p δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : q - p = t • (c - p) := by dsimp [q]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le]
          have htle : t ≤ δ / (2 * ‖c - p‖) := min_le_right _ _
          have : t * ‖c - p‖ ≤ δ / 2 := by
            calc t * ‖c - p‖ ≤ (δ / (2 * ‖c - p‖)) * ‖c - p‖ := by gcongr
              _ = δ / 2 := by field_simp [hcp.ne']
          linarith
        have hqK : q ∈ K := interior_subset (hball hq_ball)
        have hdist_q : ‖c - q‖ < ‖c - p‖ := by
          have hsub : c - q = (1 - t) • (c - p) := by dsimp [q]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
          nlinarith
        have hle_inf : ‖c - p‖ ≤ ‖c - q‖ := by
          have h := hpmin hqK
          simpa [dist_eq_norm] using h
        linarith
      have hproj : ∀ x ∈ K, ⟪c - p, x - p⟫_ℝ ≤ 0 := by
        intro x hxK
        by_contra hgt
        push Not at hgt
        set d : ℝ := ⟪c - p, x - p⟫_ℝ
        set t : ℝ := min 1 (d / (‖x - p‖ ^ 2 + 1))
        have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
        have ht1 : t ≤ 1 := min_le_left _ _
        have ht_le : t ≤ d / (‖x - p‖ ^ 2 + 1) := min_le_right _ _
        set q : Plane := (1 - t) • p + t • x
        have hqK : q ∈ K := hKconv hpK hxK (by linarith) ht0.le (by ring)
        have hle_norm : ‖c - p‖ ≤ ‖c - q‖ := by
          have h := hpmin hqK
          simpa [dist_eq_norm] using h
        have hsq_le : ‖c - p‖ ^ 2 ≤ ‖c - q‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
        have hsub : c - q = (c - p) - t • (x - p) := by dsimp [q]; module
        have hnorm_rhs : ‖c - q‖ ^ 2 = ‖c - p‖ ^ 2 - 2 * t * d + t ^ 2 * ‖x - p‖ ^ 2 := by
          rw [hsub, norm_sub_sq_real (c - p) (t • (x - p)), norm_smul,
            Real.norm_of_nonneg ht0.le, mul_pow, real_inner_smul_right]
          dsimp [d]
          ring
        have htd : t * (‖x - p‖ ^ 2 + 1) ≤ d := (le_div_iff₀ (by positivity)).mp ht_le
        have htd2 : t ^ 2 * ‖x - p‖ ^ 2 < t * d := by
          have : t * ‖x - p‖ ^ 2 < d := by nlinarith
          nlinarith
        linarith [mul_pos ht0 hgt]
      have hrad_p : radius S hS p ≤ radius S hS c := by
        unfold radius
        refine Finset.sup'_le hS _ fun x hx => ?_
        have hdist_px : dist p x ≤ dist c x := by
          rw [dist_eq_norm, dist_eq_norm]
          have hxK : x ∈ K := subset_convexHull ℝ (S : Set Plane) hx
          have hinner : ⟪c - p, x - p⟫_ℝ ≤ 0 := hproj x hxK
          have hsq : ‖p - x‖ ^ 2 ≤ ‖c - x‖ ^ 2 := by
            have hrew : c - x = (c - p) - (x - p) := by abel
            have hnorm_rhs : ‖c - x‖ ^ 2 = ‖c - p‖ ^ 2 - 2 * ⟪c - p, x - p⟫_ℝ + ‖x - p‖ ^ 2 := by
              rw [hrew, norm_sub_sq_real (c - p) (x - p)]
            rw [norm_sub_rev p x]
            nlinarith [sq_nonneg ‖c - p‖]
          nlinarith [norm_nonneg (p - x), norm_nonneg (c - x)]
        exact le_trans hdist_px (Finset.le_sup' (dist c) hx)
      exact le_trans (hb_min hp_fr) hrad_p

end SemidiskSection

/-! ### Section 2: Trigonometric encodings and polynomial error bounds -/

private lemma natDegree_upperPolynomial (k : ℕ) : (upperPolynomial k).natDegree ≤ 4 * k + 1 := by
  unfold upperPolynomial
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)

private lemma numerators_trig (k : ℕ) (t : ℝ) :
    peval t (numerators k).1 = (1 + t ^ 2) ^ k * Real.cos (2 * k * Real.arctan t) ∧
    peval t (numerators k).2 = (1 + t ^ 2) ^ k * Real.sin (2 * k * Real.arctan t) := by
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hcos2 : (1 + t ^ 2) * Real.cos (2 * Real.arctan t) = 1 - t ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt h1t.le]
    field_simp [h1t.ne']
    ring
  have hsin2 : (1 + t ^ 2) * Real.sin (2 * Real.arctan t) = 2 * t := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1t.le
    have hsqrt_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    field_simp [hsqrt_ne]
    rw [hsq]
  induction k with
  | zero =>
    simp [numerators, peval]
  | succ k ih =>
    rcases ih with ⟨ihc, ihs⟩
    have hstep : 2 * ((k + 1 : ℕ) : ℝ) * Real.arctan t =
        2 * (k : ℝ) * Real.arctan t + 2 * Real.arctan t := by
      push_cast; ring
    have hc_def : (numerators (k + 1)).1 =
        (numerators k).1 * (1 - Polynomial.X ^ 2) - (numerators k).2 * (Polynomial.X + Polynomial.X) := rfl
    have hs_def : (numerators (k + 1)).2 =
        (numerators k).2 * (1 - Polynomial.X ^ 2) + (numerators k).1 * (Polynomial.X + Polynomial.X) := rfl
    constructor
    · rw [hc_def, hstep, Real.cos_add]
      unfold peval at ihc ihs ⊢
      simp only [map_sub, map_mul, map_add, map_one, map_pow, Polynomial.aeval_X]
      rw [ihc, ihs]
      calc (1 + t ^ 2) ^ k * Real.cos (2 * ↑k * Real.arctan t) * (1 - t ^ 2) -
            (1 + t ^ 2) ^ k * Real.sin (2 * ↑k * Real.arctan t) * (t + t)
          = (1 + t ^ 2) ^ k * Real.cos (2 * ↑k * Real.arctan t) *
              ((1 + t ^ 2) * Real.cos (2 * Real.arctan t)) -
            (1 + t ^ 2) ^ k * Real.sin (2 * ↑k * Real.arctan t) *
              ((1 + t ^ 2) * Real.sin (2 * Real.arctan t)) := by
              rw [hcos2]; congr 2; linarith
        _ = (1 + t ^ 2) ^ (k + 1) * (Real.cos (2 * ↑k * Real.arctan t) * Real.cos (2 * Real.arctan t) -
              Real.sin (2 * ↑k * Real.arctan t) * Real.sin (2 * Real.arctan t)) := by ring
    · rw [hs_def, hstep, Real.sin_add]
      unfold peval at ihc ihs ⊢
      simp only [map_sub, map_mul, map_add, map_one, map_pow, Polynomial.aeval_X]
      rw [ihc, ihs]
      calc (1 + t ^ 2) ^ k * Real.sin (2 * ↑k * Real.arctan t) * (1 - t ^ 2) +
            (1 + t ^ 2) ^ k * Real.cos (2 * ↑k * Real.arctan t) * (t + t)
          = (1 + t ^ 2) ^ k * Real.sin (2 * ↑k * Real.arctan t) *
              ((1 + t ^ 2) * Real.cos (2 * Real.arctan t)) +
            (1 + t ^ 2) ^ k * Real.cos (2 * ↑k * Real.arctan t) *
              ((1 + t ^ 2) * Real.sin (2 * Real.arctan t)) := by
              rw [hcos2]; congr 2; linarith
        _ = (1 + t ^ 2) ^ (k + 1) * (Real.sin (2 * ↑k * Real.arctan t) * Real.cos (2 * Real.arctan t) +
              Real.cos (2 * ↑k * Real.arctan t) * Real.sin (2 * Real.arctan t)) := by ring

private lemma peval_num4_cos (t : ℝ) :
    peval t (numerators 4).1 = (1 + t ^ 2) ^ 4 * Real.cos (angle t / 2) := by
  rw [(numerators_trig 4 t).1]
  congr 2
  unfold angle
  push_cast
  ring

private lemma peval_num4_sin (t : ℝ) :
    peval t (numerators 4).2 / (1 + t ^ 2) ^ 4 = Real.sin (angle t / 2) := by
  have h := (numerators_trig 4 t).2
  have hEq : 2 * ((4 : ℕ) : ℝ) * Real.arctan t = angle t / 2 := by
    unfold angle; push_cast; ring
  rw [h, hEq]
  have hpos : (1 + t ^ 2) ^ 4 ≠ 0 := by positivity
  field_simp [hpos]

private lemma peval_num8_sin (t : ℝ) :
    peval t (numerators 8).2 / (1 + t ^ 2) ^ 8 = Real.sin (angle t) := by
  have h := (numerators_trig 8 t).2
  have hEq : 2 * ((8 : ℕ) : ℝ) * Real.arctan t = angle t := by
    unfold angle; push_cast; ring
  rw [h, hEq]
  have hpos : (1 + t ^ 2) ^ 8 ≠ 0 := by positivity
  field_simp [hpos]

private lemma sectorTest_iff {z q D : ℝ} (hD : 0 ≤ D) :
    sectorTest z q D ↔ Real.sqrt D * q ≤ z := by
  unfold sectorTest
  have hsqrt : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  constructor
  · rintro (⟨hq, hz, hle⟩ | ⟨hq, hz | hle⟩)
    · have h1 : (Real.sqrt D * q) ^ 2 ≤ z ^ 2 := by
        calc (Real.sqrt D * q) ^ 2 = q ^ 2 * Real.sqrt D ^ 2 := by ring
          _ = q ^ 2 * D := by rw [hsq]
          _ ≤ z ^ 2 := hle
      nlinarith [mul_nonneg hsqrt hq]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hsqrt hq]
    · by_cases hz0 : 0 ≤ z
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hsqrt hq]
      · have h1 : (-z) ^ 2 ≤ (Real.sqrt D * (-q)) ^ 2 := by
          calc (-z) ^ 2 = z ^ 2 := by ring
            _ ≤ q ^ 2 * D := hle
            _ = q ^ 2 * Real.sqrt D ^ 2 := by rw [hsq]
            _ = (Real.sqrt D * (-q)) ^ 2 := by ring
        have h2 : 0 ≤ Real.sqrt D * (-q) := mul_nonneg hsqrt (by linarith)
        nlinarith
  · intro hle
    by_cases hq : 0 ≤ q
    · left
      have hz : 0 ≤ z := le_trans (mul_nonneg hsqrt hq) hle
      refine ⟨hq, hz, ?_⟩
      have h1 : (Real.sqrt D * q) ^ 2 ≤ z ^ 2 := by nlinarith [mul_nonneg hsqrt hq]
      calc q ^ 2 * D = q ^ 2 * Real.sqrt D ^ 2 := by rw [hsq]
        _ = (Real.sqrt D * q) ^ 2 := by ring
        _ ≤ z ^ 2 := h1
    · right
      refine ⟨le_of_not_ge hq, ?_⟩
      by_cases hz : 0 ≤ z
      · exact Or.inl hz
      · right
        have h1 : -z ≤ Real.sqrt D * (-q) := by linarith
        have h2 : (-z) ^ 2 ≤ (Real.sqrt D * (-q)) ^ 2 := by nlinarith
        calc z ^ 2 = (-z) ^ 2 := by ring
          _ ≤ (Real.sqrt D * (-q)) ^ 2 := h2
          _ = q ^ 2 * Real.sqrt D ^ 2 := by ring
          _ = q ^ 2 * D := by rw [hsq]

private lemma polyContains_iff_contains (s : ShapeCost) (p : Pose) (x : Point) :
    polyContains s p x ↔ contains s p x := by
  unfold polyContains contains
  have hpos : 0 < (1 + p.t ^ 2) ^ 4 := by positivity
  have hD : 0 ≤ normSq p x := by unfold normSq; positivity
  rw [peval_num4_cos]
  cases hseg : isSegment s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine and_congr_right fun _ => ?_
    rw [sectorTest_iff hD]
    have hrew : Real.sqrt (normSq p x) * ((1 + p.t ^ 2) ^ 4 * Real.cos (angle p.t / 2)) =
        (Real.sqrt (normSq p x) * Real.cos (angle p.t / 2)) * (1 + p.t ^ 2) ^ 4 := by ring
    rw [hrew]
    exact mul_le_mul_iff_left₀ hpos
  · simp only [↓reduceIte]
    refine and_congr_right fun _ => ?_
    have hrew : p.radius * ((1 + p.t ^ 2) ^ 4 * Real.cos (angle p.t / 2)) =
        (p.radius * Real.cos (angle p.t / 2)) * (1 + p.t ^ 2) ^ 4 := by ring
    rw [hrew]
    exact mul_le_mul_iff_left₀ hpos

private lemma polyFeasible_iff (s a : ShapeCost) (S : Finset Point) (p : Pose) :
    polyFeasible s a S p ↔ allowed s a p ∧ feasible a S p := by
  unfold polyFeasible feasible
  simp only [polyContains_iff_contains]

private lemma arctan_sqrt_two_sub_one : Real.arctan (Real.sqrt 2 - 1) = Real.pi / 8 := by
  have h1 : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
    have hpos : 0 < Real.tan (Real.pi / 8) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
    have hlt1 : Real.tan (Real.pi / 8) < 1 := by
      have hmono : Real.tan (Real.pi / 8) < Real.tan (Real.pi / 4) :=
        Real.strictMonoOn_tan
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (by linarith [Real.pi_pos])
      simpa [Real.tan_pi_div_four] using hmono
    have hcos_ne : Real.cos (Real.pi / 8) ≠ 0 := by
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have h2 : Real.tan (2 * (Real.pi / 8)) = 1 := by
      have : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
      rw [this, Real.tan_pi_div_four]
    have htan2 : Real.tan (2 * (Real.pi / 8)) =
        2 * Real.tan (Real.pi / 8) / (1 - Real.tan (Real.pi / 8) ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul', Real.tan_eq_sin_div_cos]
      have hdenom : 1 - (Real.sin (Real.pi / 8) / Real.cos (Real.pi / 8)) ^ 2 ≠ 0 := by
        rw [← Real.tan_eq_sin_div_cos]
        nlinarith
      field_simp [hcos_ne, hdenom]
    rw [htan2] at h2
    have hne : 1 - Real.tan (Real.pi / 8) ^ 2 ≠ 0 := by nlinarith
    have hquad : (Real.tan (Real.pi / 8) + 1) ^ 2 = 2 := by
      have h3 := (div_eq_iff hne).mp h2
      nlinarith
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  rw [← h1, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma t_le_sqrt_two_sub_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ^ 2 + 2 * t ≤ 1) :
    t ≤ Real.sqrt 2 - 1 := by
  have hsq : (t + 1) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith
  nlinarith [Real.sqrt_nonneg 2]

private lemma t_le_half {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ^ 2 + 2 * t ≤ 1) : t ≤ 1 / 2 := by
  nlinarith

private lemma angle_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ^ 2 + 2 * t ≤ 1) :
    0 ≤ angle t ∧ angle t ≤ 2 * Real.pi := by
  unfold angle
  constructor
  · have : 0 ≤ Real.arctan t := by
      simpa [Real.arctan_zero] using Real.arctan_mono ht0
    linarith
  · have hle : Real.arctan t ≤ Real.arctan (Real.sqrt 2 - 1) :=
      Real.arctan_mono (t_le_sqrt_two_sub_one ht0 ht1)
    rw [arctan_sqrt_two_sub_one] at hle
    linarith

private noncomputable def upperEval (k : ℕ) (t : ℝ) : ℝ :=
  (upperPolynomial k).eval₂ (algebraMap ℚ ℝ) t

private lemma upperEval_eq_sum (k : ℕ) (t : ℝ) :
    upperEval k t = ∑ i ∈ Finset.range (2 * k + 1),
      16 * (-1 : ℝ) ^ i / ((2 * i + 1 : ℕ) : ℝ) * t ^ (2 * i + 1) := by
  unfold upperEval upperPolynomial
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_monomial]
  simp [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

private lemma hasDerivAt_upperEval (k : ℕ) (t : ℝ) :
    HasDerivAt (upperEval k) (16 * (1 + t ^ (4 * k + 2)) / (1 + t ^ 2)) t := by
  have hfun : upperEval k = fun x => ∑ i ∈ Finset.range (2 * k + 1),
      16 * (-1 : ℝ) ^ i / ((2 * i + 1 : ℕ) : ℝ) * x ^ (2 * i + 1) := by
    ext x; exact upperEval_eq_sum k x
  rw [hfun]
  have hsum : HasDerivAt (fun x : ℝ => ∑ i ∈ Finset.range (2 * k + 1),
      16 * (-1 : ℝ) ^ i / ((2 * i + 1 : ℕ) : ℝ) * x ^ (2 * i + 1))
      (∑ i ∈ Finset.range (2 * k + 1), 16 * (-1 : ℝ) ^ i * t ^ (2 * i)) t := by
    have h0 := HasDerivAt.fun_sum (u := Finset.range (2 * k + 1))
      (A := fun i (x : ℝ) => 16 * (-1 : ℝ) ^ i / ((2 * i + 1 : ℕ) : ℝ) * x ^ (2 * i + 1))
      (A' := fun i => 16 * (-1 : ℝ) ^ i * t ^ (2 * i)) fun i _ => by
        have hp := (hasDerivAt_pow (2 * i + 1) t).const_mul
          (16 * (-1 : ℝ) ^ i / ((2 * i + 1 : ℕ) : ℝ))
        have hEq : 16 * (-1 : ℝ) ^ i / ((2 * i + 1 : ℕ) : ℝ) *
            (((2 * i + 1 : ℕ) : ℝ) * t ^ (2 * i + 1 - 1)) =
            16 * (-1 : ℝ) ^ i * t ^ (2 * i) := by
          have hne : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsub : 2 * i + 1 - 1 = 2 * i := by omega
          rw [hsub]
          field_simp [hne]
        rwa [hEq] at hp
    exact h0
  have hval : (∑ i ∈ Finset.range (2 * k + 1), 16 * (-1 : ℝ) ^ i * t ^ (2 * i)) =
      16 * (1 + t ^ (4 * k + 2)) / (1 + t ^ 2) := by
    have hne : 1 + t ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hne]
    have hgeom : (∑ i ∈ Finset.range (2 * k + 1), (-t ^ 2) ^ i) * (1 + t ^ 2) =
        1 + t ^ (4 * k + 2) := by
      have hg := geom_sum_mul (-t ^ 2) (2 * k + 1)
      have hpow : (-t ^ 2) ^ (2 * k + 1) = -(t ^ (4 * k + 2)) := by
        rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, ← pow_mul]
        ring
      have hmul : (∑ i ∈ Finset.range (2 * k + 1), (-t ^ 2) ^ i) * (-t ^ 2 - 1) =
          -(t ^ (4 * k + 2)) - 1 := by
        simpa [hpow] using hg
      linarith
    have hterm : ∀ i, 16 * (-1 : ℝ) ^ i * t ^ (2 * i) = 16 * (-t ^ 2) ^ i := fun i => by
      calc 16 * (-1 : ℝ) ^ i * t ^ (2 * i)
          = 16 * ((-1 : ℝ) ^ i * (t ^ 2) ^ i) := by rw [← pow_mul]; ring
        _ = 16 * ((-1 : ℝ) * t ^ 2) ^ i := by rw [mul_pow]
        _ = 16 * (-t ^ 2) ^ i := by ring_nf
    simp_rw [hterm, ← Finset.mul_sum]
    linarith
  rwa [hval] at hsum

private lemma upperEval_bounds (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ upperEval k t - angle t ∧
    upperEval k t - angle t ≤ 16 * t ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ) := by
  have hd_diff : ∀ x : ℝ, HasDerivAt (fun y => upperEval k y - angle y)
      (16 * x ^ (4 * k + 2) / (1 + x ^ 2)) x := fun x => by
    have h1 := hasDerivAt_upperEval k x
    have h2 : HasDerivAt angle (16 * (1 / (1 + x ^ 2))) x := by
      unfold angle
      exact (Real.hasDerivAt_arctan x).const_mul 16
    have hsub := h1.fun_sub h2
    have hEq : 16 * (1 + x ^ (4 * k + 2)) / (1 + x ^ 2) - 16 * (1 / (1 + x ^ 2)) =
        16 * x ^ (4 * k + 2) / (1 + x ^ 2) := by
      have hne : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rwa [hEq] at hsub
  have h0 : upperEval k 0 - angle 0 = 0 := by
    rw [upperEval_eq_sum]
    simp [angle]
  constructor
  · have hmono : MonotoneOn (fun y => upperEval k y - angle y) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd_diff x).continuousAt.continuousWithinAt)
        (fun x _ => (hd_diff x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hd_diff x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          positivity)
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    linarith
  · set g : ℝ → ℝ := fun y =>
      16 * y ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ) - (upperEval k y - angle y)
    have hdg : ∀ x : ℝ, HasDerivAt g
        (16 * x ^ (4 * k + 2) - 16 * x ^ (4 * k + 2) / (1 + x ^ 2)) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => 16 * y ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ))
          (16 * x ^ (4 * k + 2)) x := by
        have hp := ((hasDerivAt_pow (4 * k + 3) x).const_mul 16).div_const ((4 * k + 3 : ℕ) : ℝ)
        have hEq : 16 * (((4 * k + 3 : ℕ) : ℝ) * x ^ (4 * k + 3 - 1)) / ((4 * k + 3 : ℕ) : ℝ) =
            16 * x ^ (4 * k + 2) := by
          have hne : ((4 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsub : 4 * k + 3 - 1 = 4 * k + 2 := by omega
          rw [hsub]
          field_simp [hne]
        rwa [hEq] at hp
      exact h1.fun_sub (hd_diff x)
    have hg0 : g 0 = 0 := by
      dsimp [g]; rw [h0]; simp
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hdg x).continuousAt.continuousWithinAt)
        (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hdg x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          have h1 : 1 ≤ 1 + x ^ 2 := by nlinarith
          have h2 : 16 * x ^ (4 * k + 2) / (1 + x ^ 2) ≤ 16 * x ^ (4 * k + 2) :=
            div_le_self (by positivity) h1
          linarith)
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at this
    linarith

private lemma arctan_ge_four_fifths {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (4 / 5 : ℝ) * t ≤ Real.arctan t := by
  set f : ℝ → ℝ := fun y => Real.arctan y - (4 / 5 : ℝ) * y
  have hdf : ∀ x : ℝ, HasDerivAt f (1 / (1 + x ^ 2) - 4 / 5) x := fun x => by
    have h := (Real.hasDerivAt_arctan x).fun_sub ((hasDerivAt_id x).const_mul (4 / 5 : ℝ))
    simpa [f] using h
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun x _ => (hdf x).continuousAt.continuousWithinAt)
      (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hdf x).deriv]
        have hx' : 0 < x ∧ x < 1 / 2 := by simpa [interior_Icc] using hx
        have h1 : 1 + x ^ 2 ≤ 5 / 4 := by nlinarith
        have h2 : (4 / 5 : ℝ) ≤ 1 / (1 + x ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith)
  have := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  dsimp [f] at this
  simp only [Real.arctan_zero, mul_zero, sub_zero] at this
  linarith

private lemma sub_sin_ge_cube_div_12 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a ^ 3 / 12 ≤ a - Real.sin a := by
  have hcos_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ Real.cos x := by
    intro x hx
    have hle : x ≤ Real.pi / 3 := by linarith [hx.2, Real.pi_gt_three]
    have h1 : Real.cos (Real.pi / 3) ≤ Real.cos x :=
      Real.antitoneOn_cos ⟨hx.1, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    simpa [Real.cos_pi_div_three] using h1
  have hsin_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, x / 2 ≤ Real.sin x := by
    intro x hx
    set g1 : ℝ → ℝ := fun y => Real.sin y - y / 2
    have hdg1 : ∀ y : ℝ, HasDerivAt g1 (Real.cos y - 1 / 2) y := fun y => by
      have h := (Real.hasDerivAt_sin y).fun_sub ((hasDerivAt_id y).div_const 2)
      simpa [g1] using h
    have hm1 : MonotoneOn g1 (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun y _ => (hdg1 y).continuousAt.continuousWithinAt)
        (fun y _ => (hdg1 y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hdg1 y).deriv]
          have hy' : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
          linarith [hcos_ge y hy'])
    have := hm1 ⟨le_rfl, by norm_num⟩ hx hx.1
    dsimp [g1] at this
    simp at this
    linarith
  have hcos_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 / 4 ≤ 1 - Real.cos x := by
    intro x hx
    set g2 : ℝ → ℝ := fun y => 1 - Real.cos y - y ^ 2 / 4
    have hdg2 : ∀ y : ℝ, HasDerivAt g2 (Real.sin y - y / 2) y := fun y => by
      have h1 := ((Real.hasDerivAt_cos y).const_sub 1).fun_sub ((hasDerivAt_pow 2 y).div_const 4)
      have hEq : -(-Real.sin y) - (2 : ℕ) * y ^ (2 - 1) / 4 = Real.sin y - y / 2 := by
        push_cast; ring
      rwa [hEq] at h1
    have hm2 : MonotoneOn g2 (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun y _ => (hdg2 y).continuousAt.continuousWithinAt)
        (fun y _ => (hdg2 y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hdg2 y).deriv]
          have hy' : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
          linarith [hsin_ge y hy'])
    have := hm2 ⟨le_rfl, by norm_num⟩ hx hx.1
    dsimp [g2] at this
    simp at this
    linarith
  set g3 : ℝ → ℝ := fun y => y - Real.sin y - y ^ 3 / 12
  have hdg3 : ∀ y : ℝ, HasDerivAt g3 (1 - Real.cos y - y ^ 2 / 4) y := fun y => by
    have h1 := ((hasDerivAt_id y).fun_sub (Real.hasDerivAt_sin y)).fun_sub
      ((hasDerivAt_pow 3 y).div_const 12)
    have hEq : 1 - Real.cos y - (3 : ℕ) * y ^ (3 - 1) / 12 = 1 - Real.cos y - y ^ 2 / 4 := by
      push_cast; ring
    rwa [hEq] at h1
  have hm3 : MonotoneOn g3 (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun y _ => (hdg3 y).continuousAt.continuousWithinAt)
      (fun y _ => (hdg3 y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hdg3 y).deriv]
        have hy' : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
        linarith [hcos_le y hy'])
  have := hm3 ⟨le_rfl, by norm_num⟩ ⟨ha0, ha1⟩ ha0
  dsimp [g3] at this
  simp at this
  linarith

private lemma monotone_sub_sin : Monotone (fun a : ℝ => a - Real.sin a) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun a : ℝ => a - Real.sin a) (1 - Real.cos y) y := fun y =>
    (hasDerivAt_id y).fun_sub (Real.hasDerivAt_sin y)
  exact monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
    rw [(hd y).deriv]
    linarith [Real.cos_le_one y]

private lemma shapeFactor_nonneg (s : ShapeCost) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ^ 2 + 2 * t ≤ 1) :
    0 ≤ shapeFactor s t (angle t) := by
  obtain ⟨ha0, ha2pi⟩ := angle_bounds ht0 ht1
  cases s with
  | sectorArea => exact ha0
  | sectorPerimeter => dsimp [shapeFactor]; linarith
  | segmentArea =>
    dsimp [shapeFactor]
    have := monotone_sub_sin ha0
    simp at this
    linarith
  | segmentPerimeter =>
    dsimp [shapeFactor]
    have hsin : 0 ≤ Real.sin (angle t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith

private lemma polyValue_eq_add_diff (k : ℕ) (s : ShapeCost) (p : Pose) :
    polyValue k s p = cost s p + scale s p * (upperEval k p.t - angle p.t) := by
  unfold polyValue cost shapeFactor upperEval
  cases s with
  | sectorArea => dsimp only; ring
  | sectorPerimeter => dsimp only; ring
  | segmentArea =>
    dsimp only
    rw [peval_num8_sin]
    ring
  | segmentPerimeter =>
    dsimp only
    rw [peval_num4_sin]
    ring

private lemma cost_nonneg (s : ShapeCost) {p : Pose} (hp : regularPose p) : 0 ≤ cost s p := by
  unfold cost scale
  have hsc : 0 ≤ (if isArea s then p.radius ^ 2 / 2 else p.radius) := by
    cases isArea s <;> simp <;> nlinarith [hp.1]
  exact mul_nonneg hsc (shapeFactor_nonneg s hp.2.2.1 hp.2.2.2)

private lemma cost_le_polyValue_le (k : ℕ) (s : ShapeCost) {p : Pose} (hp : regularPose p) :
    cost s p ≤ polyValue k s p ∧ polyValue k s p ≤ (1 + error k) * cost s p := by
  have ht0 : 0 ≤ p.t := hp.2.2.1
  have ht1 : p.t ^ 2 + 2 * p.t ≤ 1 := hp.2.2.2
  have hthalf : p.t ≤ 1 / 2 := t_le_half ht0 ht1
  have hsc : 0 ≤ scale s p := by
    unfold scale
    cases isArea s <;> simp <;> nlinarith [hp.1]
  obtain ⟨hdiff_nn, hdiff_le⟩ := upperEval_bounds k ht0
  rw [polyValue_eq_add_diff]
  constructor
  · linarith [mul_nonneg hsc hdiff_nn]
  · suffices hsf : upperEval k p.t - angle p.t ≤ error k * shapeFactor s p.t (angle p.t) by
      have hmul := mul_le_mul_of_nonneg_left hsf hsc
      unfold cost
      linarith
    have ht4 : p.t ^ 4 ≤ 1 / 16 := by
      have h1 : p.t ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have hpow : p.t ^ (4 * k + 3) ≤ p.t ^ 3 * (1 / 16 : ℝ) ^ k := by
      rw [pow_add, pow_mul, mul_comm (p.t ^ 3)]
      have h1 : (p.t ^ 4) ^ k ≤ (1 / 16 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) ht4 k
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have herr_step : upperEval k p.t - angle p.t ≤ error k * (p.t ^ 3 / 3) := by
      have h3 : (3 : ℝ) ≤ ((4 * k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 4 * k + 3)
      have hdiv : 16 * p.t ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ) ≤
          16 * (p.t ^ 3 * (1 / 16 : ℝ) ^ k) / 3 := by
        calc 16 * p.t ^ (4 * k + 3) / ((4 * k + 3 : ℕ) : ℝ)
            ≤ 16 * (p.t ^ 3 * (1 / 16 : ℝ) ^ k) / ((4 * k + 3 : ℕ) : ℝ) := by gcongr
          _ ≤ 16 * (p.t ^ 3 * (1 / 16 : ℝ) ^ k) / 3 := by
              exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h3
      unfold error
      linarith
    suffices hcube : p.t ^ 3 / 3 ≤ shapeFactor s p.t (angle p.t) by
      have herr_nn : 0 ≤ error k := by unfold error; positivity
      exact le_trans herr_step (mul_le_mul_of_nonneg_left hcube herr_nn)
    have ha_ge : 12 * p.t ≤ angle p.t := by
      unfold angle
      have := arctan_ge_four_fifths ht0 hthalf
      linarith
    obtain ⟨ha0, ha2pi⟩ := angle_bounds ht0 ht1
    cases s with
    | sectorArea =>
      dsimp [shapeFactor]
      have : p.t ^ 3 ≤ p.t := by nlinarith [sq_nonneg p.t]
      nlinarith
    | sectorPerimeter =>
      dsimp [shapeFactor]
      have : p.t ^ 3 ≤ p.t := by nlinarith [sq_nonneg p.t]
      nlinarith
    | segmentPerimeter =>
      dsimp [shapeFactor]
      have hsin : 0 ≤ Real.sin (angle p.t / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have : p.t ^ 3 ≤ p.t := by nlinarith [sq_nonneg p.t]
      nlinarith
    | segmentArea =>
      dsimp [shapeFactor]
      by_cases ha1 : angle p.t ≤ 1
      · have h1 := sub_sin_ge_cube_div_12 ha0 ha1
        have h2 : (12 * p.t) ^ 3 ≤ angle p.t ^ 3 :=
          pow_le_pow_left₀ (by positivity) ha_ge 3
        nlinarith [pow_nonneg ht0 3]
      · push Not at ha1
        have h1 : 1 - Real.sin 1 ≤ angle p.t - Real.sin (angle p.t) :=
          monotone_sub_sin ha1.le
        have h2 : (1 : ℝ) / 12 ≤ 1 - Real.sin 1 := by
          simpa using sub_sin_ge_cube_div_12 (by norm_num) le_rfl
        have h3 : p.t ^ 3 / 3 ≤ 1 / 24 := by
          have : p.t ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 hthalf 3
          linarith
        linarith

/-! ### Section 3: Compactness, coercivity, and existence of optimal poses -/

private lemma normSq_eq_dist_sq {p : Pose} (hax : p.axis.1 ^ 2 + p.axis.2 ^ 2 = 1) (x : Point) :
    normSq p x = (x.1 - p.center.1) ^ 2 + (x.2 - p.center.2) ^ 2 := by
  unfold normSq axial transverse
  have h1 : (p.axis.1 * (x.1 - p.center.1) + p.axis.2 * (x.2 - p.center.2)) ^ 2 +
      (-p.axis.2 * (x.1 - p.center.1) + p.axis.1 * (x.2 - p.center.2)) ^ 2 =
      (p.axis.1 ^ 2 + p.axis.2 ^ 2) * ((x.1 - p.center.1) ^ 2 + (x.2 - p.center.2) ^ 2) := by ring
  rw [h1, hax, one_mul]

private lemma detAt_eq_axial_transverse {p : Pose} (hax : p.axis.1 ^ 2 + p.axis.2 ^ 2 = 1)
    (a b c : Point) :
    detAt a b c =
      (axial p b - axial p a) * (transverse p c - transverse p a) -
      (transverse p b - transverse p a) * (axial p c - axial p a) := by
  unfold detAt axial transverse
  have h1 :
      (p.axis.1 * (b.1 - p.center.1) + p.axis.2 * (b.2 - p.center.2) -
        (p.axis.1 * (a.1 - p.center.1) + p.axis.2 * (a.2 - p.center.2))) *
      (-p.axis.2 * (c.1 - p.center.1) + p.axis.1 * (c.2 - p.center.2) -
        (-p.axis.2 * (a.1 - p.center.1) + p.axis.1 * (a.2 - p.center.2))) -
      (-p.axis.2 * (b.1 - p.center.1) + p.axis.1 * (b.2 - p.center.2) -
        (-p.axis.2 * (a.1 - p.center.1) + p.axis.1 * (a.2 - p.center.2))) *
      (p.axis.1 * (c.1 - p.center.1) + p.axis.2 * (c.2 - p.center.2) -
        (p.axis.1 * (a.1 - p.center.1) + p.axis.2 * (a.2 - p.center.2))) =
      (p.axis.1 ^ 2 + p.axis.2 ^ 2) *
        ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
  rw [h1, hax, one_mul]

private lemma axial_transverse_diff_sq {p : Pose} (hax : p.axis.1 ^ 2 + p.axis.2 ^ 2 = 1)
    (a b : Point) :
    (axial p b - axial p a) ^ 2 + (transverse p b - transverse p a) ^ 2 =
      (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
  unfold axial transverse
  have h1 :
      (p.axis.1 * (b.1 - p.center.1) + p.axis.2 * (b.2 - p.center.2) -
        (p.axis.1 * (a.1 - p.center.1) + p.axis.2 * (a.2 - p.center.2))) ^ 2 +
      (-p.axis.2 * (b.1 - p.center.1) + p.axis.1 * (b.2 - p.center.2) -
        (-p.axis.2 * (a.1 - p.center.1) + p.axis.1 * (a.2 - p.center.2))) ^ 2 =
      (p.axis.1 ^ 2 + p.axis.2 ^ 2) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by ring
  rw [h1, hax, one_mul]

private lemma one_sub_cos_le_sq_div_two (α : ℝ) : 1 - Real.cos α ≤ α ^ 2 / 2 := by
  have h1 : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have := Real.cos_two_mul' (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
  have h2 : |Real.sin (α / 2)| ≤ |α / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (α / 2) ^ 2 ≤ (α / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (α / 2)), ← sq_abs (α / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

private lemma exists_full_disk_pose (S : Finset Point) :
    ∃ p : Pose, p.t ^ 2 + 2 * p.t = 1 ∧ ∀ a : ShapeCost, feasible a S p := by
  set R : ℝ := (∑ x ∈ S, (|x.1| + |x.2|)) + 1
  have hR : 0 ≤ R := by
    have hsum : 0 ≤ ∑ x ∈ S, (|x.1| + |x.2|) :=
      Finset.sum_nonneg fun x _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  set t₀ : ℝ := Real.sqrt 2 - 1
  have ht₀_nn : 0 ≤ t₀ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have ht₀_eq : t₀ ^ 2 + 2 * t₀ = 1 := by
    dsimp [t₀]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine ⟨⟨(0, 0), (1, 0), R, t₀⟩, ht₀_eq, ?_⟩
  intro a
  refine ⟨⟨hR, by norm_num, ht₀_nn, ht₀_eq.le⟩, fun x hx => ?_⟩
  have hleR : |x.1| + |x.2| ≤ R := by
    have h1 : |x.1| + |x.2| ≤ ∑ y ∈ S, (|y.1| + |y.2|) :=
      Finset.single_le_sum (f := fun y : Point => |y.1| + |y.2|)
        (fun y _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hx
    linarith
  have hns : normSq ⟨(0, 0), (1, 0), R, t₀⟩ x = x.1 ^ 2 + x.2 ^ 2 := by
    simp [normSq, axial, transverse]
  have hax : axial ⟨(0, 0), (1, 0), R, t₀⟩ x = x.1 := by
    simp [axial]
  have hns_le : normSq ⟨(0, 0), (1, 0), R, t₀⟩ x ≤ R ^ 2 := by
    rw [hns]
    have h1 : x.1 ^ 2 + x.2 ^ 2 ≤ (|x.1| + |x.2|) ^ 2 := by
      nlinarith [sq_abs x.1, sq_abs x.2, abs_nonneg x.1, abs_nonneg x.2]
    nlinarith [add_nonneg (abs_nonneg x.1) (abs_nonneg x.2)]
  have hcos : Real.cos (angle t₀ / 2) = -1 := by
    have : angle t₀ / 2 = Real.pi := by
      unfold angle; dsimp [t₀]; rw [arctan_sqrt_two_sub_one]; ring
    rw [this, Real.cos_pi]
  refine ⟨hns_le, ?_⟩
  rw [hcos, hax]
  cases isSegment a <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_neg_one]
  · have h1 : |x.1| ≤ Real.sqrt (normSq ⟨(0, 0), (1, 0), R, t₀⟩ x) := by
      rw [hns, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.2])
    linarith [neg_abs_le x.1]
  · linarith [neg_abs_le x.1, abs_nonneg x.2]

private lemma radius_bound_of_cost_le (a : ShapeCost) (S : Finset Point) (hnc : noncollinear S)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ Rmax : ℝ, 0 ≤ Rmax ∧ ∀ p : Pose, feasible a S p → cost a p ≤ M → p.radius ≤ Rmax := by
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hdet⟩ := hnc
  set Δ : ℝ := |detAt x₁ x₂ x₃|
  have hΔ : 0 < Δ := abs_pos.mpr hdet
  set Dmax : ℝ := max (Real.sqrt ((x₂.1 - x₁.1) ^ 2 + (x₂.2 - x₁.2) ^ 2))
    (Real.sqrt ((x₃.1 - x₁.1) ^ 2 + (x₃.2 - x₁.2) ^ 2)) + 1
  have hDmax_pos : 0 < Dmax := by
    have : 0 ≤ max (Real.sqrt ((x₂.1 - x₁.1) ^ 2 + (x₂.2 - x₁.2) ^ 2))
        (Real.sqrt ((x₃.1 - x₁.1) ^ 2 + (x₃.2 - x₁.2) ^ 2)) :=
      le_max_of_le_left (Real.sqrt_nonneg _)
    linarith
  have hdiff_le : ∀ p : Pose, p.axis.1 ^ 2 + p.axis.2 ^ 2 = 1 →
      |axial p x₂ - axial p x₁| ≤ Dmax ∧ |axial p x₃ - axial p x₁| ≤ Dmax ∧
      |transverse p x₂ - transverse p x₁| ≤ Dmax ∧ |transverse p x₃ - transverse p x₁| ≤ Dmax := by
    intro p hax
    have h12 := axial_transverse_diff_sq hax x₁ x₂
    have h13 := axial_transverse_diff_sq hax x₁ x₃
    have hax2 : |axial p x₂ - axial p x₁| ≤ Real.sqrt ((x₂.1 - x₁.1) ^ 2 + (x₂.2 - x₁.2) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (transverse p x₂ - transverse p x₁)])
    have hax3 : |axial p x₃ - axial p x₁| ≤ Real.sqrt ((x₃.1 - x₁.1) ^ 2 + (x₃.2 - x₁.2) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (transverse p x₃ - transverse p x₁)])
    have htr2 : |transverse p x₂ - transverse p x₁| ≤ Real.sqrt ((x₂.1 - x₁.1) ^ 2 + (x₂.2 - x₁.2) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (axial p x₂ - axial p x₁)])
    have htr3 : |transverse p x₃ - transverse p x₁| ≤ Real.sqrt ((x₃.1 - x₁.1) ^ 2 + (x₃.2 - x₁.2) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (axial p x₃ - axial p x₁)])
    have hD2 : Real.sqrt ((x₂.1 - x₁.1) ^ 2 + (x₂.2 - x₁.2) ^ 2) ≤ Dmax := by
      dsimp [Dmax]
      linarith [le_max_left (Real.sqrt ((x₂.1 - x₁.1) ^ 2 + (x₂.2 - x₁.2) ^ 2))
        (Real.sqrt ((x₃.1 - x₁.1) ^ 2 + (x₃.2 - x₁.2) ^ 2))]
    have hD3 : Real.sqrt ((x₃.1 - x₁.1) ^ 2 + (x₃.2 - x₁.2) ^ 2) ≤ Dmax := by
      dsimp [Dmax]
      linarith [le_max_right (Real.sqrt ((x₂.1 - x₁.1) ^ 2 + (x₂.2 - x₁.2) ^ 2))
        (Real.sqrt ((x₃.1 - x₁.1) ^ 2 + (x₃.2 - x₁.2) ^ 2))]
    exact ⟨le_trans hax2 hD2, le_trans hax3 hD3, le_trans htr2 hD2, le_trans htr3 hD3⟩
  cases a with
  | sectorPerimeter =>
    refine ⟨M / 2, by positivity, fun p hfeas hcost => ?_⟩
    obtain ⟨hreg, _⟩ := hfeas
    obtain ⟨ha0, _⟩ := angle_bounds hreg.2.2.1 hreg.2.2.2
    unfold cost scale shapeFactor isArea at hcost
    simp only [Bool.false_eq_true, ↓reduceIte] at hcost
    nlinarith [hreg.1]
  | segmentPerimeter =>
    refine ⟨max (M / Real.pi) (M ^ 3 / (4 * Δ)), le_max_of_le_left (by positivity),
      fun p hfeas hcost => ?_⟩
    obtain ⟨hreg, hcont⟩ := hfeas
    set R := p.radius with hRdef
    set α := angle p.t / 2 with hαdef
    have hR0 : 0 ≤ R := hreg.1
    obtain ⟨h2a0, h2a2pi⟩ := angle_bounds hreg.2.2.1 hreg.2.2.2
    have hα0 : 0 ≤ α := by rw [hαdef]; linarith
    have hαpi : α ≤ Real.pi := by rw [hαdef]; linarith
    have h2a_eq : angle p.t = 2 * α := by rw [hαdef]; ring
    have hcost_ge : 2 * R * α ≤ M := by
      unfold cost scale shapeFactor isArea at hcost
      simp only [Bool.false_eq_true, ↓reduceIte] at hcost
      have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi
      rw [h2a_eq, ← hRdef] at hcost
      have hdiv : 2 * α / 2 = α := by ring
      rw [hdiv] at hcost
      nlinarith
    by_cases hαhalf : Real.pi / 2 < α
    · refine le_trans ?_ (le_max_left _ _)
      have : R * Real.pi ≤ M := by nlinarith
      exact (le_div_iff₀ Real.pi_pos).mpr this
    · push Not at hαhalf
      refine le_trans ?_ (le_max_right _ _)
      have hcos_nn : 0 ≤ Real.cos α :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hαhalf⟩
      have hbox : ∀ x ∈ S, R * Real.cos α ≤ axial p x ∧ axial p x ≤ R ∧
          |transverse p x| ≤ R * α := by
        intro x hx
        obtain ⟨hns, hax_ge⟩ := hcont x hx
        simp only [isSegment, ↓reduceIte] at hax_ge
        rw [← hRdef, ← hαdef] at hax_ge
        rw [← hRdef] at hns
        have hax_le : axial p x ≤ R := by
          unfold normSq at hns
          nlinarith [sq_nonneg (transverse p x)]
        have hax_nn : 0 ≤ axial p x := le_trans (mul_nonneg hR0 hcos_nn) hax_ge
        have htr_sq : transverse p x ^ 2 ≤ (R * α) ^ 2 := by
          unfold normSq at hns
          have h1 : (R * Real.cos α) ^ 2 ≤ axial p x ^ 2 := by
            nlinarith [mul_nonneg hR0 hcos_nn]
          have hsc : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq α]
          have h2 : transverse p x ^ 2 ≤ R ^ 2 * Real.sin α ^ 2 := by
            calc transverse p x ^ 2 ≤ R ^ 2 - axial p x ^ 2 := by linarith
              _ ≤ R ^ 2 - (R * Real.cos α) ^ 2 := by linarith
              _ = R ^ 2 * (1 - Real.cos α ^ 2) := by ring
              _ = R ^ 2 * Real.sin α ^ 2 := by rw [hsc]
          have h3 : Real.sin α ^ 2 ≤ α ^ 2 := by
            rw [← sq_abs (Real.sin α), ← sq_abs α]
            exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
          calc transverse p x ^ 2 ≤ R ^ 2 * Real.sin α ^ 2 := h2
            _ ≤ R ^ 2 * α ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg R)
            _ = (R * α) ^ 2 := by ring
        refine ⟨hax_ge, hax_le, ?_⟩
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hR0 hα0]
      obtain ⟨hax1_lo, hax1_hi, htr1⟩ := hbox x₁ hx₁
      obtain ⟨hax2_lo, hax2_hi, htr2⟩ := hbox x₂ hx₂
      obtain ⟨hax3_lo, hax3_hi, htr3⟩ := hbox x₃ hx₃
      have hw : R - R * Real.cos α ≤ R * α ^ 2 / 2 := by
        have := one_sub_cos_le_sq_div_two α
        nlinarith
      have hda2 : |axial p x₂ - axial p x₁| ≤ R * α ^ 2 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have hda3 : |axial p x₃ - axial p x₁| ≤ R * α ^ 2 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have hdt2 : |transverse p x₂ - transverse p x₁| ≤ 2 * (R * α) := by
        have := abs_sub (transverse p x₂) (transverse p x₁)
        linarith
      have hdt3 : |transverse p x₃ - transverse p x₁| ≤ 2 * (R * α) := by
        have := abs_sub (transverse p x₃) (transverse p x₁)
        linarith
      have hΔle : Δ ≤ 2 * R ^ 2 * α ^ 3 := by
        dsimp [Δ]
        rw [detAt_eq_axial_transverse hreg.2.1]
        have htri := abs_sub ((axial p x₂ - axial p x₁) * (transverse p x₃ - transverse p x₁))
          ((transverse p x₂ - transverse p x₁) * (axial p x₃ - axial p x₁))
        rw [abs_mul, abs_mul] at htri
        have hm1 : |axial p x₂ - axial p x₁| * |transverse p x₃ - transverse p x₁| ≤
            (R * α ^ 2 / 2) * (2 * (R * α)) :=
          mul_le_mul hda2 hdt3 (abs_nonneg _) (by positivity)
        have hm2 : |transverse p x₂ - transverse p x₁| * |axial p x₃ - axial p x₁| ≤
            (2 * (R * α)) * (R * α ^ 2 / 2) :=
          mul_le_mul hdt2 hda3 (abs_nonneg _) (by positivity)
        linarith
      have hcube : (2 * R * α) ^ 3 ≤ M ^ 3 :=
        pow_le_pow_left₀ (by positivity) hcost_ge 3
      have hfinal : R * (4 * Δ) ≤ M ^ 3 := by
        have h1 : R * (4 * Δ) ≤ R * (4 * (2 * R ^ 2 * α ^ 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) hR0
        have h2 : R * (4 * (2 * R ^ 2 * α ^ 3)) = (2 * R * α) ^ 3 := by ring
        linarith
      exact (le_div_iff₀ (by positivity)).mpr hfinal
  | segmentArea =>
    refine ⟨max (Real.sqrt (24 * M)) (9 * M ^ 2 * Dmax ^ 3 / Δ ^ 3),
      le_max_of_le_left (Real.sqrt_nonneg _), fun p hfeas hcost => ?_⟩
    obtain ⟨hreg, hcont⟩ := hfeas
    set R := p.radius with hRdef
    set α := angle p.t / 2 with hαdef
    have hR0 : 0 ≤ R := hreg.1
    obtain ⟨h2a0, h2a2pi⟩ := angle_bounds hreg.2.2.1 hreg.2.2.2
    have hα0 : 0 ≤ α := by rw [hαdef]; linarith
    have h2a_eq : angle p.t = 2 * α := by rw [hαdef]; ring
    have hcost' : R ^ 2 / 2 * (2 * α - Real.sin (2 * α)) ≤ M := by
      unfold cost scale shapeFactor isArea at hcost
      simp only [↓reduceIte] at hcost
      rwa [h2a_eq, ← hRdef] at hcost
    by_cases h2a1 : 1 ≤ 2 * α
    · refine le_trans ?_ (le_max_left _ _)
      have h1 : 1 - Real.sin 1 ≤ 2 * α - Real.sin (2 * α) := monotone_sub_sin h2a1
      have h2 : (1 : ℝ) / 12 ≤ 1 - Real.sin 1 := by
        simpa using sub_sin_ge_cube_div_12 (by norm_num) le_rfl
      have hRsq : R ^ 2 ≤ 24 * M := by nlinarith [sq_nonneg R]
      rw [← Real.sqrt_sq hR0]
      exact Real.sqrt_le_sqrt hRsq
    · push Not at h2a1
      refine le_trans ?_ (le_max_right _ _)
      have hsub : (2 * α) ^ 3 / 12 ≤ 2 * α - Real.sin (2 * α) :=
        sub_sin_ge_cube_div_12 (by linarith) h2a1.le
      have hRa3 : R ^ 2 * α ^ 3 ≤ 3 * M := by nlinarith [sq_nonneg R]
      have hbox : ∀ x ∈ S, R * Real.cos α ≤ axial p x ∧ axial p x ≤ R := by
        intro x hx
        obtain ⟨hns, hax_ge⟩ := hcont x hx
        simp only [isSegment, ↓reduceIte] at hax_ge
        rw [← hRdef, ← hαdef] at hax_ge
        rw [← hRdef] at hns
        refine ⟨hax_ge, ?_⟩
        unfold normSq at hns
        nlinarith [sq_nonneg (transverse p x)]
      obtain ⟨hax1_lo, hax1_hi⟩ := hbox x₁ hx₁
      obtain ⟨hax2_lo, hax2_hi⟩ := hbox x₂ hx₂
      obtain ⟨hax3_lo, hax3_hi⟩ := hbox x₃ hx₃
      obtain ⟨_, _, htr2, htr3⟩ := hdiff_le p hreg.2.1
      have hw : R - R * Real.cos α ≤ R * α ^ 2 / 2 := by
        have := one_sub_cos_le_sq_div_two α
        nlinarith
      have hda2 : |axial p x₂ - axial p x₁| ≤ R * α ^ 2 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have hda3 : |axial p x₃ - axial p x₁| ≤ R * α ^ 2 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have hΔle : Δ ≤ Dmax * R * α ^ 2 := by
        dsimp [Δ]
        rw [detAt_eq_axial_transverse hreg.2.1]
        have htri := abs_sub ((axial p x₂ - axial p x₁) * (transverse p x₃ - transverse p x₁))
          ((transverse p x₂ - transverse p x₁) * (axial p x₃ - axial p x₁))
        rw [abs_mul, abs_mul] at htri
        have hm1 : |axial p x₂ - axial p x₁| * |transverse p x₃ - transverse p x₁| ≤
            (R * α ^ 2 / 2) * Dmax :=
          mul_le_mul hda2 htr3 (abs_nonneg _) (by positivity)
        have hm2 : |transverse p x₂ - transverse p x₁| * |axial p x₃ - axial p x₁| ≤
            Dmax * (R * α ^ 2 / 2) :=
          mul_le_mul htr2 hda3 (abs_nonneg _) (by positivity)
        linarith
      have hΔ3 : Δ ^ 3 ≤ (Dmax * R * α ^ 2) ^ 3 :=
        pow_le_pow_left₀ hΔ.le hΔle 3
      have hM2 : (R ^ 2 * α ^ 3) ^ 2 ≤ (3 * M) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hRa3 2
      have hfinal : R * Δ ^ 3 ≤ 9 * M ^ 2 * Dmax ^ 3 := by
        calc R * Δ ^ 3 ≤ R * (Dmax * R * α ^ 2) ^ 3 := mul_le_mul_of_nonneg_left hΔ3 hR0
          _ = Dmax ^ 3 * (R ^ 2 * α ^ 3) ^ 2 := by ring
          _ ≤ Dmax ^ 3 * (3 * M) ^ 2 := mul_le_mul_of_nonneg_left hM2 (by positivity)
          _ = 9 * M ^ 2 * Dmax ^ 3 := by ring
      exact (le_div_iff₀ (by positivity)).mpr hfinal
  | sectorArea =>
    refine ⟨max (Real.sqrt M) (4 * Dmax * M / Δ),
      le_max_of_le_left (Real.sqrt_nonneg _), fun p hfeas hcost => ?_⟩
    obtain ⟨hreg, hcont⟩ := hfeas
    set R := p.radius with hRdef
    set α := angle p.t / 2 with hαdef
    have hR0 : 0 ≤ R := hreg.1
    obtain ⟨h2a0, h2a2pi⟩ := angle_bounds hreg.2.2.1 hreg.2.2.2
    have hα0 : 0 ≤ α := by rw [hαdef]; linarith
    have h2a_eq : angle p.t = 2 * α := by rw [hαdef]; ring
    have hcost' : R ^ 2 * α ≤ M := by
      unfold cost scale shapeFactor isArea at hcost
      simp only [↓reduceIte] at hcost
      rw [h2a_eq, ← hRdef] at hcost
      linarith
    by_cases hαhalf : Real.pi / 2 ≤ α
    · refine le_trans ?_ (le_max_left _ _)
      have hRsq : R ^ 2 ≤ M := by
        have h1 : (1 : ℝ) ≤ α := by linarith [Real.pi_gt_three]
        nlinarith [sq_nonneg R]
      rw [← Real.sqrt_sq hR0]
      exact Real.sqrt_le_sqrt hRsq
    · push Not at hαhalf
      refine le_trans ?_ (le_max_right _ _)
      have hcos_nn : 0 ≤ Real.cos α :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hαhalf.le⟩
      have htr_bound : ∀ x ∈ S, |transverse p x| ≤ R * α := by
        intro x hx
        obtain ⟨hns, hax_ge⟩ := hcont x hx
        simp only [isSegment, Bool.false_eq_true, ↓reduceIte] at hax_ge
        rw [← hαdef] at hax_ge
        rw [← hRdef] at hns
        have hD_nn : 0 ≤ normSq p x := by unfold normSq; positivity
        have hax_nn : 0 ≤ axial p x := le_trans (mul_nonneg (Real.sqrt_nonneg _) hcos_nn) hax_ge
        have hsq1 : normSq p x * Real.cos α ^ 2 ≤ axial p x ^ 2 := by
          have h1 : (Real.sqrt (normSq p x) * Real.cos α) ^ 2 ≤ axial p x ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg (normSq p x)) hcos_nn) hax_ge 2
          rw [mul_pow, Real.sq_sqrt hD_nn] at h1
          exact h1
        have htr_sq : transverse p x ^ 2 ≤ (R * α) ^ 2 := by
          have hsc : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq α]
          have h2 : transverse p x ^ 2 ≤ normSq p x * Real.sin α ^ 2 := by
            calc transverse p x ^ 2 = normSq p x - axial p x ^ 2 := by unfold normSq; ring
              _ ≤ normSq p x - normSq p x * Real.cos α ^ 2 := by linarith
              _ = normSq p x * (1 - Real.cos α ^ 2) := by ring
              _ = normSq p x * Real.sin α ^ 2 := by rw [hsc]
          have h3 : Real.sin α ^ 2 ≤ α ^ 2 := by
            rw [← sq_abs (Real.sin α), ← sq_abs α]
            exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
          calc transverse p x ^ 2 ≤ normSq p x * Real.sin α ^ 2 := h2
            _ ≤ R ^ 2 * α ^ 2 := mul_le_mul hns h3 (sq_nonneg _) (sq_nonneg R)
            _ = (R * α) ^ 2 := by ring
        rw [← Real.sqrt_sq_eq_abs]
        calc Real.sqrt (transverse p x ^ 2) ≤ Real.sqrt ((R * α) ^ 2) := Real.sqrt_le_sqrt htr_sq
          _ = R * α := Real.sqrt_sq (mul_nonneg hR0 hα0)
      have htr1 := htr_bound x₁ hx₁
      have htr2 := htr_bound x₂ hx₂
      have htr3 := htr_bound x₃ hx₃
      obtain ⟨hax2, hax3, _, _⟩ := hdiff_le p hreg.2.1
      have hdt2 : |transverse p x₂ - transverse p x₁| ≤ 2 * (R * α) := by
        have := abs_sub (transverse p x₂) (transverse p x₁); linarith
      have hdt3 : |transverse p x₃ - transverse p x₁| ≤ 2 * (R * α) := by
        have := abs_sub (transverse p x₃) (transverse p x₁); linarith
      have hΔle : Δ ≤ 4 * Dmax * R * α := by
        dsimp [Δ]
        rw [detAt_eq_axial_transverse hreg.2.1]
        have htri := abs_sub ((axial p x₂ - axial p x₁) * (transverse p x₃ - transverse p x₁))
          ((transverse p x₂ - transverse p x₁) * (axial p x₃ - axial p x₁))
        rw [abs_mul, abs_mul] at htri
        have hm1 : |axial p x₂ - axial p x₁| * |transverse p x₃ - transverse p x₁| ≤
            Dmax * (2 * (R * α)) :=
          mul_le_mul hax2 hdt3 (abs_nonneg _) (by positivity)
        have hm2 : |transverse p x₂ - transverse p x₁| * |axial p x₃ - axial p x₁| ≤
            (2 * (R * α)) * Dmax :=
          mul_le_mul hdt2 hax3 (abs_nonneg _) (by positivity)
        linarith
      have hfinal : R * Δ ≤ 4 * Dmax * M := by
        calc R * Δ ≤ R * (4 * Dmax * R * α) := mul_le_mul_of_nonneg_left hΔle hR0
          _ = 4 * Dmax * (R ^ 2 * α) := by ring
          _ ≤ 4 * Dmax * M := mul_le_mul_of_nonneg_left hcost' (by positivity)
      exact (le_div_iff₀ hΔ).mpr hfinal

private abbrev PoseVec := Point × Point × ℝ × ℝ

private def toVec (p : Pose) : PoseVec := (p.center, p.axis, p.radius, p.t)
private def ofVec (v : PoseVec) : Pose := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩

private lemma ofVec_toVec (p : Pose) : ofVec (toVec p) = p := by
  cases p; rfl

private lemma toVec_ofVec (v : PoseVec) : toVec (ofVec v) = v := by
  rcases v with ⟨c, ax, r, t⟩; rfl

private lemma continuous_axial (x : Point) : Continuous (fun v : PoseVec => axial (ofVec v) x) := by
  unfold axial ofVec
  fun_prop

private lemma continuous_transverse (x : Point) :
    Continuous (fun v : PoseVec => transverse (ofVec v) x) := by
  unfold transverse ofVec
  fun_prop

private lemma continuous_normSq (x : Point) :
    Continuous (fun v : PoseVec => normSq (ofVec v) x) := by
  unfold normSq
  exact ((continuous_axial x).pow 2).add ((continuous_transverse x).pow 2)

private lemma continuous_angle : Continuous angle := by
  unfold angle
  exact continuous_const.mul Real.continuous_arctan

private lemma continuous_cost_vec (a : ShapeCost) :
    Continuous (fun v : PoseVec => cost a (ofVec v)) := by
  unfold cost scale shapeFactor
  have hr : Continuous (fun v : PoseVec => (ofVec v).radius) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have ht : Continuous (fun v : PoseVec => (ofVec v).t) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hang : Continuous (fun v : PoseVec => angle (ofVec v).t) := continuous_angle.comp ht
  cases a <;> simp only [isArea, Bool.false_eq_true, ↓reduceIte]
  · exact ((hr.pow 2).div_const 2).mul hang
  · exact hr.mul (continuous_const.add hang)
  · exact ((hr.pow 2).div_const 2).mul (hang.sub (Real.continuous_sin.comp hang))
  · exact hr.mul (hang.add (continuous_const.mul (Real.continuous_sin.comp (hang.div_const 2))))

private lemma continuous_polyValue_vec (k : ℕ) (a : ShapeCost) :
    Continuous (fun v : PoseVec => polyValue k a (ofVec v)) := by
  have hfun : (fun v : PoseVec => polyValue k a (ofVec v)) =
      fun v => cost a (ofVec v) + scale a (ofVec v) * (upperEval k (ofVec v).t - angle (ofVec v).t) := by
    ext v; exact polyValue_eq_add_diff k a (ofVec v)
  rw [hfun]
  have hr : Continuous (fun v : PoseVec => (ofVec v).radius) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have ht : Continuous (fun v : PoseVec => (ofVec v).t) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hsc : Continuous (fun v : PoseVec => scale a (ofVec v)) := by
    unfold scale
    cases isArea a <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hr
    · exact (hr.pow 2).div_const 2
  have hup : Continuous (fun v : PoseVec => upperEval k (ofVec v).t) := by
    have : (fun v : PoseVec => upperEval k (ofVec v).t) =
        fun v => ∑ i ∈ Finset.range (2 * k + 1),
          16 * (-1 : ℝ) ^ i / ((2 * i + 1 : ℕ) : ℝ) * (ofVec v).t ^ (2 * i + 1) := by
      ext v; exact upperEval_eq_sum k _
    rw [this]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (ht.pow _)
  exact (continuous_cost_vec a).add (hsc.mul (hup.sub (continuous_angle.comp ht)))

private lemma isClosed_feasible_vec (a : ShapeCost) (S : Finset Point) :
    IsClosed {v : PoseVec | feasible a S (ofVec v)} := by
  have hr : Continuous (fun v : PoseVec => (ofVec v).radius) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have ht : Continuous (fun v : PoseVec => (ofVec v).t) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hax1 : Continuous (fun v : PoseVec => (ofVec v).axis.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have hax2 : Continuous (fun v : PoseVec => (ofVec v).axis.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have hreg : IsClosed {v : PoseVec | regularPose (ofVec v)} := by
    unfold regularPose
    have h1 : IsClosed {v : PoseVec | 0 ≤ (ofVec v).radius} := isClosed_le continuous_const hr
    have h2 : IsClosed {v : PoseVec | (ofVec v).axis.1 ^ 2 + (ofVec v).axis.2 ^ 2 = 1} :=
      isClosed_eq ((hax1.pow 2).add (hax2.pow 2)) continuous_const
    have h3 : IsClosed {v : PoseVec | 0 ≤ (ofVec v).t} := isClosed_le continuous_const ht
    have h4 : IsClosed {v : PoseVec | (ofVec v).t ^ 2 + 2 * (ofVec v).t ≤ 1} :=
      isClosed_le ((ht.pow 2).add (continuous_const.mul ht)) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hcont : ∀ x ∈ S, IsClosed {v : PoseVec | contains a (ofVec v) x} := fun x _ => by
    unfold contains
    have h1 : IsClosed {v : PoseVec | normSq (ofVec v) x ≤ (ofVec v).radius ^ 2} :=
      isClosed_le (continuous_normSq x) (hr.pow 2)
    have hcos : Continuous (fun v : PoseVec => Real.cos (angle (ofVec v).t / 2)) :=
      Real.continuous_cos.comp ((continuous_angle.comp ht).div_const 2)
    have h2 : IsClosed {v : PoseVec |
        (if isSegment a then (ofVec v).radius else Real.sqrt (normSq (ofVec v) x)) *
          Real.cos (angle (ofVec v).t / 2) ≤ axial (ofVec v) x} := by
      cases isSegment a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact isClosed_le ((Real.continuous_sqrt.comp (continuous_normSq x)).mul hcos)
          (continuous_axial x)
      · exact isClosed_le (hr.mul hcos) (continuous_axial x)
    exact h1.inter h2
  have hEq : {v : PoseVec | feasible a S (ofVec v)} =
      {v : PoseVec | regularPose (ofVec v)} ∩ ⋂ x ∈ S, {v : PoseVec | contains a (ofVec v) x} := by
    ext v; simp [feasible]
  rw [hEq]
  exact hreg.inter (isClosed_biInter hcont)

private lemma exists_min_on_closed_sub {a : ShapeCost} {S : Finset Point} (hnc : noncollinear S)
    {P : Pose → Prop} (hP_closed : IsClosed {v : PoseVec | P (ofVec v)})
    (hP_ne : ∃ p₀ : Pose, P p₀ ∧ feasible a S p₀)
    {F : Pose → ℝ} (hF_cont : Continuous (fun v : PoseVec => F (ofVec v)))
    (hF_ge : ∀ p : Pose, regularPose p → cost a p ≤ F p) :
    ∃ p : Pose, (P p ∧ feasible a S p) ∧ ∀ q : Pose, P q → feasible a S q → F p ≤ F q := by
  obtain ⟨p₀, hp₀P, hp₀feas⟩ := hP_ne
  have ⟨x₁, hx₁, _, _, _, _, _⟩ := hnc
  set M : ℝ := F p₀
  have hM : 0 ≤ M := le_trans (cost_nonneg a hp₀feas.1) (hF_ge p₀ hp₀feas.1)
  obtain ⟨Rmax, hRmax, hRbound⟩ := radius_bound_of_cost_le a S hnc M hM
  set Box : Set PoseVec :=
    (Set.Icc (x₁.1 - Rmax) (x₁.1 + Rmax) ×ˢ Set.Icc (x₁.2 - Rmax) (x₁.2 + Rmax)) ×ˢ
    ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ (Set.Icc 0 Rmax ×ˢ Set.Icc 0 1))
  have hBox_comp : IsCompact Box :=
    ((isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
  set Sub : Set PoseVec :=
    {v : PoseVec | P (ofVec v) ∧ feasible a S (ofVec v) ∧ F (ofVec v) ≤ M}
  have hSub_closed : IsClosed Sub := by
    have hEq : Sub = {v | P (ofVec v)} ∩ {v | feasible a S (ofVec v)} ∩ {v | F (ofVec v) ≤ M} := by
      ext v; simp [Sub, and_assoc]
    rw [hEq]
    exact (hP_closed.inter (isClosed_feasible_vec a S)).inter (isClosed_le hF_cont continuous_const)
  have hSub_in_Box : Sub ⊆ Box := by
    rintro ⟨⟨cx, cy⟩, ⟨ax1, ax2⟩, r, t⟩ ⟨_, hfeas, hFle⟩
    have hreg : regularPose (ofVec ((cx, cy), (ax1, ax2), r, t)) := hfeas.1
    have hcost : cost a (ofVec ((cx, cy), (ax1, ax2), r, t)) ≤ M :=
      le_trans (hF_ge _ hreg) hFle
    have hr_le : r ≤ Rmax := hRbound _ hfeas hcost
    have hr_nn : 0 ≤ r := hreg.1
    have hax_sq : ax1 ^ 2 + ax2 ^ 2 = 1 := hreg.2.1
    have ht_nn : 0 ≤ t := hreg.2.2.1
    have ht_le : t ≤ 1 := by linarith [t_le_half ht_nn hreg.2.2.2]
    have hns := (hfeas.2 x₁ hx₁).1
    rw [normSq_eq_dist_sq hax_sq] at hns
    dsimp [ofVec] at hns
    have hcx : (x₁.1 - cx) ^ 2 ≤ Rmax ^ 2 := by nlinarith [sq_nonneg (x₁.2 - cy)]
    have hcy : (x₁.2 - cy) ^ 2 ≤ Rmax ^ 2 := by nlinarith [sq_nonneg (x₁.1 - cx)]
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
            ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
             ⟨⟨hr_nn, hr_le⟩, ⟨ht_nn, ht_le⟩⟩⟩⟩
  have hSub_comp : IsCompact Sub := hBox_comp.of_isClosed_subset hSub_closed hSub_in_Box
  have hSub_ne : Sub.Nonempty := ⟨toVec p₀, by
    change P (ofVec (toVec p₀)) ∧ feasible a S (ofVec (toVec p₀)) ∧ F (ofVec (toVec p₀)) ≤ M
    rw [ofVec_toVec]
    exact ⟨hp₀P, hp₀feas, le_rfl⟩⟩
  obtain ⟨vstar, hvstar_mem, hvstar_min⟩ := hSub_comp.exists_isMinOn hSub_ne hF_cont.continuousOn
  refine ⟨ofVec vstar, ⟨hvstar_mem.1, hvstar_mem.2.1⟩, fun q hqP hqfeas => ?_⟩
  by_cases hqM : F q ≤ M
  · have hmem : toVec q ∈ Sub := by
      change P (ofVec (toVec q)) ∧ feasible a S (ofVec (toVec q)) ∧ F (ofVec (toVec q)) ≤ M
      rw [ofVec_toVec]
      exact ⟨hqP, hqfeas, hqM⟩
    simpa [ofVec_toVec] using hvstar_min hmem
  · push Not at hqM
    exact le_trans hvstar_mem.2.2 hqM.le

private lemma exists_min_allowed (s : ShapeCost) (S : Finset Point) (hnc : noncollinear S)
    {F : ShapeCost → Pose → ℝ}
    (hF_cont : ∀ a, Continuous (fun v : PoseVec => F a (ofVec v)))
    (hF_ge : ∀ a p, regularPose p → cost a p ≤ F a p) :
    ∃ a p, (allowed s a p ∧ feasible a S p) ∧
      ∀ a' q, allowed s a' q → feasible a' S q → F a p ≤ F a' q := by
  obtain ⟨p₀, hp₀_eq, hp₀_feas⟩ := exists_full_disk_pose S
  obtain ⟨p₁, ⟨_, hp₁_feas⟩, hp₁_min⟩ := exists_min_on_closed_sub (a := s) (P := fun _ => True)
    hnc isClosed_univ ⟨p₀, trivial, hp₀_feas s⟩ (hF_cont s) (hF_ge s)
  cases s with
  | sectorArea =>
    refine ⟨.sectorArea, p₁, ⟨Or.inl rfl, hp₁_feas⟩, fun a' q hall hq => ?_⟩
    rcases hall with rfl | ⟨habs, _⟩
    · exact hp₁_min q trivial hq
    · cases habs
  | segmentArea =>
    refine ⟨.segmentArea, p₁, ⟨Or.inl rfl, hp₁_feas⟩, fun a' q hall hq => ?_⟩
    rcases hall with rfl | ⟨habs, _⟩
    · exact hp₁_min q trivial hq
    · cases habs
  | segmentPerimeter =>
    refine ⟨.segmentPerimeter, p₁, ⟨Or.inl rfl, hp₁_feas⟩, fun a' q hall hq => ?_⟩
    rcases hall with rfl | ⟨habs, _⟩
    · exact hp₁_min q trivial hq
    · cases habs
  | sectorPerimeter =>
    have hP2_closed : IsClosed {v : PoseVec | (ofVec v).t ^ 2 + 2 * (ofVec v).t = 1} := by
      have ht : Continuous (fun v : PoseVec => (ofVec v).t) :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      exact isClosed_eq ((ht.pow 2).add (continuous_const.mul ht)) continuous_const
    obtain ⟨p₂, ⟨hp₂_eq, hp₂_feas⟩, hp₂_min⟩ :=
      exists_min_on_closed_sub (a := .segmentPerimeter) (P := fun p => p.t ^ 2 + 2 * p.t = 1)
        hnc hP2_closed ⟨p₀, hp₀_eq, hp₀_feas .segmentPerimeter⟩
        (hF_cont .segmentPerimeter) (hF_ge .segmentPerimeter)
    by_cases hcmp : F .sectorPerimeter p₁ ≤ F .segmentPerimeter p₂
    · refine ⟨.sectorPerimeter, p₁, ⟨Or.inl rfl, hp₁_feas⟩, fun a' q hall hq => ?_⟩
      rcases hall with rfl | ⟨_, rfl, hteq⟩
      · exact hp₁_min q trivial hq
      · exact le_trans hcmp (hp₂_min q hteq hq)
    · push Not at hcmp
      refine ⟨.segmentPerimeter, p₂, ⟨Or.inr ⟨rfl, rfl, hp₂_eq⟩, hp₂_feas⟩, fun a' q hall hq => ?_⟩
      rcases hall with rfl | ⟨_, rfl, hteq⟩
      · exact le_trans hcmp.le (hp₁_min q trivial hq)
      · exact hp₂_min q hteq hq

private lemma certificate_exists_and_approx (s : ShapeCost) (S : Finset Point) (hnc : noncollinear S)
    (bits : ℕ) :
    (∃ a p, certificate s S bits a p) ∧
    ∀ a p, certificate s S bits a p → allowed s a p ∧ feasible a S p ∧
      ∀ a' p', allowed s a' p' → feasible a' S p' →
        cost a p ≤ (1 + (1 / 2 : ℝ) ^ bits) * cost a' p' := by
  constructor
  · obtain ⟨a, p, ⟨hall, hfeas⟩, hmin⟩ :=
      exists_min_allowed s S hnc (continuous_polyValue_vec (bits + 2))
        (fun a' q hq => (cost_le_polyValue_le (bits + 2) a' hq).1)
    refine ⟨a, p, (polyFeasible_iff s a S p).mpr ⟨hall, hfeas⟩, fun a' p' hpf => ?_⟩
    obtain ⟨hall', hfeas'⟩ := (polyFeasible_iff s a' S p').mp hpf
    have hle := hmin a' p' hall' hfeas'
    have hnn : 0 ≤ polyValue (bits + 2) a' p' :=
      le_trans (cost_nonneg a' hfeas'.1) (cost_le_polyValue_le (bits + 2) a' hfeas'.1).1
    have herr : 0 ≤ error (bits + 2) := by unfold error; positivity
    nlinarith
  · intro a p ⟨hpf, hcert⟩
    obtain ⟨hall, hfeas⟩ := (polyFeasible_iff s a S p).mp hpf
    refine ⟨hall, hfeas, fun a' p' hall' hfeas' => ?_⟩
    have hpf' : polyFeasible s a' S p' := (polyFeasible_iff s a' S p').mpr ⟨hall', hfeas'⟩
    have h1 : cost a p ≤ polyValue (bits + 2) a p := (cost_le_polyValue_le (bits + 2) a hfeas.1).1
    have h2 : polyValue (bits + 2) a p ≤ (1 + error (bits + 2)) * polyValue (bits + 2) a' p' :=
      hcert a' p' hpf'
    have h3 : polyValue (bits + 2) a' p' ≤ (1 + error (bits + 2)) * cost a' p' :=
      (cost_le_polyValue_le (bits + 2) a' hfeas'.1).2
    have herr_nn : 0 ≤ error (bits + 2) := by unfold error; positivity
    have h4 : cost a p ≤ (1 + error (bits + 2)) ^ 2 * cost a' p' := by
      calc cost a p ≤ polyValue (bits + 2) a p := h1
        _ ≤ (1 + error (bits + 2)) * polyValue (bits + 2) a' p' := h2
        _ ≤ (1 + error (bits + 2)) * ((1 + error (bits + 2)) * cost a' p') := by
            exact mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = (1 + error (bits + 2)) ^ 2 * cost a' p' := by ring
    have hsq_le : (1 + error (bits + 2)) ^ 2 ≤ 1 + (1 / 2 : ℝ) ^ bits := by
      have he_eq : error (bits + 2) = (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ bits := by
        unfold error
        rw [pow_add]
        norm_num
        ring
      have hpow_le : (1 / 16 : ℝ) ^ bits ≤ (1 / 2 : ℝ) ^ bits :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) bits
      have hpow_le1 : (1 / 16 : ℝ) ^ bits ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have he_le1 : error (bits + 2) ≤ 1 / 16 := by
        rw [he_eq]; nlinarith
      have he_le : error (bits + 2) ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ bits := by
        rw [he_eq]; linarith
      nlinarith
    exact le_trans h4 (mul_le_mul_of_nonneg_right hsq_le (cost_nonneg a' hfeas'.1))

end OMA.P_mo_361590

theorem OMA.solution : type_of% @OMA.S_mo_361590.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_361590.semidisk_min_on_frontier
  · exact OMA.P_mo_361590.oriented_iff_not_mem_interior
  · intro s S hnc
    exact OMA.P_mo_361590.exists_min_allowed s S hnc
      OMA.P_mo_361590.continuous_cost_vec (fun _ _ _ => le_rfl)
  · intro k s S hnc
    obtain ⟨a, p, ⟨hall, hfeas⟩, hmin⟩ :=
      OMA.P_mo_361590.exists_min_allowed s S hnc
        (OMA.P_mo_361590.continuous_polyValue_vec k)
        (fun a' q hq => (OMA.P_mo_361590.cost_le_polyValue_le k a' hq).1)
    refine ⟨a, p, (OMA.P_mo_361590.polyFeasible_iff s a S p).mpr ⟨hall, hfeas⟩,
      fun a' q hpf => ?_⟩
    obtain ⟨hall', hfeas'⟩ := (OMA.P_mo_361590.polyFeasible_iff s a' S q).mp hpf
    exact hmin a' q hall' hfeas'
  · exact OMA.P_mo_361590.certificate_exists_and_approx
  · exact OMA.P_mo_361590.natDegree_upperPolynomial

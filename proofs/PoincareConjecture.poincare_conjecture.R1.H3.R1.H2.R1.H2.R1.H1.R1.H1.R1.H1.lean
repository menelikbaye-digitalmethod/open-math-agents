import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step PoincareConjecture.poincare_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @bgross0
--
-- The closed star of a triangle with exactly two link vertices p, q is the union of two
-- tetrahedra. With W the span of the triangle directions and p - q, every secant-free plane of
-- codimension 3 is a graph over the orthogonal complement of W, and in that one chart the
-- secant-free planes form a convex set. A straight-line homotopy in the chart contracts it.

open Geometry Set ContinuousLinearMap InnerProductSpace
open scoped BigOperators Topology unitInterval

namespace OMA.TriangleStar

theorem isInvertible_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] V) (hinj : Function.Injective A) :
    A.IsInvertible := by
  have hbij : Function.Bijective A.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : V ≃L[ℝ] V := (LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

/-- Planes of codimension 3 that satisfy a condition `Q` forcing transversality to a fixed
3-dimensional `W` form a contractible space as soon as `Q` is convex and inhabited in the graph
chart over the orthogonal complement of `W`. -/
theorem chart_contractible (m : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (hdimW : Module.finrank ℝ W = 3)
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin m)) → Prop)
    (hQW : ∀ P, Q P → P ⊓ W = ⊥)
    (hconv : ∀ T₀ T₁ : Wᗮ →L[ℝ] W,
      Q (LinearMap.range (Wᗮ.subtypeL + W.subtypeL.comp T₀).toLinearMap) →
      Q (LinearMap.range (Wᗮ.subtypeL + W.subtypeL.comp T₁).toLinearMap) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        Q (LinearMap.range (Wᗮ.subtypeL + W.subtypeL.comp ((1 - t) • T₀ + t • T₁)).toLinearMap))
    (hne : ∃ T : Wᗮ →L[ℝ] W,
      Q (LinearMap.range (Wᗮ.subtypeL + W.subtypeL.comp T).toLinearMap)) :
    let E := EuclideanSpace ℝ (Fin m)
    let G := {P : Submodule ℝ E // Module.finrank ℝ P + 3 = m ∧ Q P}
    let topo : TopologicalSpace G :=
      TopologicalSpace.induced (fun P : G => P.val.starProjection) inferInstance
    @ContractibleSpace G topo := by
  intro E G topo
  let : TopologicalSpace G := topo
  have hdimE : Module.finrank ℝ E = m := finrank_euclideanSpace_fin
  have hsumW : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = m :=
    W.finrank_add_finrank_orthogonal.trans hdimE
  have hm3 : 3 ≤ m := by omega
  let F : (Wᗮ →L[ℝ] W) → (Wᗮ →L[ℝ] E) := fun T => Wᗮ.subtypeL + W.subtypeL.comp T
  have hF_apply (T : Wᗮ →L[ℝ] W) (u : Wᗮ) : F T u = (u : E) + (T u : E) := rfl
  have hF_inj (T : Wᗮ →L[ℝ] W) : Function.Injective (F T) := by
    intro u₁ u₂ h
    have h0 : ((u₁ - u₂ : Wᗮ) : E) = -((T (u₁ - u₂) : W) : E) := by
      have hsub : F T (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
      rw [hF_apply] at hsub
      exact eq_neg_of_add_eq_zero_left hsub
    have hmemW : ((u₁ - u₂ : Wᗮ) : E) ∈ W := by
      rw [h0]
      exact W.neg_mem (T (u₁ - u₂)).2
    have hbot : ((u₁ - u₂ : Wᗮ) : E) ∈ W ⊓ Wᗮ := ⟨hmemW, (u₁ - u₂).2⟩
    rw [W.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
    exact sub_eq_zero.mp (Subtype.ext hbot)
  let gram : (Wᗮ →L[ℝ] W) → (Wᗮ →L[ℝ] Wᗮ) := fun T => (adjoint (F T)).comp (F T)
  have hgram_inv (T : Wᗮ →L[ℝ] W) : (gram T).IsInvertible := by
    apply isInvertible_of_injective
    intro u₁ u₂ h
    have hsub : gram T (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
    have hinn : ⟪F T (u₁ - u₂), F T (u₁ - u₂)⟫_ℝ = 0 := by
      rw [← adjoint_inner_left (F T)]
      change ⟪gram T (u₁ - u₂), u₁ - u₂⟫_ℝ = 0
      rw [hsub, inner_zero_left]
    exact sub_eq_zero.mp (hF_inj T (by rw [inner_self_eq_zero.mp hinn, map_zero]))
  let graphP : (Wᗮ →L[ℝ] W) → Submodule ℝ E := fun T => LinearMap.range (F T).toLinearMap
  have hgraph_rank (T : Wᗮ →L[ℝ] W) : Module.finrank ℝ (graphP T) + 3 = m := by
    have hfr : Module.finrank ℝ (LinearMap.range (F T).toLinearMap) = Module.finrank ℝ Wᗮ :=
      LinearMap.finrank_range_of_inj (hF_inj T)
    change Module.finrank ℝ (LinearMap.range (F T).toLinearMap) + 3 = m
    omega
  have hproj_formula (T : Wᗮ →L[ℝ] W) :
      (graphP T).starProjection =
        (F T).comp ((gram T).inverse.comp (adjoint (F T))) := by
    apply ContinuousLinearMap.ext
    intro v
    let u : Wᗮ := (gram T).inverse ((adjoint (F T)) v)
    change (LinearMap.range (F T).toLinearMap).starProjection v = F T u
    have humem : F T u ∈ LinearMap.range (F T).toLinearMap := ⟨u, rfl⟩
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero humem
    rintro _ ⟨w, rfl⟩
    change ⟪v - F T u, F T w⟫_ℝ = 0
    rw [← adjoint_inner_left (F T), map_sub]
    have hgu : (adjoint (F T)) (F T u) = (adjoint (F T)) v :=
      (hgram_inv T).self_apply_inverse ((adjoint (F T)) v)
    rw [hgu, sub_self, inner_zero_left]
  let S_op : (E →L[ℝ] E) → (Wᗮ →L[ℝ] Wᗮ) :=
    fun L => Wᗮ.orthogonalProjectionOnto.comp (L.comp Wᗮ.subtypeL)
  have hS_inv (P : G) : (S_op P.val.starProjection).IsInvertible := by
    apply isInvertible_of_injective
    intro u₁ u₂ h
    have hsub : S_op P.val.starProjection (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
    let d : Wᗮ := u₁ - u₂
    have hd_proj : Wᗮ.starProjection (P.val.starProjection (d : E)) = 0 :=
      congrArg Subtype.val hsub
    have hd_orth : P.val.starProjection (d : E) ∈ Wᗮᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mp hd_proj
    have hinn0 : ⟪P.val.starProjection (d : E), (d : E)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hd_orth (d : E) d.2
    have hnorm0 : ⟪P.val.starProjection (d : E), P.val.starProjection (d : E)⟫_ℝ = 0 := by
      have hsym := Submodule.inner_starProjection_left_eq_right P.val (d : E)
        (P.val.starProjection (d : E))
      have hidem : P.val.starProjection (P.val.starProjection (d : E)) =
          P.val.starProjection (d : E) :=
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem P.val (d : E))
      rw [hsym, hidem, real_inner_comm, hinn0]
    have hp0 : P.val.starProjection (d : E) = 0 := inner_self_eq_zero.mp hnorm0
    have hd_Porth : (d : E) ∈ P.valᗮ := (Submodule.starProjection_apply_eq_zero_iff P.val).mp hp0
    have hPW_bot : P.val ⊓ W = ⊥ := hQW P.val P.2.2
    have hPW_top : P.val ⊔ W = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hmod := P.val.finrank_sup_add_finrank_inf_eq W
      rw [hPW_bot, finrank_bot, add_zero, hdimW, P.2.1] at hmod
      exact hmod.trans hdimE.symm
    have hd_zero : (d : E) = 0 := by
      apply ext_inner_right ℝ
      intro z
      have hz_top : z ∈ P.val ⊔ W := hPW_top.symm ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hz_top
      obtain ⟨p, hp, w, hw, rfl⟩ := hz_top
      rw [inner_add_right, inner_zero_left]
      have hp0' : ⟪(d : E), p⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hd_Porth p hp
      have hw0' : ⟪(d : E), w⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact d.2 w hw
      rw [hp0', hw0', add_zero]
    exact sub_eq_zero.mp (Subtype.ext hd_zero)
  let toHom : G → (Wᗮ →L[ℝ] W) := fun P =>
    W.orthogonalProjectionOnto.comp
      (P.val.starProjection.comp (Wᗮ.subtypeL.comp (S_op P.val.starProjection).inverse))
  have hleft (P : G) : graphP (toHom P) = P.val := by
    have hle : graphP (toHom P) ≤ P.val := by
      rintro _ ⟨u, rfl⟩
      let v : Wᗮ := (S_op P.val.starProjection).inverse u
      let z : E := P.val.starProjection (v : E)
      have hzP : z ∈ P.val := Submodule.starProjection_apply_mem P.val (v : E)
      have hzU : Wᗮ.starProjection z = (u : E) := by
        have h1 : Wᗮ.orthogonalProjectionOnto z = u :=
          (hS_inv P).self_apply_inverse u
        exact congrArg Subtype.val h1
      have hzW : W.starProjection z = ((toHom P u : W) : E) := rfl
      have hsum_z : Wᗮ.starProjection z + W.starProjection z = z := by
        have hw_mem : z - W.starProjection z ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal z
        have hw_eq : Wᗮ.starProjection z = z - W.starProjection z := by
          apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem
          intro y hy
          rw [sub_sub_cancel]
          exact hy (W.starProjection z) (Submodule.starProjection_apply_mem W z)
        rw [hw_eq, sub_add_cancel]
      change (u : E) + ((toHom P u : W) : E) ∈ P.val
      rw [← hzU, ← hzW, hsum_z]
      exact hzP
    have hfr1 : Module.finrank ℝ (graphP (toHom P)) = m - 3 := by
      have := hgraph_rank (toHom P); omega
    have hfr2 : Module.finrank ℝ P.val = m - 3 := by
      have := P.2.1; omega
    exact Submodule.eq_of_le_of_finrank_eq hle (hfr1.trans hfr2.symm)
  have hF_cont : Continuous F := by
    refine continuous_const.add ?_
    exact (ContinuousLinearMap.compL ℝ Wᗮ W E W.subtypeL).continuous
  have hadj_cont : Continuous (fun T : Wᗮ →L[ℝ] W => adjoint (F T)) :=
    ContinuousLinearMap.adjoint.continuous.comp hF_cont
  have hgram_cont : Continuous gram := hadj_cont.clm_comp hF_cont
  have hgram_inv_cont : Continuous (fun T : Wᗮ →L[ℝ] W => (gram T).inverse) :=
    continuous_iff_continuousAt.mpr fun T =>
      ((hgram_inv T).contDiffAt_map_inverse (n := ⊤)).continuousAt.comp hgram_cont.continuousAt
  have hgraph_cont : Continuous (fun T : Wᗮ →L[ℝ] W => (graphP T).starProjection) := by
    have hfun : (fun T : Wᗮ →L[ℝ] W => (graphP T).starProjection) =
        fun T : Wᗮ →L[ℝ] W => (F T).comp ((gram T).inverse.comp (adjoint (F T))) := by
      funext T
      exact hproj_formula T
    rw [hfun]
    exact hF_cont.clm_comp (hgram_inv_cont.clm_comp hadj_cont)
  have hprojG_cont : Continuous (fun P : G => P.val.starProjection) := continuous_induced_dom
  have hS_cont : Continuous (fun P : G => S_op P.val.starProjection) :=
    continuous_const.clm_comp (hprojG_cont.clm_comp continuous_const)
  have hS_inv_cont : Continuous (fun P : G => (S_op P.val.starProjection).inverse) :=
    continuous_iff_continuousAt.mpr fun P =>
      ContinuousAt.comp (g := ContinuousLinearMap.inverse)
        (f := fun Q' : G => S_op Q'.val.starProjection)
        ((hS_inv P).contDiffAt_map_inverse (n := ⊤)).continuousAt hS_cont.continuousAt
  have htoHom_cont : Continuous toHom :=
    continuous_const.clm_comp (hprojG_cont.clm_comp (continuous_const.clm_comp hS_inv_cont))
  obtain ⟨Tstar, hTstar⟩ := hne
  let mix : I × G → (Wᗮ →L[ℝ] W) := fun x =>
    (1 - (x.1 : ℝ)) • toHom x.2 + (x.1 : ℝ) • Tstar
  have hmix_cont : Continuous mix :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (htoHom_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hmixQ (x : I × G) : Q (graphP (mix x)) :=
    hconv (toHom x.2) Tstar (by
      have h := hleft x.2
      change Q (graphP (toHom x.2))
      rw [h]
      exact x.2.2.2) hTstar (x.1 : ℝ) x.1.2.1 x.1.2.2
  have hmix0 (P : G) : mix (0, P) = toHom P := by
    apply ContinuousLinearMap.ext
    intro u
    change ((1 - ((0 : I) : ℝ)) • toHom P + ((0 : I) : ℝ) • Tstar) u = toHom P u
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  have hmix1 (P : G) : mix (1, P) = Tstar := by
    apply ContinuousLinearMap.ext
    intro u
    change ((1 - ((1 : I) : ℝ)) • toHom P + ((1 : I) : ℝ) • Tstar) u = Tstar u
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨graphP Tstar, hgraph_rank Tstar, hTstar⟩, ⟨{
    toFun := fun x => ⟨graphP (mix x), hgraph_rank (mix x), hmixQ x⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · rw [continuous_induced_rng]
    exact hgraph_cont.comp hmix_cont
  · intro P
    apply Subtype.ext
    change graphP (mix (0, P)) = P.val
    rw [hmix0, hleft]
  · intro P
    apply Subtype.ext
    change graphP (mix (1, P)) = graphP Tstar
    rw [hmix1]


theorem comb4_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V} (hC : Convex ℝ C)
    {a b c d : V} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    {β γ δ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (h : β + γ + δ ≤ 1) :
    a + β • (b - a) + γ • (c - a) + δ • (d - a) ∈ C := by
  have key := hC.sum_mem (t := Finset.univ) (w := ![1 - β - γ - δ, β, γ, δ]) (z := ![a, b, c, d])
    (by
      intro i _
      fin_cases i
      · change 0 ≤ 1 - β - γ - δ
        linarith
      · exact hβ
      · exact hγ
      · exact hδ)
    (by
      rw [Fin.sum_univ_four]
      change 1 - β - γ - δ + β + γ + δ = 1
      ring)
    (by
      intro i _
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
      · exact hd)
  rw [Fin.sum_univ_four] at key
  have e : a + β • (b - a) + γ • (c - a) + δ • (d - a) =
      (1 - β - γ - δ) • a + β • b + γ • c + δ • d := by module
  rw [e]
  exact key

/-- Linear conditions on `x - a` pass from a set to its convex hull. -/
theorem hull_sub_of_linear {V : Type*} [AddCommGroup V] [Module ℝ V] (a : V) (X : Set V)
    (D : Submodule ℝ V) (φ ψ : V →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ X, x - a ∈ D ∧ 0 ≤ φ (x - a) ∧ ψ (x - a) = 0) :
    ∀ x ∈ convexHull ℝ X, x - a ∈ D ∧ 0 ≤ φ (x - a) ∧ ψ (x - a) = 0 := by
  have hsub : convexHull ℝ X ⊆ {x : V | x - a ∈ D ∧ 0 ≤ φ (x - a) ∧ ψ (x - a) = 0} := by
    apply convexHull_min
    · intro x hx
      exact h x hx
    · intro x hx y hy α β hα hβ hαβ
      obtain ⟨hxD, hx3, hx4⟩ := hx
      obtain ⟨hyD, hy3, hy4⟩ := hy
      have e : α • x + β • y - a = α • (x - a) + β • (y - a) := by
        have h1 : a = (α + β) • a := by rw [hαβ, one_smul]
        calc α • x + β • y - a = α • x + β • y - (α + β) • a := by rw [← h1]
          _ = α • (x - a) + β • (y - a) := by module
      refine ⟨?_, ?_, ?_⟩
      · rw [e]
        exact D.add_mem (D.smul_mem α hxD) (D.smul_mem β hyD)
      · rw [e, map_add, map_smul, map_smul]
        exact add_nonneg (smul_nonneg hα hx3) (smul_nonneg hβ hy3)
      · rw [e, map_add, map_smul, map_smul, hx4, hy4, smul_zero, smul_zero, add_zero]
  exact fun x hx => hsub hx

theorem split_abs (r : ℝ) : ∃ u : ℝ, 0 ≤ u ∧ 0 ≤ r + u ∧ u ≤ |r| ∧ r + u ≤ |r| := by
  rcases le_total 0 r with h | h
  · exact ⟨0, le_rfl, by linarith, abs_nonneg r, by rw [abs_of_nonneg h]; linarith⟩
  · exact ⟨-r, by linarith, by linarith, by rw [abs_of_nonpos h], by rw [abs_of_nonpos h]; linarith⟩

theorem sign_mix (A₀ B₀ A₁ B₁ t : ℝ) (h₀ : 0 < A₀ * B₀) (h₁ : 0 < A₁ * B₁)
    (hsum : A₀ + B₀ = A₁ + B₁) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < ((1 - t) * A₀ + t * A₁) * ((1 - t) * B₀ + t * B₁) := by
  have hs : 0 ≤ 1 - t := by linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₀ with ⟨a0, b0⟩ | ⟨a0, b0⟩
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · have hA : 0 < (1 - t) * A₀ + t * A₁ := by
        rcases le_total t (1 / 2) with h | h
        · have h2 : 0 < (1 - t) * A₀ := mul_pos (by linarith) a0
          have h3 : 0 ≤ t * A₁ := mul_nonneg ht0 a1.le
          linarith
        · have h2 : 0 ≤ (1 - t) * A₀ := mul_nonneg hs a0.le
          have h3 : 0 < t * A₁ := mul_pos (by linarith) a1
          linarith
      have hB : 0 < (1 - t) * B₀ + t * B₁ := by
        rcases le_total t (1 / 2) with h | h
        · have h2 : 0 < (1 - t) * B₀ := mul_pos (by linarith) b0
          have h3 : 0 ≤ t * B₁ := mul_nonneg ht0 b1.le
          linarith
        · have h2 : 0 ≤ (1 - t) * B₀ := mul_nonneg hs b0.le
          have h3 : 0 < t * B₁ := mul_pos (by linarith) b1
          linarith
      exact mul_pos hA hB
    · linarith
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · linarith
    · have hA : (1 - t) * A₀ + t * A₁ < 0 := by
        rcases le_total t (1 / 2) with h | h
        · have h2 : (1 - t) * A₀ < 0 := mul_neg_of_pos_of_neg (by linarith) a0
          have h3 : t * A₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 a1.le
          linarith
        · have h2 : (1 - t) * A₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs a0.le
          have h3 : t * A₁ < 0 := mul_neg_of_pos_of_neg (by linarith) a1
          linarith
      have hB : (1 - t) * B₀ + t * B₁ < 0 := by
        rcases le_total t (1 / 2) with h | h
        · have h2 : (1 - t) * B₀ < 0 := mul_neg_of_pos_of_neg (by linarith) b0
          have h3 : t * B₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 b1.le
          linarith
        · have h2 : (1 - t) * B₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs b0.le
          have h3 : t * B₁ < 0 := mul_neg_of_pos_of_neg (by linarith) b1
          linarith
      exact mul_pos_of_neg_of_neg hA hB

/-- Coordinates adapted to five affinely independent points `a b c p q`. -/
theorem coords_exist (m : ℕ) (a b c p q : EuclideanSpace ℝ (Fin m))
    (hinj : ∀ k : Fin 4 → ℝ,
      k 0 • (b - a) + k 1 • (c - a) + k 2 • (p - a) + k 3 • (q - a) = 0 → k = 0) :
    ∃ (f : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (g3 g4 : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ)
      (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
      (∀ k, f k = k 0 • (b - a) + k 1 • (c - a) + k 2 • (p - a) + k 3 • (q - a)) ∧
      (∀ k, g3 (f k) = k 2) ∧ (∀ k, g4 (f k) = k 3) ∧
      Module.finrank ℝ W = 3 ∧ (∀ v, v ∈ W ↔ ∃ k : Fin 4 → ℝ, k 2 + k 3 = 0 ∧ f k = v) := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).smulRight (b - a) +
    (LinearMap.proj 1 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).smulRight (c - a) +
    (LinearMap.proj 2 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).smulRight (p - a) +
    (LinearMap.proj 3 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).smulRight (q - a)
  have hf (k : Fin 4 → ℝ) :
      f k = k 0 • (b - a) + k 1 • (c - a) + k 2 • (p - a) + k 3 • (q - a) := rfl
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    exact hinj k (by rw [← hf]; exact hk)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf_inj)
  have hgf (k : Fin 4 → ℝ) : g (f k) = k := LinearMap.congr_fun hg k
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj 2 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) + (LinearMap.proj 3 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
  have hφ (k : Fin 4 → ℝ) : φ k = k 2 + k 3 := rfl
  have hsurj : Function.Surjective φ := by
    intro r
    refine ⟨![0, 0, r, 0], ?_⟩
    rw [hφ]
    change r + 0 = r
    rw [add_zero]
  have hker : Module.finrank ℝ (LinearMap.ker φ) = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h
    omega
  refine ⟨f, (LinearMap.proj 2 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ g,
    (LinearMap.proj 3 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ g, (LinearMap.ker φ).map f, hf, ?_, ?_, ?_, ?_⟩
  · intro k
    change (g (f k)) 2 = k 2
    rw [hgf]
  · intro k
    change (g (f k)) 3 = k 3
    rw [hgf]
  · rw [← hker]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf_inj (LinearMap.ker φ))).symm
  · intro v
    simp only [Submodule.mem_map, LinearMap.mem_ker, hφ]

/-- The space of secant-free planes of the union of two tetrahedra sharing a triangle. -/
theorem bipyramid_contractible (m : ℕ) (a b c p q : EuclideanSpace ℝ (Fin m))
    (hinj : ∀ k : Fin 4 → ℝ,
      k 0 • (b - a) + k 1 • (c - a) + k 2 • (p - a) + k 3 • (q - a) = 0 → k = 0)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (hS : S = convexHull ℝ {a, b, c, p} ∪ convexHull ℝ {a, b, c, q}) :
    let E := EuclideanSpace ℝ (Fin m)
    let G := {P : Submodule ℝ E //
      Module.finrank ℝ P + 3 = m ∧ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ P → x = y}
    let topo : TopologicalSpace G :=
      TopologicalSpace.induced (fun P : G => P.val.starProjection) inferInstance
    @ContractibleSpace G topo := by
  intro E G topo
  obtain ⟨f, g3, g4, W, hf, hg3, hg4, hWdim, hWmem⟩ := coords_exist m a b c p q hinj
  -- membership of the two hulls in coordinate half-spaces
  have hpt : ∀ k : Fin 4 → ℝ, a + f k - a ∈ LinearMap.range f := by
    intro k
    rw [add_sub_cancel_left]
    exact ⟨k, rfl⟩
  have hb : b = a + f ![1, 0, 0, 0] := by
    rw [hf]
    change b = a + ((1 : ℝ) • (b - a) + (0 : ℝ) • (c - a) + (0 : ℝ) • (p - a) + (0 : ℝ) • (q - a))
    module
  have hc : c = a + f ![0, 1, 0, 0] := by
    rw [hf]
    change c = a + ((0 : ℝ) • (b - a) + (1 : ℝ) • (c - a) + (0 : ℝ) • (p - a) + (0 : ℝ) • (q - a))
    module
  have hp : p = a + f ![0, 0, 1, 0] := by
    rw [hf]
    change p = a + ((0 : ℝ) • (b - a) + (0 : ℝ) • (c - a) + (1 : ℝ) • (p - a) + (0 : ℝ) • (q - a))
    module
  have hq : q = a + f ![0, 0, 0, 1] := by
    rw [hf]
    change q = a + ((0 : ℝ) • (b - a) + (0 : ℝ) • (c - a) + (0 : ℝ) • (p - a) + (1 : ℝ) • (q - a))
    module
  have hval : ∀ (k : Fin 4 → ℝ), g3 (a + f k - a) = k 2 ∧ g4 (a + f k - a) = k 3 := by
    intro k
    rw [add_sub_cancel_left]
    exact ⟨hg3 k, hg4 k⟩
  have hhullP : ∀ x ∈ convexHull ℝ ({a, b, c, p} : Set E),
      x - a ∈ LinearMap.range f ∧ 0 ≤ g3 (x - a) ∧ g4 (x - a) = 0 := by
    apply hull_sub_of_linear
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h
    · rw [h, sub_self]
      exact ⟨Submodule.zero_mem _, by rw [map_zero], by rw [map_zero]⟩
    · rw [h, hb]
      exact ⟨hpt _, by rw [(hval _).1]; exact le_rfl, by rw [(hval _).2]; rfl⟩
    · rw [h, hc]
      exact ⟨hpt _, by rw [(hval _).1]; exact le_rfl, by rw [(hval _).2]; rfl⟩
    · rw [h, hp]
      exact ⟨hpt _, by rw [(hval _).1]; exact zero_le_one, by rw [(hval _).2]; rfl⟩
  have hhullQ : ∀ x ∈ convexHull ℝ ({a, b, c, q} : Set E),
      x - a ∈ LinearMap.range f ∧ 0 ≤ g4 (x - a) ∧ g3 (x - a) = 0 := by
    apply hull_sub_of_linear
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h
    · rw [h, sub_self]
      exact ⟨Submodule.zero_mem _, by rw [map_zero], by rw [map_zero]⟩
    · rw [h, hb]
      exact ⟨hpt _, by rw [(hval _).2]; exact le_rfl, by rw [(hval _).1]; rfl⟩
    · rw [h, hc]
      exact ⟨hpt _, by rw [(hval _).2]; exact le_rfl, by rw [(hval _).1]; rfl⟩
    · rw [h, hq]
      exact ⟨hpt _, by rw [(hval _).2]; exact zero_le_one, by rw [(hval _).1]; rfl⟩
  subst hS
  -- a secant direction with opposite signs is realised by two points of the star
  have hsec_fwd : ∀ P : Submodule ℝ E,
      (∀ x ∈ convexHull ℝ ({a, b, c, p} : Set E) ∪ convexHull ℝ {a, b, c, q},
        ∀ y ∈ convexHull ℝ ({a, b, c, p} : Set E) ∪ convexHull ℝ {a, b, c, q},
          x - y ∈ P → x = y) →
      ∀ k : Fin 4 → ℝ, f k ∈ P → 0 ≤ k 2 → k 3 ≤ 0 → f k = 0 := by
    intro P hP k hkP h2 h3
    obtain ⟨u0, hu0n, hu0k, hu0a, hk0a⟩ := split_abs (k 0)
    obtain ⟨u1, hu1n, hu1k, hu1a, hk1a⟩ := split_abs (k 1)
    have hMpos : 0 < 1 + |k 0| + |k 1| + |k 2| + |k 3| := by
      have := abs_nonneg (k 0); have := abs_nonneg (k 1)
      have := abs_nonneg (k 2); have := abs_nonneg (k 3)
      linarith
    obtain ⟨ε, hε, hεM⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (1 + |k 0| + |k 1| + |k 2| + |k 3|) = 1 / 2 :=
      ⟨1 / (2 * (1 + |k 0| + |k 1| + |k 2| + |k 3|)), by positivity, by field_simp⟩
    have hk2a : k 2 ≤ |k 2| := le_abs_self _
    have hk3a : -(k 3) ≤ |k 3| := neg_le_abs _
    have hx : a + (1 / 4 + ε * (k 0 + u0)) • (b - a) + (1 / 4 + ε * (k 1 + u1)) • (c - a) +
        (ε * k 2) • (p - a) ∈ convexHull ℝ ({a, b, c, p} : Set E) := by
      apply comb4_mem (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      · have := mul_nonneg hε.le hu0k; linarith
      · have := mul_nonneg hε.le hu1k; linarith
      · exact mul_nonneg hε.le h2
      · have h4 : ε * (k 0 + u0 + (k 1 + u1) + k 2) ≤
            ε * (1 + |k 0| + |k 1| + |k 2| + |k 3|) :=
          mul_le_mul_of_nonneg_left (by have := abs_nonneg (k 3); linarith) hε.le
        nlinarith
    have hy : a + (1 / 4 + ε * u0) • (b - a) + (1 / 4 + ε * u1) • (c - a) +
        (ε * (-(k 3))) • (q - a) ∈ convexHull ℝ ({a, b, c, q} : Set E) := by
      apply comb4_mem (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      · have := mul_nonneg hε.le hu0n; linarith
      · have := mul_nonneg hε.le hu1n; linarith
      · exact mul_nonneg hε.le (by linarith)
      · have h4 : ε * (u0 + u1 + -(k 3)) ≤
            ε * (1 + |k 0| + |k 1| + |k 2| + |k 3|) :=
          mul_le_mul_of_nonneg_left (by have := abs_nonneg (k 2); linarith) hε.le
        nlinarith
    have hdiff : (a + (1 / 4 + ε * (k 0 + u0)) • (b - a) + (1 / 4 + ε * (k 1 + u1)) • (c - a) +
        (ε * k 2) • (p - a)) - (a + (1 / 4 + ε * u0) • (b - a) + (1 / 4 + ε * u1) • (c - a) +
        (ε * (-(k 3))) • (q - a)) = ε • f k := by
      rw [hf]
      module
    have heq := hP _ (Or.inl hx) _ (Or.inr hy) (by rw [hdiff]; exact P.smul_mem ε hkP)
    have h0 : ε • f k = 0 := by rw [← hdiff, heq, sub_self]
    exact (smul_eq_zero.mp h0).resolve_left hε.ne'
  have hsec_pos : ∀ P : Submodule ℝ E,
      (∀ x ∈ convexHull ℝ ({a, b, c, p} : Set E) ∪ convexHull ℝ {a, b, c, q},
        ∀ y ∈ convexHull ℝ ({a, b, c, p} : Set E) ∪ convexHull ℝ {a, b, c, q},
          x - y ∈ P → x = y) →
      ∀ k : Fin 4 → ℝ, f k ∈ P → f k ≠ 0 → 0 < k 2 * k 3 := by
    intro P hP k hkP hk0
    by_contra hneg
    have hle : k 2 * k 3 ≤ 0 := not_lt.mp hneg
    have hcases : (0 ≤ k 2 ∧ k 3 ≤ 0) ∨ (k 2 ≤ 0 ∧ 0 ≤ k 3) := by
      rcases le_total 0 (k 2) with h2 | h2 <;> rcases le_total 0 (k 3) with h3 | h3
      · have hz : k 2 * k 3 = 0 := le_antisymm hle (mul_nonneg h2 h3)
        rcases mul_eq_zero.mp hz with h | h
        · exact Or.inr ⟨h.le, h3⟩
        · exact Or.inl ⟨h2, h.le⟩
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h2, h3⟩
      · have hz : k 2 * k 3 = 0 := le_antisymm hle (mul_nonneg_of_nonpos_of_nonpos h2 h3)
        rcases mul_eq_zero.mp hz with h | h
        · exact Or.inl ⟨h.ge, h3⟩
        · exact Or.inr ⟨h2, h.ge⟩
    rcases hcases with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact hk0 (hsec_fwd P hP k hkP h2 h3)
    · have hneg' : f (-k) = 0 :=
        hsec_fwd P hP (-k) (by rw [map_neg]; exact P.neg_mem hkP)
          (by change 0 ≤ -(k 2); linarith) (by change -(k 3) ≤ 0; linarith)
      rw [map_neg, neg_eq_zero] at hneg'
      exact hk0 hneg'
  have hsec_back : ∀ P : Submodule ℝ E,
      (∀ k : Fin 4 → ℝ, f k ∈ P → f k ≠ 0 → 0 < k 2 * k 3) →
      (∀ x ∈ convexHull ℝ ({a, b, c, p} : Set E) ∪ convexHull ℝ {a, b, c, q},
        ∀ y ∈ convexHull ℝ ({a, b, c, p} : Set E) ∪ convexHull ℝ {a, b, c, q},
          x - y ∈ P → x = y) := by
    intro P H x hx y hy hxy
    by_contra hne
    have hxD : x - a ∈ LinearMap.range f := by
      rcases hx with hx | hx
      · exact (hhullP x hx).1
      · exact (hhullQ x hx).1
    have hyD : y - a ∈ LinearMap.range f := by
      rcases hy with hy | hy
      · exact (hhullP y hy).1
      · exact (hhullQ y hy).1
    obtain ⟨kx, hkx⟩ := hxD
    obtain ⟨ky, hky⟩ := hyD
    have hfk : f (kx - ky) = x - y := by
      rw [map_sub, hkx, hky, sub_sub_sub_cancel_right]
    have hpos := H (kx - ky) (by rw [hfk]; exact hxy) (by rw [hfk]; exact sub_ne_zero.mpr hne)
    have e3 : (kx - ky) 2 = g3 (x - a) - g3 (y - a) := by
      rw [← hkx, ← hky, hg3, hg3]; rfl
    have e4 : (kx - ky) 3 = g4 (x - a) - g4 (y - a) := by
      rw [← hkx, ← hky, hg4, hg4]; rfl
    rw [e3, e4] at hpos
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [(hhullP x hx).2.2, (hhullP y hy).2.2] at hpos
      simp at hpos
    · have hX := (hhullP x hx).2
      have hY := (hhullQ y hy).2
      rw [hX.2, hY.2] at hpos
      nlinarith [mul_nonneg hX.1 hY.1]
    · have hX := (hhullQ x hx).2
      have hY := (hhullP y hy).2
      rw [hX.2, hY.2] at hpos
      nlinarith [mul_nonneg hX.1 hY.1]
    · rw [(hhullQ x hx).2.2, (hhullQ y hy).2.2] at hpos
      simp at hpos
  -- the chart
  have hgraph_mem : ∀ (T : Wᗮ →L[ℝ] W) (v : E),
      v ∈ LinearMap.range (Wᗮ.subtypeL + W.subtypeL.comp T).toLinearMap ↔
        ∃ u : Wᗮ, (u : E) + ((T u : W) : E) = v := by
    intro T v
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
  have hWcoord : ∀ w : W, ∃ k : Fin 4 → ℝ, k 2 + k 3 = 0 ∧ f k = (w : E) :=
    fun w => (hWmem (w : E)).mp w.2
  apply chart_contractible m W hWdim
    (fun P => ∀ x ∈ convexHull ℝ ({a, b, c, p} : Set E) ∪ convexHull ℝ {a, b, c, q},
        ∀ y ∈ convexHull ℝ ({a, b, c, p} : Set E) ∪ convexHull ℝ {a, b, c, q},
          x - y ∈ P → x = y)
  · -- transversality to W
    intro P hP
    rw [eq_bot_iff]
    rintro v ⟨hvP, hvW⟩
    obtain ⟨k, hk, rfl⟩ := (hWmem v).mp hvW
    rw [Submodule.mem_bot]
    by_contra hv0
    have hpos := hsec_pos P hP k hvP hv0
    have h3 : k 3 = -(k 2) := by linarith
    rw [h3] at hpos
    nlinarith [sq_nonneg (k 2)]
  · -- convexity in the chart
    intro T₀ T₁ hQ₀ hQ₁ t ht0 ht1
    apply hsec_back
    intro k hkmem hk0
    obtain ⟨u, hu⟩ := (hgraph_mem _ _).mp hkmem
    obtain ⟨k₀, hk₀s, hk₀⟩ := hWcoord (T₀ u)
    obtain ⟨k₁, hk₁s, hk₁⟩ := hWcoord (T₁ u)
    have hTt : ((((1 - t) • T₀ + t • T₁) u : W) : E) =
        (1 - t) • ((T₀ u : W) : E) + t • ((T₁ u : W) : E) := rfl
    have hku : f (k - ((1 - t) • k₀ + t • k₁)) = (u : E) := by
      rw [map_sub, map_add, map_smul, map_smul, hk₀, hk₁, ← hTt, ← hu, add_sub_cancel_right]
    have hu0 : (u : E) ≠ 0 := by
      intro h
      have hu' : u = 0 := Subtype.ext h
      apply hk0
      rw [← hu, hu', map_zero]
      simp
    have hne : ∀ T : Wᗮ →L[ℝ] W, (u : E) + ((T u : W) : E) ≠ 0 := by
      intro T h
      have hmem : (u : E) ∈ W := by
        rw [eq_neg_of_add_eq_zero_left h]
        exact W.neg_mem (T u).2
      have hbot : (u : E) ∈ W ⊓ Wᗮ := ⟨hmem, u.2⟩
      rw [W.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
      exact hu0 hbot
    have hv₀ : f (k - ((1 - t) • k₀ + t • k₁) + k₀) = (u : E) + ((T₀ u : W) : E) := by
      rw [map_add, hku, hk₀]
    have hv₁ : f (k - ((1 - t) • k₀ + t • k₁) + k₁) = (u : E) + ((T₁ u : W) : E) := by
      rw [map_add, hku, hk₁]
    have hp₀ := hsec_pos _ hQ₀ _ ((hgraph_mem T₀ _).mpr ⟨u, hv₀.symm⟩) (by rw [hv₀]; exact hne T₀)
    have hp₁ := hsec_pos _ hQ₁ _ ((hgraph_mem T₁ _).mpr ⟨u, hv₁.symm⟩) (by rw [hv₁]; exact hne T₁)
    have hmix := sign_mix _ _ _ _ t hp₀ hp₁ (by
      change k 2 - ((1 - t) * k₀ 2 + t * k₁ 2) + k₀ 2 + (k 3 - ((1 - t) * k₀ 3 + t * k₁ 3) + k₀ 3) =
        k 2 - ((1 - t) * k₀ 2 + t * k₁ 2) + k₁ 2 + (k 3 - ((1 - t) * k₀ 3 + t * k₁ 3) + k₁ 3)
      linarith) ht0 ht1
    have e2 : k 2 = (1 - t) * (k 2 - ((1 - t) * k₀ 2 + t * k₁ 2) + k₀ 2) +
        t * (k 2 - ((1 - t) * k₀ 2 + t * k₁ 2) + k₁ 2) := by ring
    have e3 : k 3 = (1 - t) * (k 3 - ((1 - t) * k₀ 3 + t * k₁ 3) + k₀ 3) +
        t * (k 3 - ((1 - t) * k₀ 3 + t * k₁ 3) + k₁ 3) := by ring
    rw [e2, e3]
    exact hmix
  · -- a point of the chart: the plane whose trace on the span is the line of p + q - 2a
    obtain ⟨Tstar, hTstar⟩ : ∃ T : Wᗮ →L[ℝ] W, ∀ u : Wᗮ, ((T u : W) : E) =
        ((g3 (u : E) + g4 (u : E)) / 2) • W.starProjection (f ![0, 0, 1, 1]) := by
      refine ⟨ContinuousLinearMap.smulRight
        ((LinearMap.toContinuousLinearMap (((1 : ℝ) / 2) • (g3 + g4))).comp Wᗮ.subtypeL)
        (W.orthogonalProjectionOnto (f ![0, 0, 1, 1])), ?_⟩
      intro u
      change ((1 / 2 : ℝ) * (g3 (u : E) + g4 (u : E))) • W.starProjection (f ![0, 0, 1, 1]) = _
      congr 1
      ring
    refine ⟨Tstar, ?_⟩
    apply hsec_back
    intro k hkmem hk0
    obtain ⟨u, hu⟩ := (hgraph_mem _ _).mp hkmem
    obtain ⟨kT, hkTs, hkT⟩ := hWcoord (Tstar u)
    have hku : f (k - kT) = (u : E) := by
      rw [map_sub, hkT, ← hu, add_sub_cancel_right]
    have hL3 : g3 (u : E) = (k - kT) 2 := by rw [← hku, hg3]
    have hL4 : g4 (u : E) = (k - kT) 3 := by rw [← hku, hg4]
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = g3 (u : E) + g4 (u : E) := ⟨_, rfl⟩
    have hw : (u : E) - (L / 2) • f ![0, 0, 1, 1] ∈ W := by
      refine (hWmem _).mpr ⟨k - kT - (L / 2) • ![0, 0, 1, 1], ?_, ?_⟩
      · change (k - kT) 2 - (L / 2) * 1 + ((k - kT) 3 - (L / 2) * 1) = 0
        rw [hL, hL3, hL4]
        ring
      · rw [map_sub, map_smul, hku]
    have h1 : W.starProjection ((u : E) - (L / 2) • f ![0, 0, 1, 1]) =
        (u : E) - (L / 2) • f ![0, 0, 1, 1] := Submodule.starProjection_eq_self_iff.mpr hw
    rw [map_sub, map_smul, (Submodule.starProjection_apply_eq_zero_iff W).mpr u.2, zero_sub] at h1
    have hfk : f k = (L / 2) • f ![0, 0, 1, 1] := by
      rw [← hu, hTstar u, ← hL]
      have h2 : (L / 2) • W.starProjection (f ![0, 0, 1, 1]) =
          (L / 2) • f ![0, 0, 1, 1] - (u : E) := by
        calc (L / 2) • W.starProjection (f ![0, 0, 1, 1])
            = -(-((L / 2) • W.starProjection (f ![0, 0, 1, 1]))) := (neg_neg _).symm
          _ = -((u : E) - (L / 2) • f ![0, 0, 1, 1]) := by rw [h1]
          _ = (L / 2) • f ![0, 0, 1, 1] - (u : E) := by abel
      rw [h2]; abel
    have hk2 : k 2 = L / 2 := by
      rw [← hg3 k, hfk, map_smul, hg3]
      change (L / 2) * 1 = L / 2
      ring
    have hk3 : k 3 = L / 2 := by
      rw [← hg4 k, hfk, map_smul, hg4]
      change (L / 2) * 1 = L / 2
      ring
    have hL0 : L ≠ 0 := by
      intro h
      apply hk0
      rw [hfk, h, zero_div, zero_smul]
    rw [hk2, hk3]
    have := mul_self_pos.mpr hL0
    nlinarith

end OMA.TriangleStar

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro m K
  dsimp only
  intro hind hfin hsmall htri s hs hs3
  let : DecidableEq (EuclideanSpace ℝ (Fin m)) := Classical.decEq _
  obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs3
  obtain ⟨p, q, hpq, hLeq⟩ := Set.ncard_eq_two.mp (htri s hs hs3)
  have hp : {p} ∈ K.faces ∧ Disjoint s {p} ∧ s ∪ {p} ∈ K.faces := by
    have h : p ∈ ({p, q} : Set (EuclideanSpace ℝ (Fin m))) := by simp
    rw [← hLeq] at h
    exact h
  have hq : {q} ∈ K.faces ∧ Disjoint s {q} ∧ s ∪ {q} ∈ K.faces := by
    have h : q ∈ ({p, q} : Set (EuclideanSpace ℝ (Fin m))) := by simp
    rw [← hLeq] at h
    exact h
  have hLmem : ∀ z : EuclideanSpace ℝ (Fin m),
      ({z} ∈ K.faces ∧ Disjoint s {z} ∧ s ∪ {z} ∈ K.faces) → z = p ∨ z = q := by
    intro z hz
    have h : z ∈ ({p, q} : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [← hLeq]
      exact hz
    simpa using h
  have hps : p ∉ s := Finset.disjoint_singleton_right.mp hp.2.1
  have hqs : q ∉ s := Finset.disjoint_singleton_right.mp hq.2.1
  have has : a ∈ s := by rw [hs_eq]; simp
  have hbs : b ∈ s := by rw [hs_eq]; simp
  have hcs : c ∈ s := by rw [hs_eq]; simp
  have hsp_coe : ((s ∪ {p} : Finset (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m))) =
      {a, b, c, p} := by
    rw [hs_eq]
    ext z
    simp
  have hsq_coe : ((s ∪ {q} : Finset (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m))) =
      {a, b, c, q} := by
    rw [hs_eq]
    ext z
    simp
  -- the closed star is the union of the two tetrahedra
  have hSeq : (⋃ t ∈ {t | t ∈ K.faces ∧ s ∪ t ∈ K.faces},
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin m)))) =
      convexHull ℝ {a, b, c, p} ∪ convexHull ℝ {a, b, c, q} := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨t, ⟨ht, hst⟩, hxt⟩ := Set.mem_iUnion₂.mp hx
      by_cases hts : t ⊆ s
      · left
        rw [← hsp_coe]
        exact convexHull_mono (Finset.coe_subset.mpr (hts.trans Finset.subset_union_left)) hxt
      · obtain ⟨z, hzt, hzs⟩ := Finset.not_subset.mp hts
        have hsz_sub : s ∪ {z} ⊆ s ∪ t :=
          Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr hzt)
        have hcard : 4 ≤ (s ∪ {z}).card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hzs), hs3]
          simp
        have heq : s ∪ {z} = s ∪ t :=
          Finset.eq_of_subset_of_card_le hsz_sub ((hsmall _ hst).trans hcard)
        have hzlink : z = p ∨ z = q :=
          hLmem z ⟨K.down_closed hst
            (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hzt))
            (Finset.singleton_nonempty z), Finset.disjoint_singleton_right.mpr hzs, heq ▸ hst⟩
        have htsub : t ⊆ s ∪ {z} := heq ▸ Finset.subset_union_right
        rcases hzlink with hz | hz
        · left
          rw [hz] at htsub
          rw [← hsp_coe]
          exact convexHull_mono (Finset.coe_subset.mpr htsub) hxt
        · right
          rw [hz] at htsub
          rw [← hsq_coe]
          exact convexHull_mono (Finset.coe_subset.mpr htsub) hxt
    · rintro x (hx | hx)
      · rw [← hsp_coe] at hx
        exact Set.mem_iUnion₂.mpr ⟨s ∪ {p}, ⟨hp.2.2, by
          rw [← Finset.union_assoc, Finset.union_self]; exact hp.2.2⟩, hx⟩
      · rw [← hsq_coe] at hx
        exact Set.mem_iUnion₂.mpr ⟨s ∪ {q}, ⟨hq.2.2, by
          rw [← Finset.union_assoc, Finset.union_self]; exact hq.2.2⟩, hx⟩
  -- the five points are affinely independent
  have hvert : ∀ z ∈ s, z ∈ K.vertices := fun z hz =>
    K.down_closed hs (Finset.singleton_subset_iff.mpr hz) (Finset.singleton_nonempty z)
  have hap : a ≠ p := fun h => hps (h ▸ has)
  have haq : a ≠ q := fun h => hqs (h ▸ has)
  have hbp : b ≠ p := fun h => hps (h ▸ hbs)
  have hbq : b ≠ q := fun h => hqs (h ▸ hbs)
  have hcp : c ≠ p := fun h => hps (h ▸ hcs)
  have hcq : c ≠ q := fun h => hqs (h ▸ hcs)
  have hemb : Function.Injective (![⟨a, hvert a has⟩, ⟨b, hvert b hbs⟩, ⟨c, hvert c hcs⟩,
      ⟨p, hp.1⟩, ⟨q, hq.1⟩] : Fin 5 → K.vertices) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso
         have h := congrArg Subtype.val hij
         first
           | exact hab h | exact hab h.symm | exact hac h | exact hac h.symm
           | exact hbc h | exact hbc h.symm | exact hap h | exact hap h.symm
           | exact haq h | exact haq h.symm | exact hbp h | exact hbp h.symm
           | exact hbq h | exact hbq h.symm | exact hcp h | exact hcp h.symm
           | exact hcq h | exact hcq h.symm | exact hpq h | exact hpq h.symm)
  have hI := hind.comp_embedding ⟨_, hemb⟩
  have hinj : ∀ k : Fin 4 → ℝ,
      k 0 • (b - a) + k 1 • (c - a) + k 2 • (p - a) + k 3 • (q - a) = 0 → k = 0 := by
    intro k hk
    have h5 := affineIndependent_iff.mp hI Finset.univ
      ![-(k 0 + k 1 + k 2 + k 3), k 0, k 1, k 2, k 3]
      (by
        rw [Fin.sum_univ_five]
        change -(k 0 + k 1 + k 2 + k 3) + k 0 + k 1 + k 2 + k 3 = 0
        ring)
      (by
        rw [Fin.sum_univ_five]
        change (-(k 0 + k 1 + k 2 + k 3)) • a + k 0 • b + k 1 • c + k 2 • p + k 3 • q = 0
        rw [← hk]
        module)
    funext i
    fin_cases i
    · exact h5 1 (Finset.mem_univ _)
    · exact h5 2 (Finset.mem_univ _)
    · exact h5 3 (Finset.mem_univ _)
    · exact h5 4 (Finset.mem_univ _)
  exact OMA.TriangleStar.bipyramid_contractible m a b c p q hinj _ hSeq

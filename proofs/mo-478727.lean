import OMAStatements.S_mo_478727
import Mathlib
open OMA.S_mo_478727
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_478727.main := by
  intro H _ _ _ V hd A B hab hesa
  have hba (u v : V) : ⟪(B u : H), (v : H)⟫_ℂ = ⟪(u : H), (A v : H)⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (hab v u).symm
  have hc : IsClosed (AdjGraph V B) := by
    change IsClosed {p : H × H | ∀ u : V, _}
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    apply isClosed_eq <;> fun_prop
  have hsub : closure (Graph V A) ⊆ AdjGraph V B := by
    apply closure_minimal _ hc
    rintro _ ⟨u,rfl⟩
    exact fun v => hba v u
  apply Set.Subset.antisymm hsub
  let G : Submodule ℂ (WithLp 2 (H × H)) := LinearMap.range ((WithLp.linearEquiv 2 ℂ (H × H)).symm.toLinearMap.comp (V.subtype.prod (V.subtype.comp A)))
  intro p hp
  let q := (WithLp.equiv 2 (H × H)).symm p
  let K := G.topologicalClosure
  let z := K.starProjection q
  have hz : z ∈ K := K.starProjection_apply_mem q
  have hmap : Continuous (WithLp.ofLp : WithLp 2 (H × H) → H × H) := by fun_prop
  have hm {w : WithLp 2 (H × H)} (hw : w ∈ K) : w.ofLp ∈ closure (Graph V A) := by
    apply map_mem_closure hmap hw
    rintro _ ⟨u,rfl⟩
    exact ⟨u,rfl⟩
  have hz' := hsub (hm hz)
  have hor := K.sub_starProjection_mem_orthogonal q
  let r := q - z
  have hr (u : V) : ⟪(u : H), r.ofLp.1⟫_ℂ + ⟪(A u : H), r.ofLp.2⟫_ℂ = 0 := by
    have hh := hor _ (G.le_topologicalClosure (show WithLp.toLp 2 ((u : H), (A u : H)) ∈ G from ⟨u,rfl⟩))
    exact hh
  have hmax (u : V) : ⟪(B u : H), r.ofLp.1⟫_ℂ = ⟪(u : H), r.ofLp.2⟫_ℂ := by
    change ⟪_, p.1 - z.ofLp.1⟫_ℂ = ⟪_, p.2 - z.ofLp.2⟫_ℂ
    rw [inner_sub_right, inner_sub_right, hp u, hz' u]
  have hneg : (r.ofLp.1, -r.ofLp.1) ∈ AdjGraph V (B.comp A) := by
    intro u
    simp only [LinearMap.comp_apply, inner_neg_right]
    rw [hmax]
    linear_combination hr u
  have hnorm (x : H) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((Complex.ofReal ‖x‖)^2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hpos : closure (Graph V (B.comp A)) ⊆ {t : H × H | 0 ≤ (⟪t.1,t.2⟫_ℂ).re} := by
    apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
    rintro _ ⟨u,rfl⟩
    change 0 ≤ (⟪(u : H), (B (A u) : H)⟫_ℂ).re
    rw [← hab, hnorm]
    positivity
  rw [← hesa] at hneg
  have hn := hpos hneg
  change 0 ≤ (⟪r.ofLp.1,-r.ofLp.1⟫_ℂ).re at hn
  rw [inner_neg_right, Complex.neg_re, neg_nonneg, hnorm] at hn
  have hzero : r.ofLp.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
  have hsec : r.ofLp.2 = 0 := by
    have hall : closure (V : Set H) ⊆ {u : H | ⟪u,r.ofLp.2⟫_ℂ = 0} := by
      apply closure_minimal _ (isClosed_eq (by fun_prop) continuous_const)
      intro v hv
      change ⟪((⟨v,hv⟩ : V) : H),r.ofLp.2⟫_ℂ = 0
      rw [← hmax, hzero, inner_zero_right]
    exact inner_self_eq_zero.mp (hall (hd _))
  have he : q = z := sub_eq_zero.mp (show r = 0 from (WithLp.equiv 2 (H × H)).injective (Prod.ext hzero hsec))
  have hq : q.ofLp = p := (WithLp.equiv 2 (H × H)).apply_symm_apply p
  rw [← hq, he]
  exact hm hz

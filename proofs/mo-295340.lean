import OMAStatements.S_mo_295340
import Mathlib

namespace OMA.P_mo_295340

open OMA.S_mo_295340

variable {V W : Type*} {G : Digraph V} {H : Digraph W}

private def liftIso (e : G.Adj ≃r H.Adj) : (subdivide G).Adj ≃r (subdivide H).Adj := by
  let onArcs : Arc G ≃ Arc H :=
    (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv (fun _ => e.map_rel_iff.symm)
  refine ⟨e.toEquiv.sumCongr onArcs, ?_⟩
  intro x y
  cases x <;> cases y
  · rfl
  · exact e.toEquiv.apply_eq_iff_eq
  · exact e.toEquiv.apply_eq_iff_eq
  · rfl

private def sourceVertex : V ⊕ Arc G → V
  | .inl v => v
  | .inr a => a.val.1

private def targetVertex : V ⊕ Arc G → V
  | .inl v => v
  | .inr a => a.val.2

-- Either projection sends a two-step directed walk to an arc of the original graph.
private theorem contractTwoSteps {x y z : V ⊕ Arc G}
    (hxy : (subdivide G).Adj x y) (hyz : (subdivide G).Adj y z) :
    G.Adj (sourceVertex x) (sourceVertex z) ∧ G.Adj (targetVertex x) (targetVertex z) := by
  rcases x with v | a <;> rcases y with w | b <;> rcases z with t | c <;>
    simp only [subdivide, sourceVertex, targetVertex] at hxy hyz ⊢
  · have h : G.Adj v t := by simpa only [← hxy, hyz] using b.property
    exact ⟨h, h⟩
  · exact ⟨by simpa only [hxy, hyz] using a.property,
      by simpa only [← hyz, ← hxy] using c.property⟩

private theorem transportArc (e : (subdivide G).Adj ≃r (subdivide H).Adj)
    {v w : V} (h : G.Adj v w) :
    H.Adj (sourceVertex (e (.inl v))) (sourceVertex (e (.inl w))) ∧
      H.Adj (targetVertex (e (.inl v))) (targetVertex (e (.inl w))) := by
  let a : Arc G := ⟨(v, w), h⟩
  have hv : (subdivide G).Adj (.inl v) (.inr a) := rfl
  have hw : (subdivide G).Adj (.inr a) (.inl w) := rfl
  exact contractTwoSteps (e.map_rel_iff.mpr hv) (e.map_rel_iff.mpr hw)

-- When e sends an original vertex to a subdivision vertex, move to the source of
-- that arc. In the inverse construction one moves to the target instead.
private theorem target_source_inverse
    (e : (subdivide G).Adj ≃r (subdivide H).Adj) (v : V) :
    targetVertex (e.symm (.inl (sourceVertex (e (.inl v))))) = v := by
  cases hv : e (.inl v) with
  | inl w =>
    have he : e.symm (.inl w) = .inl v := (e.symm_apply_eq).mpr hv.symm
    simp [he, sourceVertex, targetVertex]
  | inr a =>
    have ha : (subdivide H).Adj (.inl a.val.1) (.inr a) := rfl
    have hp := e.symm.map_rel_iff.mpr ha
    rw [← hv, e.symm_apply_apply] at hp
    change (subdivide G).Adj (e.symm (.inl a.val.1)) (.inl v) at hp
    change targetVertex (e.symm (.inl a.val.1)) = v
    generalize e.symm (.inl a.val.1) = predecessor at hp ⊢
    cases predecessor with
    | inl _ => exact False.elim hp
    | inr _ => exact hp

private theorem source_target_inverse
    (e : (subdivide G).Adj ≃r (subdivide H).Adj) (w : W) :
    sourceVertex (e (.inl (targetVertex (e.symm (.inl w))))) = w := by
  cases hw : e.symm (.inl w) with
  | inl v =>
    have he : e (.inl v) = .inl w := by rw [← hw, e.apply_symm_apply]
    simp [he, sourceVertex, targetVertex]
  | inr a =>
    have ha : (subdivide G).Adj (.inr a) (.inl a.val.2) := rfl
    have hp := e.map_rel_iff.mpr ha
    rw [← hw, e.apply_symm_apply] at hp
    change (subdivide H).Adj (.inl w) (e (.inl a.val.2)) at hp
    change sourceVertex (e (.inl a.val.2)) = w
    generalize e (.inl a.val.2) = successor at hp ⊢
    cases successor with
    | inl _ => exact False.elim hp
    | inr b =>
      change w = b.val.1 at hp
      exact hp.symm

private def lowerIso (e : (subdivide G).Adj ≃r (subdivide H).Adj) : G.Adj ≃r H.Adj := by
  refine ⟨⟨fun v => sourceVertex (e (.inl v)), fun w => targetVertex (e.symm (.inl w)),
    target_source_inverse e, source_target_inverse e⟩, ?_⟩
  intro v w
  change H.Adj (sourceVertex (e (.inl v))) (sourceVertex (e (.inl w))) ↔ G.Adj v w
  constructor
  · intro h
    simpa only [target_source_inverse] using (transportArc e.symm h).2
  · intro h
    exact (transportArc e h).1

end OMA.P_mo_295340

theorem OMA.solution : type_of% @OMA.S_mo_295340.main := by
  intro V W _ _ G H
  constructor
  · rintro ⟨e⟩
    exact ⟨OMA.P_mo_295340.liftIso e⟩
  · rintro ⟨e⟩
    exact ⟨OMA.P_mo_295340.lowerIso e⟩

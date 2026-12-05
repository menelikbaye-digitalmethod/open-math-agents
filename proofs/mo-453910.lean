import OMAStatements.S_mo_453910
import Mathlib
open CategoryTheory OMA.S_mo_453910
 theorem OMA.solution : type_of% @OMA.S_mo_453910.main := by
  intro U T X Y _ _ _ _ p P q Q f F g G ap aq af ag e hl hr y
  have := hl (G.obj y)
  have := hr (Q.obj y)
  let a : f.obj (P.obj (G.obj y)) ⟶ Q.obj y := inv (exL ap aq e (G.obj y)) ≫ Q.map (ag.counit.app y)
  let k := (af.homEquiv (P.obj (G.obj y)) (Q.obj y)) a
  change k = _
  apply (ap.homEquiv (G.obj y) (F.obj (Q.obj y))).injective
  rw [Equiv.apply_symm_apply]
  apply (cancel_mono (exR af ag e (Q.obj y))).mp
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  apply (ag.homEquiv (G.obj y) (q.obj (Q.obj y))).symm.injective
  rw [exR, ← ag.homEquiv_naturality_left, Equiv.symm_apply_apply]
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  have hn := e.hom.naturality k
  change g.map (p.map k) ≫ e.hom.app (F.obj (Q.obj y)) = e.hom.app (P.obj (G.obj y)) ≫ q.map (f.map k) at hn
  rw [reassoc_of% hn, ← Functor.map_comp]
  have hk : f.map k ≫ af.counit.app (Q.obj y) = a :=
    (af.homEquiv (P.obj (G.obj y)) (Q.obj y)).symm_apply_apply a
  rw [hk, ← Category.assoc]
  have he : (aq.homEquiv (g.obj (G.obj y)) (f.obj (P.obj (G.obj y)))) (exL ap aq e (G.obj y)) = g.map (ap.unit.app (G.obj y)) ≫ e.hom.app (P.obj (G.obj y)) := Equiv.apply_symm_apply _ _
  rw [← he, ← aq.homEquiv_naturality_right]
  dsimp [a]
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]
  exact (aq.unit.naturality (ag.counit.app y)).symm.trans (ag.counit.naturality (aq.unit.app y)).symm

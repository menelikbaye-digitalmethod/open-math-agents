import OMAStatements.S_mo_371829
import Mathlib
namespace OMA.S_mo_371829
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
private noncomputable def pr (p : Fin n × Fin n) : Mat n E →L[ℂ] E := ContinuousLinearMap.proj p
private noncomputable def inc (p : Fin n × Fin n) : E →L[ℂ] Mat n E := ContinuousLinearMap.single ℂ (fun _ => E) p
private noncomputable def back (x : Mat n (B E)) : B (Mat n E) := ∑ p, (x p).comp ((ContinuousLinearMap.compL ℂ E (Mat n E) ℂ).flip (inc p))
private theorem ent_apply (p : Fin n × Fin n) (x : B (Mat n E)) (f : D E) : entry p x f = x (f.comp (pr p)) := rfl
private theorem back_apply (x : Mat n (B E)) (f : D (Mat n E)) : back x f = ∑ p, x p (f.comp (inc p)) := by simp [back, ContinuousLinearMap.sum_apply, ContinuousLinearMap.compL_apply]
private theorem ent_ev (a : Mat n E) (p) : entry p (ev a) = ev (a p) := by ext f; rfl
private noncomputable def iso : B (Mat n E) ≃ₗ[ℂ] Mat n (B E) where
  toFun x p := entry p x
  invFun := back
  left_inv x := by
    ext f
    rw [back_apply]
    simp only [ent_apply, ← ContinuousLinearMap.comp_assoc, ← map_sum]
    congr 1
    ext a
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, ← map_sum]
    congr 1
    ext q
    simp [inc, pr, Pi.single_apply]
  right_inv x := by
    funext q
    ext f
    rw [ent_apply, back_apply, Finset.sum_eq_single q]
    · congr 1
      ext a
      simp [inc, pr]
    · intro p _ h
      have hz : (f.comp (pr q)).comp (inc p) = 0 := by ext a; simp [inc, pr, Pi.single_apply, h, Ne.symm h]
      simp [hz]
    · simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem normal_eq {F G : B E → ℂ} (a : ∃ f : D E, ∀ u, F u = u f) (b : ∃ f : D E, ∀ u, G u = u f) (h : ∀ x, F (ev x) = G (ev x)) (u) : F u = G u := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  have e : f = g := by ext x; exact (hf _).symm.trans ((h x).trans (hg _))
  rw [hf,hg,e]
end OMA.S_mo_371829
open OMA.S_mo_371829
theorem OMA.solution : type_of% @OMA.S_mo_371829.main := by
  intro A _ n _ K L hK hL
  let e := iso (E := A) (n := n)
  have h (u v : B (Mat n A)) (p : Fin n × Fin n) : e (L u v) p = ∑ k, K (e u (k,p.1)) (e v (k,p.2)) := by
    ext f
    change entry p (L u v) f = _
    rw [ent_apply, ContinuousLinearMap.sum_apply]
    change L u v (f.comp (pr p)) = ∑ k, K (entry (k,p.1) u) (entry (k,p.2) v) f
    have rightExt (x : B (Mat n A)) (hb : ∀ b, L x (ev b) (f.comp (pr p)) = ∑ k, K (entry (k,p.1) x) (entry (k,p.2) (ev b)) f) : L x v (f.comp (pr p)) = ∑ k, K (entry (k,p.1) x) (entry (k,p.2) v) f := by
      apply normal_eq (hL.right x _) _ hb
      choose g hg using fun k : Fin n => hK.right (entry (k,p.1) x) f
      refine ⟨∑ k, (g k).comp (pr (k,p.2)), fun z => ?_⟩
      simp only [hg, ent_apply, map_sum]
    apply rightExt
    intro b
    apply star_injective
    apply normal_eq (F := fun z => star (L z (ev b) (f.comp (pr p)))) (G := fun z => star (∑ k, K (entry (k,p.1) z) (entry (k,p.2) (ev b)) f))
    · obtain ⟨g,hg⟩ := hL.left (ev b) (f.comp (pr p))
      exact ⟨g, fun z => by simp [hg]⟩
    · choose g hg using fun k : Fin n => hK.left (entry (k,p.2) (ev b)) f
      refine ⟨∑ k, (g k).comp (pr (k,p.1)), fun z => ?_⟩
      simp only [hg, star_sum, star_star, ent_apply, map_sum]
    · intro a
      simp only [hL.agrees, ent_ev, hK.agrees]
      congr 1
      change f (∑ k, star (a (k,p.1)) * b (k,p.2)) = ∑ k, f (star (a (k,p.1)) * b (k,p.2))
      rw [map_sum]
  refine ⟨e, fun _ _ => rfl, h, ?_⟩
  intro u
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨e v, h v v⟩
  · rintro ⟨y,hy⟩
    refine ⟨e.symm y, e.injective (funext fun p => ?_)⟩
    rw [h, e.apply_symm_apply]
    exact hy p

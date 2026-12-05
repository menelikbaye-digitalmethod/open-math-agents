import OMAStatements.S_mo_355528
import Mathlib
open OMA.S_mo_355528
private theorem reflC {T K : Type*} [Group T] [AddCommGroup K] (v : T → T → K) : Cohom v v := ⟨0, by simp⟩
private theorem transC {T K : Type*} [Group T] [AddCommGroup K] {a b c : T → T → K} (h : Cohom a b) (k : Cohom b c) : Cohom a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨fun x => u x + v x, fun x y => ?_⟩
  rw [hu,hv]
  simp only [sub_eq_add_neg, neg_add_rev]
  ac_rfl
private theorem mapC {T : Type*} [Group T] {a b : T → T → L} (h : Cohom a b) (f : L →+ ℤ) : Cohom (push f a) (push f b) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨fun x => f (u x), fun x y => by simp [push, hu, map_sub]⟩
private theorem pairC {T : Type*} [Group T] {a b : T → T → L} (h : Cohom (fun x y => (a x y).1) (fun x y => (b x y).1)) (k : Cohom (fun x y => (a x y).2) (fun x y => (b x y).2)) : Cohom a b := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨fun x => (u x,v x),fun x y => Prod.ext (hu x y) (hv x y)⟩
private theorem inverseC {T : Type*} [Group T] {a b : T → T → L} (f g : L →+ L) (h : Cohom a (push f b)) (k : Cohom b (push g a)) (ha : Coc a) (un : ∀ v : T → T → ℤ, Coc v → ∃! p : L →+ ℤ, Cohom v (push p a)) : Function.LeftInverse f g := by
  have aux (p : L →+ ℤ) : (p.comp f).comp g = p := by
    have hp : Coc (push p a) := fun x y z => by simpa [push] using congrArg p (ha x y z)
    apply (un _ hp).unique _ (reflC _)
    exact transC (mapC h p) (mapC k (p.comp f))
  intro x
  exact Prod.ext (DFunLike.congr_fun (aux (AddMonoidHom.fst ℤ ℤ)) x) (DFunLike.congr_fun (aux (AddMonoidHom.snd ℤ ℤ)) x)

theorem OMA.solution : type_of% @OMA.S_mo_355528.main := by
  intro T _ φ Eu A hc he ha U B
  let V := fun x y => (Eu x y,A x y)
  have cv : Coc V := fun x y z => Prod.ext (he x y z) (ha x y z)
  obtain ⟨f,hf,_⟩ := U Eu he
  obtain ⟨g,hg,_⟩ := U A ha
  let F := f.prod g
  have hF : Cohom V (push F φ) := pairC hf hg
  let p := AddMonoidHom.fst ℤ ℤ
  let q := AddMonoidHom.snd ℤ ℤ
  obtain ⟨r,hr,_⟩ := B (push p φ) (fun x y z => congrArg Prod.fst (hc x y z))
  obtain ⟨s,hs,_⟩ := B (push q φ) (fun x y z => congrArg Prod.snd (hc x y z))
  let R := r.prod s
  have hR : Cohom φ (push R V) := pairC hr hs
  exact ⟨{ toFun := F, invFun := R, left_inv := inverseC R F hR hF hc U, right_inv := inverseC F R hF hR cv B, map_add' := F.map_add }, hF⟩

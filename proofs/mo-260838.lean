import OMAStatements.S_mo_260838
import Mathlib
open CategoryTheory OMA.S_mo_260838
private theorem invert {A : Type*} [Category A] {X Y : A} (f : X ⟶ Y)
 (hs : Function.Surjective (fun k : Y ⟶ X => f ≫ k))
 (hi : Function.Injective (fun k : Y ⟶ Y => f ≫ k)) : IsIso f := by
 obtain ⟨g,h⟩ := hs (𝟙 X)
 change f ≫ g = _ at h
 exact ⟨g,h,hi (by simp [← Category.assoc,h])⟩
theorem OMA.solution : type_of% @OMA.S_mo_260838.main := by
 intro M inst C h
 refine ⟨fun T ht X Y f hf => hf T ht, ?_, ?_, ?_, ?_⟩
 · intro A B e ha X Y f hf
   obtain ⟨inj,sur⟩ := ha X Y f hf
   constructor
   · intro g k he
     change f ≫ g = f ≫ k at he
     have eq : g ≫ e.inv = k ≫ e.inv := inj (by simp [← Category.assoc,he])
     simpa using congrArg (fun t => t ≫ e.hom) eq
   · intro g
     obtain ⟨k,hk⟩ := sur (g ≫ e.inv)
     change f ≫ k = _ at hk
     refine ⟨k ≫ e.hom, ?_⟩
     change f ≫ (k ≫ e.hom) = g
     rw [← Category.assoc, hk]
     simp
 · intro X
   obtain ⟨Y,f,hy,hf⟩ := h X
   exact ⟨Y,f,hy,fun T ht => ht X Y f hf⟩
 · intro D rd hd inc X hx
   obtain ⟨Y,f,hy,hf⟩ := hd X
   haveI := invert f (hx X Y f (fun T ht => hf T (inc T ht))).2 (hf Y hy).1
   exact rd (asIso f).symm hy
 · rintro ⟨X,Y,f,hf,hn⟩
   by_contra! hall
   exact hn (invert f (hall X X Y f hf).2 (hall Y X Y f hf).1)

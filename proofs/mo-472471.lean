import OMAStatements.S_mo_472471
import Mathlib
open CategoryTheory OMA.S_mo_472471
universe u v
variable {C : Type u} [Category.{v} C]
private theorem post_assoc (A : Indexed C) {X Y Z W : C}
    {k : X ⟶ Y} {l : Y ⟶ Z} {h : Z ⟶ W} {g : Y ⟶ W} {f : X ⟶ W}
    (d : l ≫ h = g) (e : k ≫ g = f) {a b c t}
    (r : A.Hom k a b) (s : A.Hom l b c) (q : A.Hom h c t) :
    A.post (show (k ≫ l) ≫ h = f by rw [Category.assoc, d, e]) q (A.comp r s) =
      A.post e (A.post d q s) r := by
  subst g
  subst f
  exact A.assoc r s q
private theorem map_post {A B : Indexed C} (G : OverFunctor A B) {X Y Z : C}
    {k : X ⟶ Y} {g : Y ⟶ Z} {f : X ⟶ Z} (e : k ≫ g = f) {a b c}
    (s : A.Hom k a b) (r : A.Hom g b c) :
    G.map (A.post e r s) = B.post e (G.map r) (G.map s) := by
  subst f
  exact G.composition s r
private theorem cart_post (A : Indexed C) {X Y Z : C}
    {k : X ⟶ Y} {g : Y ⟶ Z} {f : X ⟶ Z} (e : k ≫ g = f) {b c}
    (r : A.Hom g b c) (hr : A.Cart r) (a : A.Obj X) :
    Function.Bijective (A.post e r (a := a)) := by
  subst f
  exact hr k a
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_472471.main := by
  classical
  intro C inst J A B G hA hB hEA hEB hff hlocal
  have hall : ∀ {X Y} (f : X ⟶ Y) (a : A.Obj X) (b : A.Obj Y),
      Function.Bijective (G.map (f := f) (a := a) (b := b)) := by
    intro X Y f a b
    obtain ⟨c, r, hr⟩ := hA.1 f b
    have h₁ := cart_post A (Category.id_comp f) r hr a
    have h₂ := cart_post B (Category.id_comp f) (G.map r) (hB.2 (G.map r)) (G.obj a)
    constructor
    · intro p q hpq
      obtain ⟨p', rfl⟩ := h₁.2 p
      obtain ⟨q', rfl⟩ := h₁.2 q
      rw [map_post, map_post] at hpq
      exact congrArg (A.post (Category.id_comp f) r) ((hff a c).1 (h₂.1 hpq))
    · intro q
      obtain ⟨q', hq⟩ := h₂.2 q
      obtain ⟨p', hp⟩ := (hff a c).2 q'
      exact ⟨A.post (Category.id_comp f) r p', by rw [map_post, hp]; exact hq⟩
  refine ⟨hall, ?_⟩
  intro X x
  obtain ⟨S, hS, H⟩ := hlocal x
  let a : ∀ {Y} (f : Y ⟶ X), S f → A.Obj Y := fun f hf => Classical.choose (H f hf)
  let r : ∀ {Y} (f : Y ⟶ X) (hf : S f), B.Hom f (G.obj (a f hf)) x :=
    fun f hf => Classical.choice (Classical.choose_spec (H f hf))
  have lift : ∀ {Y Z} {f : Y ⟶ X} {g : Z ⟶ X} (hf : S f) (hg : S g)
      (k : Y ⟶ Z) (e : k ≫ g = f),
      ∃ m : A.Hom k (a f hf) (a g hg), B.post e (r g hg) (G.map m) = r f hf := by
    intro Y Z f g hf hg k e
    obtain ⟨q, hq⟩ := (cart_post B e (r g hg) (hB.2 (r g hg)) (G.obj (a f hf))).2 (r f hf)
    obtain ⟨m, hm⟩ := (hall k (a f hf) (a g hg)).2 q
    exact ⟨m, by rw [hm]; exact hq⟩
  let m := fun {Y Z} {f : Y ⟶ X} {g : Z ⟶ X} (hf : S f) (hg : S g)
      (k : Y ⟶ Z) (e : k ≫ g = f) => Classical.choose (lift hf hg k e)
  have hm : ∀ {Y Z} {f : Y ⟶ X} {g : Z ⟶ X} (hf : S f) (hg : S g)
      (k : Y ⟶ Z) (e : k ≫ g = f), B.post e (r g hg) (G.map (m hf hg k e)) = r f hf :=
    fun hf hg k e => Classical.choose_spec (lift hf hg k e)
  let D : Datum A S := {
    obj := a
    map := m
    identity := by
      intro Y f hf
      apply (hall (𝟙 Y) (a f hf) (a f hf)).1
      apply (cart_post B (Category.id_comp f) (r f hf) (hB.2 (r f hf)) (G.obj (a f hf))).1
      rw [hm hf hf (𝟙 Y) (Category.id_comp f), G.identity]
      exact (B.id_comp (r f hf)).symm
    composition := by
      intro Y Z W f g h hf hg hh k l e d
      have eq : (k ≫ l) ≫ h = f := by rw [Category.assoc, d, e]
      apply (hall (k ≫ l) (a f hf) (a h hh)).1
      apply (cart_post B eq (r h hh) (hB.2 (r h hh)) (G.obj (a f hf))).1
      rw [hm hf hh (k ≫ l) eq, G.composition, post_assoc B d e, hm hg hh l d, hm hf hg k e] }
  obtain ⟨b, ⟨t⟩⟩ := (hEA S hS D).1
  let E : Datum B S := {
    obj := fun f hf => G.obj (D.obj f hf)
    map := fun hf hg k e => G.map (D.map hf hg k e)
    identity := fun hf => by rw [D.identity hf, G.identity]
    composition := fun hf hg hh k l e d => by rw [D.composition hf hg hh k l e d, G.composition] }
  let s : Cone E (G.obj b) := {
    leg := fun f hf => G.map (t.leg f hf)
    nat := fun hf hg k e => (map_post G e _ _).symm.trans (congrArg G.map (t.nat hf hg k e)) }
  let q : Cone E x := {leg := r, nat := hm}
  exact ⟨b, ⟨((hEB S hS E).2 s q).exists.choose⟩⟩

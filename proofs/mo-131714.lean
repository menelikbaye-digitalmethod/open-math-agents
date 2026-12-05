import OMAStatements.S_mo_131714
import Mathlib
open CategoryTheory OMA.S_mo_131714
universe u
variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D] {F : C ⥤ Type u}
private lemma mh {A : Type u} [SmallCategory A] {H I : A ⥤ D} (e : H = I) {a b c d : A} {f : a ⟶ b} {g : c ⟶ d} (ha : a = c) (hb : b = d) (hf : HEq f g) : HEq (H.map f) (I.map g) := by subst I; subst c; subst d; cases eq_of_heq hf; rfl
private lemma uh {c : C} {a b d e : Under c} {f : a ⟶ b} {g : d ⟶ e} (ha : a = d) (hb : b = e) (hf : HEq f.right g.right) : HEq f g := by subst d; subst e; apply heq_of_eq; ext; exact eq_of_heq hf
private lemma eh {a b d e : F.Elements} {f : a ⟶ b} {g : d ⟶ e} (ha : a = d) (hb : b = e) (hf : HEq f.1 g.1) : HEq f g := by subst d; subst e; exact heq_of_eq (Subtype.ext (eq_of_heq hf))
private def edge {a b : C} (f : a ⟶ b) : Under.mk (𝟙 a) ⟶ Under.mk f := Under.homMk f
private lemma compH {A : Type u} [SmallCategory A] {a b c a' b' c' : A} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (h : a=a') (i : b=b') (j : c=c') (p : HEq f f') (q : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by subst a'; subst b'; subst c'; cases eq_of_heq p; cases eq_of_heq q; rfl
private lemma castH {a b c : D} (z : a ⟶ b) (h : b=c) : HEq (z ≫ eqToHom h) z := by subst c; simp
private lemma depH {V : F.Elements → D} (M : ∀ {a b : F.Elements}, (a ⟶ b) → (V a ⟶ V b)) {a b d e : F.Elements} {f : a ⟶ b} {g : d ⟶ e} (ha : a=d) (hb : b=e) (hf : HEq f.1 g.1) : HEq (M f) (M g) := by have h := eh ha hb hf; subst d; subst e; cases eq_of_heq h; rfl
theorem OMA.solution : type_of% @OMA.S_mo_131714.main := by
  intro C _ F D _ T nat
  let V (a : F.Elements) := (T a.1 a.2).obj (Under.mk (𝟙 a.1))
  have obj (c) (x : F.obj c) (a : Under c) : V ((insert F x).obj a) = (T c x).obj a := by
    change (T _ (F.map a.hom x)).obj _ = _
    rw [nat]; apply congrArg (T c x).obj; change Under.mk (a.hom ≫ 𝟙 _) = Under.mk a.hom; rw [Category.comp_id]
  have dest {a b : F.Elements} (f : a ⟶ b) : (insert F a.2).obj (Under.mk f.1) = b := Sigma.ext rfl (heq_of_eq f.2)
  have target {a b : F.Elements} (f : a ⟶ b) : (T _ a.2).obj (Under.mk f.1) = V b := (obj _ _ _).symm.trans (congrArg V (dest f))
  let M {a b : F.Elements} (f : a ⟶ b) : V a ⟶ V b := (T a.1 a.2).map (edge f.1) ≫ eqToHom (target f)
  have raw {a b : F.Elements} (f : a ⟶ b) : HEq (M f) ((T a.1 a.2).map (edge f.1)) := castH _ _
  have localMap (c) (x : F.obj c) {a b : Under c} (f : a ⟶ b) : HEq (M ((insert F x).map f)) ((T c x).map f) := by
    apply (raw _).trans
    change HEq ((T _ (F.map a.hom x)).map (edge f.right)) _
    have h := mh (nat a.hom x) (f := edge f.right) (g := edge f.right) rfl rfl HEq.rfl
    apply h.trans
    have ha : (Under.map a.hom).obj (Under.mk (𝟙 a.right)) = a := by change Under.mk (a.hom ≫ 𝟙 _) = Under.mk a.hom; rw [Category.comp_id]
    have hb : (Under.map a.hom).obj (Under.mk f.right) = b := by change Under.mk (a.hom ≫ f.right) = Under.mk b.hom; rw [Under.w f]
    exact mh (H := T c x) rfl ha hb (uh ha hb HEq.rfl)
  let H : F.Elements ⥤ D := { obj := V, map := M, map_id := by
                                intro a; apply eq_of_heq; apply (raw _).trans
                                have h : edge (𝟙 a.1) = 𝟙 _ := by ext; rfl
                                exact heq_of_eq ((congrArg (T _ a.2).map h).trans ((T _ a.2).map_id _))
                              map_comp := by
                                intro a b c f g
                                let k : Under.mk f.1 ⟶ Under.mk (f.1 ≫ g.1) := Under.homMk g.1
                                have e : edge (f.1 ≫ g.1) = edge f.1 ≫ k := by ext; rfl
                                have hg := depH (V := V) (@M) (f := (insert F a.2).map k) (g := g) (dest f) (dest (f ≫ g)) HEq.rfl
                                apply eq_of_heq; apply (raw _).trans
                                apply (heq_of_eq ((congrArg (T _ a.2).map e).trans ((T _ a.2).map_comp _ _))).trans
                                exact compH rfl (target f) (target (f ≫ g)) (raw f).symm ((localMap _ _ k).symm.trans hg) }
  refine ⟨H, (fun c x => Functor.hext (obj c x) (fun _ _ f => localMap c x f)), ?_⟩
  intro I hi
  have hi' (a : F.Elements) : (insert F a.2).obj (Under.mk (𝟙 a.1)) = a := dest (𝟙 a)
  apply Functor.hext
  · intro a; exact (congrArg I.obj (hi' a).symm).trans (CategoryTheory.Functor.congr_obj (hi a.1 a.2) _)
  · intro a b f; apply HEq.trans _ (raw f).symm
    have h := mh (hi a.1 a.2) (f := edge f.1) (g := edge f.1) rfl rfl HEq.rfl
    apply HEq.trans _ h; exact mh (H := I) rfl (hi' a).symm (dest f).symm (eh (hi' a).symm (dest f).symm HEq.rfl)

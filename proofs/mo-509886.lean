import OMAStatements.S_mo_509886
import Mathlib

namespace OMASol509886
open CategoryTheory CategoryTheory.Limits

theorem main_proof (C : Type u) [Category.{v} C] [Finite C] (rank : C → ℕ)
    (hr : ∀ ⦃X Y : C⦄, (X ⟶ Y) → X ≠ Y → rank X < rank Y)
    (he : ∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X)
    (J : Type u') [Category.{v'} J] [IsSifted J] (F : J ⥤ C) : HasColimit F := by
  classical
  have hJ : Nonempty J := IsSifted.nonempty
  obtain ⟨_, ⟨j0, rfl⟩, hmax⟩ :=
    Set.exists_max_image (Set.range F.obj) rank (Set.toFinite _) (Set.range_nonempty _)
  have heq : ∀ {A B : C} (f : A ⟶ B) (h : A = B), f = eqToHom h := by
    intro A B f h; subst h; simpa using he A f
  have hobj : ∀ {k : J} (_ : j0 ⟶ k), F.obj k = F.obj j0 := by
    intro k f
    by_contra hne
    have h1 := hr (F.map f) (Ne.symm hne)
    have h2 := hmax _ ⟨k, rfl⟩
    omega
  let φ : ∀ j : J, StructuredArrow (j0, j) (Functor.diag J) → (F.obj j ⟶ F.obj j0) :=
    fun j a => F.map a.hom.2 ≫ eqToHom (hobj a.hom.1)
  have hconn : ∀ j : J, IsConnected (StructuredArrow (j0, j) (Functor.diag J)) :=
    fun j => Functor.Final.out _
  have hφ : ∀ j (a b : StructuredArrow (j0, j) (Functor.diag J)), φ j a = φ j b := by
    intro j
    haveI := hconn j
    have key : ∀ (a b : StructuredArrow (j0, j) (Functor.diag J)) (g : a ⟶ b),
        φ j a = φ j b := by
      intro a b g
      have w2 := congrArg Prod.snd (StructuredArrow.w g)
      simp only [prod_comp_snd, Functor.diag_map] at w2
      simp only [φ]
      rw [← w2, F.map_comp, Category.assoc]
      rw [heq (F.map g.right) ((hobj a.hom.1).trans (hobj b.hom.1).symm)]
      simp
    exact constant_of_preserves_morphisms (φ j) key
  let c : ∀ j, F.obj j ⟶ F.obj j0 := fun j =>
    haveI := hconn j; φ j (Classical.arbitrary _)
  have hc : ∀ (j : J) (a : StructuredArrow (j0, j) (Functor.diag J)), c j = φ j a :=
    fun j a => hφ j _ _
  have hnat : ∀ ⦃x y : J⦄ (u : x ⟶ y),
      @Eq (F.obj x ⟶ F.obj j0) (F.map u ≫ c y)
        (c x ≫ ((Functor.const J).obj (F.obj j0)).map u) := by
    intro x y u
    haveI := hconn y
    let a' : StructuredArrow (j0, y) (Functor.diag J) := Classical.arbitrary _
    have e1 := hc y a'
    have e2 := hc x (StructuredArrow.mk (Y := a'.right)
      ((a'.hom.1, u ≫ a'.hom.2) : (j0, x) ⟶ (Functor.diag J).obj a'.right))
    rw [e1, e2]
    dsimp [φ]
    simp
  let cc : Cocone F := ⟨F.obj j0, ⟨c, hnat⟩⟩
  have hcc : IsColimit cc :=
    { desc := fun s => s.ι.app j0
      fac := fun s j => by
        haveI := hconn j
        let a : StructuredArrow (j0, j) (Functor.diag J) := Classical.arbitrary _
        show @Eq (F.obj j ⟶ s.pt) (c j ≫ s.ι.app j0) (s.ι.app j)
        rw [hc j a]; dsimp [φ]
        rw [← s.w a.hom.1, heq (F.map a.hom.1) (hobj a.hom.1).symm]
        simp
      uniq := fun s m hm => by
        have h := hm j0
        change @Eq (F.obj j0 ⟶ s.pt) (c j0 ≫ m) (s.ι.app j0) at h
        rw [hc j0 (StructuredArrow.mk (Y := j0)
          ((𝟙 j0, 𝟙 j0) : (j0, j0) ⟶ (Functor.diag J).obj j0))] at h
        simpa [φ] using h }
  exact HasColimit.mk ⟨cc, hcc⟩

end OMASol509886

theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  intro C _ _ _ rank hr he J _ _ F
  exact OMASol509886.main_proof C rank hr he J F

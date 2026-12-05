import OMAStatements.S_mo_224369
import Mathlib

open OMA.S_mo_224369

private theorem key {N Q X : Type} [Group N] [Group Q] [MulAction N X] (φ : Q →* MulAut N)
    (q : Q) (n : N) (z : X) :
    Relation.EqvGen (generatingPair (X := X) φ) (n • z) (φ q n • z) :=
  Relation.EqvGen.rel _ _ ⟨q, n, z, rfl, rfl⟩

private theorem inv' {N Q X : Type} [Group N] [Group Q] [MulAction N X] (φ : Q →* MulAut N)
    (n : N) (x x' : X) (h : Relation.EqvGen (generatingPair (X := X) φ) x x') :
    Relation.EqvGen (generatingPair (X := X) φ) (n • x) (n • x') := by
  induction h with
  | rel a b hab =>
    obtain ⟨q, m, z, rfl, rfl⟩ := hab
    have h1 := key (X := X) φ q (n * m) z
    have h2 := key (X := X) φ q n (φ q m • z)
    rw [map_mul, mul_smul] at h1
    rw [mul_smul] at h1
    exact h1.trans _ _ _ (h2.symm _ _)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact ih.symm _ _
  | trans a b c _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

private def qact {N Q X : Type} [Group N] [Group Q] [MulAction N X] (φ : Q →* MulAut N) (n : N) :
    Quotient (quotientRel (X := X) φ) → Quotient (quotientRel (X := X) φ) :=
  Quotient.map (fun x => n • x) (fun a b h => inv' φ n a b h)

theorem OMA.solution : type_of% @OMA.S_mo_224369.main := by
  intro N Q X Y _ _ _ _ φ
  refine ⟨?_, ?_⟩
  · let act : MulAction (N ⋊[φ] Q) (Quotient (quotientRel (X := X) φ) × Y) :=
      { smul := fun g p => (qact φ g.left p.1, g.right • p.2)
        one_smul := by
          rintro ⟨a, y⟩
          induction a using Quotient.inductionOn with
          | _ x =>
            change (Quotient.mk _ ((1 : N ⋊[φ] Q).left • x), (1 : N ⋊[φ] Q).right • y) = _
            simp
        mul_smul := by
          rintro g h ⟨a, y⟩
          induction a using Quotient.inductionOn with
          | _ x =>
            change (Quotient.mk _ ((g * h).left • x), (g * h).right • y) =
              (Quotient.mk _ (g.left • h.left • x), g.right • h.right • y)
            simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_smul]
            refine Prod.ext (Quotient.sound ?_) rfl
            exact inv' φ g.left _ _ ((key (X := X) φ g.right h.left x).symm _ _) }
    refine ⟨MulAction.toPermHom _ _, ?_⟩
    intro g x y
    rfl
  · rintro rfl
    ext x y
    constructor
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨q, m, z, rfl, rfl⟩ := hab
        simp
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    · intro h
      have : x = y := h
      subst this
      exact Relation.EqvGen.refl _

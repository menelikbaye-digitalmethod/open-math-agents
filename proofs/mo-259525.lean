import OMAStatements.S_mo_259525

/-!
The example: `A` is the one-object category of the monoid `(ZMod 2, *)`, whose
idempotent `0` does not split, `B` is the discrete category on `Bool`, and `P`
is the constant singleton profunctor. Each `P(-, b)` is the terminal presheaf,
a retract of the representable presheaf (split by the idempotent `0`), but
not representable; `𝔏(P)(b, a)` is the singleton `{0}`.
-/

open CategoryTheory OMA.S_mo_259525

namespace OMA.Sol_mo_259525

/-- The one-object category with endomorphism monoid `(ZMod 2, *)`. -/
abbrev Ob : Type := SingleObj (ZMod 2)

/-- The constant singleton profunctor `Obᵒᵖ × Discrete Bool → Type`. -/
def P0 : Prof Ob (Discrete Bool) where
  obj _ _ := Unit
  lmap _ x := x
  rmap _ x := x
  lmap_id _ := rfl
  lmap_comp _ _ _ := rfl
  rmap_id _ := rfl
  rmap_comp _ _ _ := rfl
  lmap_rmap _ _ _ := rfl

/-- Every natural transformation `P0(-, b) ⇒ hom(-, a)` takes the value `0`. -/
theorem isbell_val (b : Discrete Bool) (a : Ob) (φ : (isbellL P0).obj b a) (a' : Ob)
    (x : P0.obj a' b) : (φ.1 a' x : ZMod 2) = 0 := by
  have h := φ.2 (show a' ⟶ a' from (0 : ZMod 2)) x
  rw [SingleObj.comp_as_mul] at h
  exact h.trans (mul_zero (M₀ := ZMod 2) _)

theorem isbell_ext (b : Discrete Bool) (a : Ob) (φ ψ : (isbellL P0).obj b a) : φ = ψ :=
  Subtype.ext (funext fun a' => funext fun x =>
    (isbell_val b a φ a' x).trans (isbell_val b a ψ a' x).symm)

/-- The element `0` of `𝔏(P0)(b, a)`. -/
def phi0 (b : Discrete Bool) (a : Ob) : (isbellL P0).obj b a :=
  ⟨fun _ _ => (0 : ZMod 2), fun f _ => by
    rw [SingleObj.comp_as_mul]
    exact (zero_mul (M₀ := ZMod 2) _).symm⟩

/-- The unit `hom_B ⇒ 𝔏(P0) ⋄ P0`. -/
def eta0 : Cell (idProf (Discrete Bool)) (comp (isbellL P0) P0) where
  app b _ _ := Quot.mk _ ⟨SingleObj.star (ZMod 2), phi0 b (SingleObj.star (ZMod 2)), ()⟩
  nat_l _ _ := rfl
  nat_r _ _ := rfl

/-- The counit `P0 ⋄ 𝔏(P0) ⇒ hom_A`, constantly `0`. -/
def eps0 : Cell (comp P0 (isbellL P0)) (idProf Ob) where
  app _ _ _ := (0 : ZMod 2)
  nat_l f _ := by
    show (0 : ZMod 2) = f ≫ (0 : ZMod 2)
    rw [SingleObj.comp_as_mul]
    exact (zero_mul _).symm
  nat_r g _ := by
    show (0 : ZMod 2) = (0 : ZMod 2) ≫ g
    rw [SingleObj.comp_as_mul]
    exact (mul_zero _).symm

end OMA.Sol_mo_259525

open OMA.Sol_mo_259525 in
theorem OMA.solution : type_of% @OMA.S_mo_259525.main := by
  refine ⟨Ob, inferInstance, Discrete Bool, inferInstance, P0, ?_, ?_, ?_⟩
  · rintro ⟨F, ⟨I⟩⟩
    have h0 := I.hom_inv (SingleObj.star (ZMod 2)) (Discrete.mk true)
      (show SingleObj.star (ZMod 2) ⟶ F.obj (Discrete.mk true) from (0 : ZMod 2))
    have h1 := I.hom_inv (SingleObj.star (ZMod 2)) (Discrete.mk true)
      (show SingleObj.star (ZMod 2) ⟶ F.obj (Discrete.mk true) from (1 : ZMod 2))
    have h01 : ((0 : ZMod 2) : ZMod 2) = (1 : ZMod 2) := h0.symm.trans h1
    exact absurd h01 (by decide)
  · rintro ⟨G, ⟨I⟩⟩
    have h := Discrete.eq_of_hom
      (I.hom.app (SingleObj.star (ZMod 2))
        (Discrete.mk (!(G.obj (SingleObj.star (ZMod 2))).as)) ())
    have h' : (G.obj (SingleObj.star (ZMod 2))).as = !(G.obj (SingleObj.star (ZMod 2))).as := h
    simp at h'
  · exact ⟨eta0, eps0, fun b a x => isbell_ext b a _ _, fun _ _ _ => rfl⟩

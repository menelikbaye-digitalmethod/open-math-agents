import OMAStatements.S_mo_347477

-- Problem: What is the core of a localization?
-- Upstream: statements/mo-347477.lean (declaration OMA.S_mo_347477.main)
-- Credit: @JohannesDav

open CategoryTheory

namespace MO347477Proof

/-- Underlying types for our 3-object subcategory of `Type`:
`0` and `1` have `Option Unit` (size 2), while `2` has `Option (Bool × ℤ)` (infinite). -/
abbrev F : Fin 3 → Type
  | 0 => Option Unit
  | 1 => Option Unit
  | 2 => Option (Bool × ℤ)

/-- Nonnegative half-lines `S₀` and `S₁` inside `F 2 = Option (Bool × ℤ)`. -/
def inS (b : Bool) : Option (Bool × ℤ) → Prop
  | none => True
  | some (b', n) => b' = b ∧ 0 ≤ n

/-- Right shift by `m : ℕ` on `Option (Bool × ℤ)`. -/
def shift (m : ℕ) : Option (Bool × ℤ) → Option (Bool × ℤ)
  | none => none
  | some (b, n) => some (b, n + m)

lemma shift_bijective (m : ℕ) : Function.Bijective (shift m) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    cases x with
    | none => cases y <;> simp [shift] at h ⊢
    | some p =>
      cases y with
      | none => simp [shift] at h
      | some q =>
        simp [shift] at h
        have : p = q := Prod.ext h.1 (by omega)
        rw [this]
  · intro y
    cases y with
    | none => exact ⟨none, rfl⟩
    | some p =>
      refine ⟨some (p.1, p.2 - m), ?_⟩
      simp [shift]

lemma shift_inS (m : ℕ) (b : Bool) (x : Option (Bool × ℤ)) (hx : inS b x) :
    inS b (shift m x) := by
  cases x with
  | none => trivial
  | some p =>
    simp only [inS, shift] at hx ⊢
    exact ⟨hx.1, by omega⟩

lemma shift_comp (m k : ℕ) : shift m ∘ shift k = shift (m + k) := by
  funext x
  cases x with
  | none => rfl
  | some p =>
    simp only [Function.comp, shift, Nat.cast_add]
    congr 2; omega

lemma shift_zero : shift 0 = id := by
  funext x
  cases x <;> simp [shift]

/-- Any function `Option Unit → Option Unit` fixing `none` is either `id` or `fun _ => none`. -/
lemma option_unit_dichotomy (φ : Option Unit → Option Unit) (h0 : φ none = none) :
    φ = id ∨ φ = fun _ => none := by
  cases h1 : φ (some ()) with
  | none =>
    right
    funext x
    cases x with
    | none => exact h0
    | some u => cases u; exact h1
  | some u =>
    cases u
    left
    funext x
    cases x with
    | none => exact h0
    | some v => cases v; exact h1

/-- Allowed morphisms in our 3-object subcategory `C` of `Type`. -/
def Allowed : (x y : Fin 3) → (F x → F y) → Prop
  | 0, 0, φ => φ = id ∨ φ = fun _ => none
  | 1, 1, φ => φ = id ∨ φ = fun _ => none
  | 0, 1, φ => φ = fun _ => none
  | 1, 0, φ => φ = fun _ => none
  | 0, 2, φ => φ none = none ∧ inS false (φ (some ()))
  | 1, 2, φ => φ none = none ∧ inS true (φ (some ()))
  | 2, 0, φ => φ none = none ∧ ∀ x, inS true x → φ x = none
  | 2, 1, φ => φ none = none ∧ ∀ x, inS false x → φ x = none
  | 2, 2, φ =>
      (∃ m : ℕ, φ = shift m) ∨
      (φ none = none ∧ (Set.range φ).Finite ∧
        (∀ x, inS false x → inS false (φ x)) ∧
        (∀ x, inS true x → inS true (φ x)))

lemma allowed_id (x : Fin 3) : Allowed x x id := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl ⟨0, shift_zero.symm⟩

lemma allowed_comp {x y z : Fin 3} {f : F x → F y} {g : F y → F z}
    (hf : Allowed x y f) (hg : Allowed y z g) : Allowed x z (g ∘ f) := by
  fin_cases x <;> fin_cases y <;> fin_cases z
  · -- 0, 0, 0
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
  · -- 0, 0, 1
    rcases hf with rfl | rfl <;> subst hg <;> rfl
  · -- 0, 0, 2
    rcases hf with rfl | rfl
    · exact hg
    · exact ⟨hg.1, by simp [Function.comp, hg.1, inS]⟩
  · -- 0, 1, 0
    subst hf; subst hg; exact Or.inr rfl
  · -- 0, 1, 1
    subst hf; rcases hg with rfl | rfl <;> rfl
  · -- 0, 1, 2
    subst hf; exact ⟨hg.1, by simp [Function.comp, hg.1, inS]⟩
  · -- 0, 2, 0
    exact option_unit_dichotomy (g ∘ f) (by simp [Function.comp, hf.1, hg.1])
  · -- 0, 2, 1
    funext u
    cases u with
    | none => simp [Function.comp, hf.1, hg.1]
    | some v => cases v; exact hg.2 (f (some ())) hf.2
  · -- 0, 2, 2
    rcases hg with ⟨m, rfl⟩ | ⟨hg0, _, hgF, _⟩
    · exact ⟨by simp [Function.comp, hf.1, shift], shift_inS m false _ hf.2⟩
    · exact ⟨by simp [Function.comp, hf.1, hg0], hgF _ hf.2⟩
  · -- 1, 0, 0
    subst hf; rcases hg with rfl | rfl <;> rfl
  · -- 1, 0, 1
    subst hf; subst hg; exact Or.inr rfl
  · -- 1, 0, 2
    subst hf; exact ⟨hg.1, by simp [Function.comp, hg.1, inS]⟩
  · -- 1, 1, 0
    rcases hf with rfl | rfl <;> subst hg <;> rfl
  · -- 1, 1, 1
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
  · -- 1, 1, 2
    rcases hf with rfl | rfl
    · exact hg
    · exact ⟨hg.1, by simp [Function.comp, hg.1, inS]⟩
  · -- 1, 2, 0
    funext u
    cases u with
    | none => simp [Function.comp, hf.1, hg.1]
    | some v => cases v; exact hg.2 (f (some ())) hf.2
  · -- 1, 2, 1
    exact option_unit_dichotomy (g ∘ f) (by simp [Function.comp, hf.1, hg.1])
  · -- 1, 2, 2
    rcases hg with ⟨m, rfl⟩ | ⟨hg0, _, _, hgT⟩
    · exact ⟨by simp [Function.comp, hf.1, shift], shift_inS m true _ hf.2⟩
    · exact ⟨by simp [Function.comp, hf.1, hg0], hgT _ hf.2⟩
  · -- 2, 0, 0
    rcases hg with rfl | rfl
    · exact hf
    · exact ⟨rfl, fun _ _ => rfl⟩
  · -- 2, 0, 1
    subst hg; exact ⟨rfl, fun _ _ => rfl⟩
  · -- 2, 0, 2
    right
    refine ⟨by simp [Function.comp, hf.1, hg.1], ?_, ?_, ?_⟩
    · exact (Set.finite_range g).subset (Set.range_comp_subset_range f g)
    · intro u _
      cases hfu : f u with
      | none => simp [Function.comp, hfu, hg.1, inS]
      | some v => cases v; simp [Function.comp, hfu, hg.2]
    · intro u hu
      simp [Function.comp, hf.2 u hu, hg.1, inS]
  · -- 2, 1, 0
    subst hg; exact ⟨rfl, fun _ _ => rfl⟩
  · -- 2, 1, 1
    rcases hg with rfl | rfl
    · exact hf
    · exact ⟨rfl, fun _ _ => rfl⟩
  · -- 2, 1, 2
    right
    refine ⟨by simp [Function.comp, hf.1, hg.1], ?_, ?_, ?_⟩
    · exact (Set.finite_range g).subset (Set.range_comp_subset_range f g)
    · intro u hu
      simp [Function.comp, hf.2 u hu, hg.1, inS]
    · intro u _
      cases hfu : f u with
      | none => simp [Function.comp, hfu, hg.1, inS]
      | some v => cases v; simp [Function.comp, hfu, hg.2]
  · -- 2, 2, 0
    rcases hf with ⟨m, rfl⟩ | ⟨hf0, _, _, hfT⟩
    · exact ⟨by simp [Function.comp, shift, hg.1], fun u hu => hg.2 _ (shift_inS m true u hu)⟩
    · exact ⟨by simp [Function.comp, hf0, hg.1], fun u hu => hg.2 _ (hfT u hu)⟩
  · -- 2, 2, 1
    rcases hf with ⟨m, rfl⟩ | ⟨hf0, _, hfF, _⟩
    · exact ⟨by simp [Function.comp, shift, hg.1], fun u hu => hg.2 _ (shift_inS m false u hu)⟩
    · exact ⟨by simp [Function.comp, hf0, hg.1], fun u hu => hg.2 _ (hfF u hu)⟩
  · -- 2, 2, 2
    rcases hf with ⟨m, rfl⟩ | ⟨hf0, hfinF, hfF, hfT⟩
    · rcases hg with ⟨k, rfl⟩ | ⟨hg0, hfinG, hgF, hgT⟩
      · left; exact ⟨k + m, shift_comp k m⟩
      · right
        refine ⟨by simp [Function.comp, shift, hg0],
          hfinG.subset (Set.range_comp_subset_range (shift m) g),
          fun u hu => hgF _ (shift_inS m false u hu),
          fun u hu => hgT _ (shift_inS m true u hu)⟩
    · rcases hg with ⟨k, rfl⟩ | ⟨hg0, hfinG, hgF, hgT⟩
      · right
        refine ⟨by simp [Function.comp, hf0, shift],
          by rw [Set.range_comp]; exact hfinF.image (shift k),
          fun u hu => shift_inS k false _ (hfF u hu),
          fun u hu => shift_inS k true _ (hfT u hu)⟩
      · right
        refine ⟨by simp [Function.comp, hf0, hg0],
          hfinG.subset (Set.range_comp_subset_range f g),
          fun u hu => hgF _ (hfF u hu),
          fun u hu => hgT _ (hfT u hu)⟩

/-- Our 3-object small category `C`. -/
abbrev C : Type := Fin 3

instance instSmallCategoryC : SmallCategory C where
  Hom x y := {φ : F x → F y // Allowed x y φ}
  id x := ⟨id, allowed_id x⟩
  comp f g := ⟨g.1 ∘ f.1, allowed_comp f.2 g.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The morphism property `W`: morphisms whose underlying function is bijective. -/
def W : MorphismProperty C := fun _ _ f => Function.Bijective f.1

instance instIsMultiplicativeW : W.IsMultiplicative where
  id_mem _ := Function.bijective_id
  comp_mem _ _ hf hg := hg.comp hf

/-- Forgetful functor `C ⥤ Type` sending `x ↦ F x` and `f ↦ f.1`. -/
def forget : C ⥤ Type where
  obj x := F x
  map f := TypeCat.ofHom f.1
  map_id _ := rfl
  map_comp _ _ := rfl

lemma forget_inverts_W : W.IsInvertedBy forget := by
  intro x y f hf
  exact (isIso_iff_bijective (forget.map f)).2 hf

/-- Saturation of `W`: `W f ↔ IsIso (W.Q.map f)`. -/
lemma W_saturated (x y : C) (f : x ⟶ y) : W f ↔ IsIso (W.Q.map f) := by
  constructor
  · intro hf
    exact Localization.inverts W.Q W f hf
  · intro hf
    let L : W.Localization ⥤ Type := Localization.lift forget forget_inverts_W W.Q
    have hIso : IsIso ((W.Q ⋙ L).map f) := by
      change IsIso (L.map (W.Q.map f))
      infer_instance
    have e : W.Q ⋙ L ≅ forget := Localization.fac forget forget_inverts_W W.Q
    have hF : IsIso (forget.map f) := by
      have : forget.map f = e.inv.app x ≫ (W.Q ⋙ L).map f ≫ e.hom.app y := by
        rw [← e.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]
      rw [this]
      infer_instance
    exact (isIso_iff_bijective (forget.map f)).1 hF

/-- Every morphism in `W` is an endomorphism (its domain and codomain are equal). -/
lemma W_eq_obj {x y : C} {f : x ⟶ y} (hf : W f) : x = y := by
  fin_cases x <;> fin_cases y
  · rfl
  · exfalso
    have hfun : f.1 = fun _ => none := f.2
    have hsurj := hf.2 (some ())
    rcases hsurj with ⟨u, hu⟩
    rw [hfun] at hu
    simp at hu
  · exfalso
    have := Finite.of_equiv (Option Unit) (Equiv.ofBijective f.1 hf)
    exact not_finite (Option (Bool × ℤ))
  · exfalso
    have hfun : f.1 = fun _ => none := f.2
    have hsurj := hf.2 (some ())
    rcases hsurj with ⟨u, hu⟩
    rw [hfun] at hu
    simp at hu
  · rfl
  · exfalso
    have := Finite.of_equiv (Option Unit) (Equiv.ofBijective f.1 hf)
    exact not_finite (Option (Bool × ℤ))
  · exfalso
    have := Finite.of_equiv (Option Unit) (Equiv.ofBijective f.1 hf).symm
    exact not_finite (Option (Bool × ℤ))
  · exfalso
    have := Finite.of_equiv (Option Unit) (Equiv.ofBijective f.1 hf).symm
    exact not_finite (Option (Bool × ℤ))
  · rfl

/-- Component functor `WideSubcategory W ⥤ Discrete (Fin 3)`. -/
def compFunctor : WideSubcategory W ⥤ Discrete (Fin 3) where
  obj x := Discrete.mk x.obj
  map {x y} f := Discrete.eqToHom (W_eq_obj f.2)
  map_id _ := by simp
  map_comp _ _ := by simp

lemma compFunctor_inverts_top :
    (⊤ : MorphismProperty (WideSubcategory W)).IsInvertedBy compFunctor := by
  intro x y f _
  infer_instance

/-- There is no morphism from `0` to `1` in `W[W⁻¹]`. -/
lemma no_hom_in_W_loc :
    IsEmpty ((⊤ : MorphismProperty (WideSubcategory W)).Q.obj ⟨(0 : C)⟩ ⟶
      (⊤ : MorphismProperty (WideSubcategory W)).Q.obj ⟨(1 : C)⟩) := by
  refine ⟨fun φ => ?_⟩
  let L := Localization.lift compFunctor compFunctor_inverts_top
    (⊤ : MorphismProperty (WideSubcategory W)).Q
  let e := Localization.fac compFunctor compFunctor_inverts_top
    (⊤ : MorphismProperty (WideSubcategory W)).Q
  have ψ : Discrete.mk (0 : Fin 3) ⟶ Discrete.mk (1 : Fin 3) :=
    e.inv.app ⟨(0 : C)⟩ ≫ L.map φ ≫ e.hom.app ⟨(1 : C)⟩
  have heq : (0 : Fin 3) = 1 := Discrete.eq_of_hom ψ
  exact absurd heq (by decide)

/-! ### Explicit morphisms witnessing `W.Q.obj 0 ≅ W.Q.obj 1` -/

def f1 : (0 : C) ⟶ (2 : C) :=
  ⟨fun u => match u with | none => none | some () => some (false, 0),
   ⟨rfl, ⟨rfl, le_refl 0⟩⟩⟩

def g1 : (1 : C) ⟶ (2 : C) :=
  ⟨fun u => match u with | none => none | some () => some (true, 0),
   ⟨rfl, ⟨rfl, le_refl 0⟩⟩⟩

def f2 : (2 : C) ⟶ (1 : C) :=
  ⟨fun x => if x = some (false, -1) then some () else none,
   ⟨by simp, fun x hx => by
     cases x with
     | none => simp
     | some p =>
       rcases p with ⟨b, n⟩
       simp only [inS] at hx
       rcases hx with ⟨rfl, hn⟩
       have : n ≠ -1 := by omega
       simp [this]⟩⟩

def g2 : (2 : C) ⟶ (0 : C) :=
  ⟨fun x => if x = some (true, -1) then some () else none,
   ⟨by simp, fun x hx => by
     cases x with
     | none => simp
     | some p =>
       rcases p with ⟨b, n⟩
       simp only [inS] at hx
       rcases hx with ⟨rfl, hn⟩
       have : n ≠ -1 := by omega
       simp [this]⟩⟩

def k0 : (2 : C) ⟶ (0 : C) :=
  ⟨fun x => if x = some (false, 0) then some () else none,
   ⟨by simp, fun x hx => by
     cases x with
     | none => simp
     | some p =>
       rcases p with ⟨b, n⟩
       simp only [inS] at hx
       rcases hx with ⟨rfl, _⟩
       simp⟩⟩

def k1 : (2 : C) ⟶ (1 : C) :=
  ⟨fun x => if x = some (true, 0) then some () else none,
   ⟨by simp, fun x hx => by
     cases x with
     | none => simp
     | some p =>
       rcases p with ⟨b, n⟩
       simp only [inS] at hx
       rcases hx with ⟨rfl, _⟩
       simp⟩⟩

def w : (2 : C) ⟶ (2 : C) :=
  ⟨shift 1, Or.inl ⟨1, rfl⟩⟩

lemma w_mem_W : W w := shift_bijective 1

def h0 : (2 : C) ⟶ (2 : C) :=
  ⟨fun x => if x = some (false, -1) then some (true, -1) else none,
   Or.inr ⟨by simp,
     (Set.finite_singleton none |>.union (Set.finite_singleton (some (true, -1)))).subset (by
       rintro y ⟨x, rfl⟩
       by_cases hx : x = some (false, -1)
       · simp [hx]
       · simp [hx]),
     fun x hx => by
       cases x with
       | none => simp [inS]
       | some p =>
         rcases p with ⟨b, n⟩
         simp only [inS] at hx
         rcases hx with ⟨rfl, hn⟩
         have : n ≠ -1 := by omega
         simp [this, inS],
     fun x hx => by
       cases x with
       | none => simp [inS]
       | some p =>
         rcases p with ⟨b, n⟩
         simp only [inS] at hx
         rcases hx with ⟨rfl, _⟩
         simp [inS]⟩⟩

def h1 : (2 : C) ⟶ (2 : C) :=
  ⟨fun x => if x = some (true, -1) then some (false, -1) else none,
   Or.inr ⟨by simp,
     (Set.finite_singleton none |>.union (Set.finite_singleton (some (false, -1)))).subset (by
       rintro y ⟨x, rfl⟩
       by_cases hx : x = some (true, -1)
       · simp [hx]
       · simp [hx]),
     fun x hx => by
       cases x with
       | none => simp [inS]
       | some p =>
         rcases p with ⟨b, n⟩
         simp only [inS] at hx
         rcases hx with ⟨rfl, _⟩
         simp [inS],
     fun x hx => by
       cases x with
       | none => simp [inS]
       | some p =>
         rcases p with ⟨b, n⟩
         simp only [inS] at hx
         rcases hx with ⟨rfl, hn⟩
         have : n ≠ -1 := by omega
         simp [this, inS]⟩⟩

lemma rel_f2_g1 : f2 ≫ g1 = h0 ≫ w := by
  apply Subtype.ext; funext x
  by_cases hx : x = some (false, -1)
  · subst hx; simp [CategoryStruct.comp, f2, g1, h0, w, shift]
  · simp [CategoryStruct.comp, f2, g1, h0, w, shift, hx]

lemma rel_h0_g2 : h0 ≫ g2 = w ≫ k0 := by
  apply Subtype.ext; funext x
  cases x with
  | none => simp [CategoryStruct.comp, h0, g2, w, k0, shift]
  | some p =>
    rcases p with ⟨b, n⟩
    cases b with
    | true => simp [CategoryStruct.comp, h0, g2, w, k0, shift]
    | false =>
      by_cases hn : n = -1
      · subst hn; simp [CategoryStruct.comp, h0, g2, w, k0, shift]
      · have hn0 : n + 1 ≠ 0 := by omega
        simp [CategoryStruct.comp, h0, g2, w, k0, shift, hn, hn0]

lemma rel_f1_k0 : f1 ≫ k0 = 𝟙 (0 : C) := by
  apply Subtype.ext; funext u
  cases u with
  | none => simp [CategoryStruct.comp, CategoryStruct.id, f1, k0]
  | some v => cases v; simp [CategoryStruct.comp, CategoryStruct.id, f1, k0]

lemma rel_g2_f1 : g2 ≫ f1 = h1 ≫ w := by
  apply Subtype.ext; funext x
  by_cases hx : x = some (true, -1)
  · subst hx; simp [CategoryStruct.comp, g2, f1, h1, w, shift]
  · simp [CategoryStruct.comp, g2, f1, h1, w, shift, hx]

lemma rel_h1_f2 : h1 ≫ f2 = w ≫ k1 := by
  apply Subtype.ext; funext x
  cases x with
  | none => simp [CategoryStruct.comp, h1, f2, w, k1, shift]
  | some p =>
    rcases p with ⟨b, n⟩
    cases b with
    | false => simp [CategoryStruct.comp, h1, f2, w, k1, shift]
    | true =>
      by_cases hn : n = -1
      · subst hn; simp [CategoryStruct.comp, h1, f2, w, k1, shift]
      · have hn0 : n + 1 ≠ 0 := by omega
        simp [CategoryStruct.comp, h1, f2, w, k1, shift, hn, hn0]

lemma rel_g1_k1 : g1 ≫ k1 = 𝟙 (1 : C) := by
  apply Subtype.ext; funext u
  cases u with
  | none => simp [CategoryStruct.comp, CategoryStruct.id, g1, k1]
  | some v => cases v; simp [CategoryStruct.comp, CategoryStruct.id, g1, k1]

lemma iso_0_1 : Nonempty (W.Q.obj (0 : C) ≅ W.Q.obj (1 : C)) := by
  have : IsIso (W.Q.map w) := Localization.inverts W.Q W w w_mem_W
  let iw : W.Q.obj (2 : C) ≅ W.Q.obj (2 : C) := asIso (W.Q.map w)
  let α : W.Q.obj (0 : C) ⟶ W.Q.obj (1 : C) := W.Q.map f1 ≫ iw.inv ≫ W.Q.map f2
  let β : W.Q.obj (1 : C) ⟶ W.Q.obj (0 : C) := W.Q.map g1 ≫ iw.inv ≫ W.Q.map g2
  refine ⟨{ hom := α, inv := β, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · calc α ≫ β
        = W.Q.map f1 ≫ iw.inv ≫ (W.Q.map f2 ≫ W.Q.map g1) ≫ iw.inv ≫ W.Q.map g2 := by
            simp only [α, β, Category.assoc]
      _ = W.Q.map f1 ≫ iw.inv ≫ W.Q.map (h0 ≫ w) ≫ iw.inv ≫ W.Q.map g2 := by
            rw [← W.Q.map_comp, rel_f2_g1]
      _ = W.Q.map f1 ≫ iw.inv ≫ W.Q.map h0 ≫ (iw.hom ≫ iw.inv) ≫ W.Q.map g2 := by
            simp only [W.Q.map_comp, iw, asIso_hom, Category.assoc]
      _ = W.Q.map f1 ≫ iw.inv ≫ (W.Q.map h0 ≫ W.Q.map g2) := by
            simp only [Iso.hom_inv_id, Category.id_comp]
      _ = W.Q.map f1 ≫ iw.inv ≫ W.Q.map (w ≫ k0) := by
            rw [← W.Q.map_comp, rel_h0_g2]
      _ = W.Q.map f1 ≫ (iw.inv ≫ iw.hom) ≫ W.Q.map k0 := by
            simp only [W.Q.map_comp, iw, asIso_hom, Category.assoc]
      _ = W.Q.map (f1 ≫ k0) := by
            simp only [Iso.inv_hom_id, Category.id_comp, ← W.Q.map_comp]
      _ = 𝟙 (W.Q.obj (0 : C)) := by
            rw [rel_f1_k0, W.Q.map_id]
  · calc β ≫ α
        = W.Q.map g1 ≫ iw.inv ≫ (W.Q.map g2 ≫ W.Q.map f1) ≫ iw.inv ≫ W.Q.map f2 := by
            simp only [α, β, Category.assoc]
      _ = W.Q.map g1 ≫ iw.inv ≫ W.Q.map (h1 ≫ w) ≫ iw.inv ≫ W.Q.map f2 := by
            rw [← W.Q.map_comp, rel_g2_f1]
      _ = W.Q.map g1 ≫ iw.inv ≫ W.Q.map h1 ≫ (iw.hom ≫ iw.inv) ≫ W.Q.map f2 := by
            simp only [W.Q.map_comp, iw, asIso_hom, Category.assoc]
      _ = W.Q.map g1 ≫ iw.inv ≫ (W.Q.map h1 ≫ W.Q.map f2) := by
            simp only [Iso.hom_inv_id, Category.id_comp]
      _ = W.Q.map g1 ≫ iw.inv ≫ W.Q.map (w ≫ k1) := by
            rw [← W.Q.map_comp, rel_h1_f2]
      _ = W.Q.map g1 ≫ (iw.inv ≫ iw.hom) ≫ W.Q.map k1 := by
            simp only [W.Q.map_comp, iw, asIso_hom, Category.assoc]
      _ = W.Q.map (g1 ≫ k1) := by
            simp only [Iso.inv_hom_id, Category.id_comp, ← W.Q.map_comp]
      _ = 𝟙 (W.Q.obj (1 : C)) := by
            rw [rel_g1_k1, W.Q.map_id]

end MO347477Proof

theorem OMA.solution : type_of% @OMA.S_mo_347477.main :=
  ⟨MO347477Proof.C, MO347477Proof.instSmallCategoryC, MO347477Proof.W,
   MO347477Proof.instIsMultiplicativeW, (0 : MO347477Proof.C), (1 : MO347477Proof.C),
   MO347477Proof.W_saturated, MO347477Proof.iso_0_1, MO347477Proof.no_hom_in_W_loc⟩

import Mathlib

/-!
# When is the fat join a monoidal structure?

Source: https://mathoverflow.net/questions/414669

The question specifically conjectures that Joyal's fat join on simplicial sets fails
associativity. The claim here is that the two parenthesized three-variable functors
admit no natural isomorphism.

Formalization notes

* The ambient category is the ordinary category of simplicial sets. The tensor product
  is Cartesian and the interval is the standard simplex Δ[1].
* The pushouts in the definition can be taken degreewise. In each degree the result
  has the simplices of either factor together with the triples whose interval
  component is nonconstant. A triple at the constant-zero endpoint collapses to
  its left simplex, and a triple at the constant-one endpoint to its right simplex.
* Restriction acts on all three components and performs the same endpoint collapse.
  A map on either factor acts on that component and leaves the interval coordinate
  fixed. These formulas give the fat join bifunctor from the question.
-/

namespace OMA.S_mo_414669

open CategoryTheory Simplicial

universe u

abbrev Interior (n : SimplexCategory) :=
  {t : n ⟶ ⦋1⦌ // t ≠ n.const ⦋1⦌ 0 ∧ t ≠ n.const ⦋1⦌ 1}

abbrev Cell (A B : SSet.{u}) (n : SimplexCategoryᵒᵖ) :=
  A.obj n ⊕ (B.obj n ⊕ (A.obj n × Interior n.unop × B.obj n))

def collapse {A B : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (a : A.obj n) (t : n.unop ⟶ ⦋1⦌) (b : B.obj n) : Cell A B n :=
  if h₀ : t = n.unop.const ⦋1⦌ 0 then .inl a
  else if h₁ : t = n.unop.const ⦋1⦌ 1 then .inr (.inl b)
  else .inr (.inr (a, ⟨t, h₀, h₁⟩, b))

def restrict {A B : SSet.{u}} {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (x : Cell A B n) : Cell A B m :=
  match x with
  | Sum.inl a => .inl (A.map f a)
  | Sum.inr (Sum.inl b) => .inr (.inl (B.map f b))
  | Sum.inr (Sum.inr (a, t, b)) =>
      collapse (A := A) (B := B) (n := m) (A.map f a) (f.unop ≫ t.val) (B.map f b)

def joinObj (A B : SSet.{u}) : SSet.{u} where
  obj n := Cell A B n
  map f := ↾(restrict (A := A) (B := B) f)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with a | (b | ⟨a, t, b⟩)
    · change Sum.inl (A.map (𝟙 n) a) = Sum.inl a
      simp
    · change Sum.inr (Sum.inl (B.map (𝟙 n) b)) = Sum.inr (Sum.inl b)
      simp
    · change collapse (A := A) (B := B) (n := n)
        (A.map (𝟙 n) a) ((𝟙 n).unop ≫ t.val) (B.map (𝟙 n) b) = _
      simp [collapse, t.property.1, t.property.2]
  map_comp {n m k} f g := by
    have const_comp (i : Fin 2) :
        g.unop ≫ m.unop.const ⦋1⦌ i = k.unop.const ⦋1⦌ i :=
      SimplexCategory.Hom.ext _ _ rfl
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with a | (b | ⟨a, t, b⟩)
    · change Sum.inl (A.map (f ≫ g) a) = Sum.inl (A.map g (A.map f a))
      simp
    · change Sum.inr (Sum.inl (B.map (f ≫ g) b)) =
        Sum.inr (Sum.inl (B.map g (B.map f b)))
      simp
    · change
        collapse (A := A) (B := B) (n := k)
          (A.map (f ≫ g) a) ((f ≫ g).unop ≫ t.val) (B.map (f ≫ g) b) =
        restrict (A := A) (B := B) g
          (collapse (A := A) (B := B) (n := m) (A.map f a) (f.unop ≫ t.val) (B.map f b))
      simp only [Functor.map_comp, CategoryTheory.types_comp_apply, unop_comp, Category.assoc]
      by_cases h₀ : f.unop ≫ t.val = m.unop.const ⦋1⦌ 0
      · simp [collapse, h₀, const_comp, restrict]
      by_cases h₁ : f.unop ≫ t.val = m.unop.const ⦋1⦌ 1
      · have h01 : k.unop.const ⦋1⦌ 1 ≠ k.unop.const ⦋1⦌ 0 := by
          intro h
          have h' := SimplexCategory.congr_toOrderHom_apply h 0
          exact (by decide : (1 : Fin 2) ≠ 0) h'
        have hm : m.unop.const ⦋1⦌ 1 ≠ m.unop.const ⦋1⦌ 0 := by
          simpa only [h₁] using h₀
        simp [collapse, h₁, const_comp, h01, hm, restrict]
      · simp [collapse, h₀, h₁, restrict]

def mapCells {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B')
    (n : SimplexCategoryᵒᵖ) (x : Cell A B n) : Cell A' B' n :=
  match x with
  | Sum.inl a => .inl (f.app n a)
  | Sum.inr (Sum.inl b) => .inr (.inl (g.app n b))
  | Sum.inr (Sum.inr (a, t, b)) => .inr (.inr (f.app n a, t, g.app n b))

def joinMap {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    joinObj A B ⟶ joinObj A' B' where
  app n := ↾(mapCells f g n)
  naturality n m h := by
    have hA (a : A.obj n) : A'.map h (f.app n a) = f.app m (A.map h a) :=
      ConcreteCategory.congr_hom (f.naturality h).symm a
    have hB (b : B.obj n) : B'.map h (g.app n b) = g.app m (B.map h b) :=
      ConcreteCategory.congr_hom (g.naturality h).symm b
    apply ConcreteCategory.hom_ext
    intro x
    symm
    rcases x with a | (b | ⟨a, t, b⟩)
    · change Sum.inl (A'.map h (f.app n a)) = Sum.inl (f.app m (A.map h a))
      rw [hA]
    · change Sum.inr (Sum.inl (B'.map h (g.app n b))) =
        Sum.inr (Sum.inl (g.app m (B.map h b)))
      rw [hB]
    · change collapse (A := A') (B := B') (n := m)
        (A'.map h (f.app n a)) (h.unop ≫ t.val) (B'.map h (g.app n b)) =
        mapCells f g m
          (collapse (A := A) (B := B) (n := m) (A.map h a) (h.unop ≫ t.val) (B.map h b))
      rw [hA, hB]
      by_cases h₀ : h.unop ≫ t.val = m.unop.const ⦋1⦌ 0
      · simp [mapCells, collapse, h₀]
      by_cases h₁ : h.unop ≫ t.val = m.unop.const ⦋1⦌ 1
      · have hm : m.unop.const ⦋1⦌ 1 ≠ m.unop.const ⦋1⦌ 0 := by
          simpa only [h₁] using h₀
        simp [mapCells, collapse, h₁, hm]
      · simp [mapCells, collapse, h₀, h₁]

def fatJoin : SSet.{u} × SSet.{u} ⥤ SSet.{u} where
  obj X := joinObj X.1 X.2
  map f := joinMap f.1 f.2
  map_id X := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with a | (b | ⟨a, t, b⟩) <;> rfl
  map_comp f g := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with a | (b | ⟨a, t, b⟩) <;> rfl

def first : SSet.{u} × (SSet.{u} × SSet.{u}) ⥤ SSet.{u} := CategoryTheory.Prod.fst _ _
def second : SSet.{u} × (SSet.{u} × SSet.{u}) ⥤ SSet.{u} :=
  CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _
def third : SSet.{u} × (SSet.{u} × SSet.{u}) ⥤ SSet.{u} :=
  CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _

def leftAssoc : SSet.{u} × (SSet.{u} × SSet.{u}) ⥤ SSet.{u} :=
  ((first.prod' second ⋙ fatJoin).prod' third) ⋙ fatJoin

def rightAssoc : SSet.{u} × (SSet.{u} × SSet.{u}) ⥤ SSet.{u} :=
  first.prod' (second.prod' third ⋙ fatJoin) ⋙ fatJoin

theorem main : IsEmpty (leftAssoc ≅ rightAssoc) := by
  sorry

end OMA.S_mo_414669

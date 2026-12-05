import Mathlib

/-! # Recovering line bundles using classical generator of D^b(X)
https://mathoverflow.net/questions/488898

We use the bounded cohomology of the derived fibre at the generic point over
its residue field. The field and the triangulated category are arbitrary:
only the long exact cohomology sequence of that fibre, the shift rule, and the
one-dimensional fibres of line bundles are needed. Here `L i` represents
`𝒪_X(i)` for `i = 0, 1, 2, 3`. The cohomology dimensions of their sum are
those of four copies of the residue field in degree zero.
-/

namespace OMA.S_mo_488898
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v w

/-- Finite constructions without passage to direct summands. -/
inductive FromCones {C : Type u} [Category.{v} C] [HasShift C ℤ]
    [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (F : C) : C → Prop
  | generator : FromCones F F
  | ofIso {X Y : C} : FromCones F X → (X ≅ Y) → FromCones F Y
  | shift {X : C} (n : ℤ) : FromCones F X → FromCones F ((shiftFunctor C n).obj X)
  | cone (T : Triangle C) : T ∈ distTriang C → FromCones F T.obj₁ →
      FromCones F T.obj₂ → FromCones F T.obj₃

/-- Generic fibre data, with the long exact sequence in cohomological grading. -/
structure FibreData (C : Type u) [Category.{v} C] [HasShift C ℤ]
    [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (K : Type w) [Field K] where
  H : C → ℤ → ModuleCat.{w} K
  finite (X : C) (n : ℤ) : FiniteDimensional K (H X n)
  bounded (X : C) : (Function.support (fun n : ℤ => Module.finrank K (H X n))).Finite
  iso_dim {X Y : C} (e : X ≅ Y) (n : ℤ) :
    Module.finrank K (H X n) = Module.finrank K (H Y n)
  shift_dim (X : C) (k n : ℤ) : Module.finrank K (H ((shiftFunctor C k).obj X) n) =
    Module.finrank K (H X (n + k))
  triangle (T : Triangle C) (hT : T ∈ distTriang C) :
    ∃ (f : ∀ n : ℤ, H T.obj₁ n →ₗ[K] H T.obj₂ n)
      (g : ∀ n : ℤ, H T.obj₂ n →ₗ[K] H T.obj₃ n)
      (h : ∀ n : ℤ, H T.obj₃ n →ₗ[K] H T.obj₁ (n + 1)),
      (∀ n, Function.Exact (f n) (g n)) ∧ (∀ n, Function.Exact (g n) (h n)) ∧
        (∀ n, Function.Exact (h n) (f (n + 1)))

theorem main : ∀ {C : Type u} [Category.{v} C] [HasShift C ℤ]
    [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasFiniteBiproducts C]
    {K : Type w} [Field K] (D : FibreData C K) (L : Fin 4 → C),
    (∀ i n, Module.finrank K (D.H (L i) n) = if n = 0 then 1 else 0) →
    (∀ n, Module.finrank K (D.H (⨁ L) n) = if n = 0 then 4 else 0) →
    ∀ i : Fin 4, ¬ FromCones (⨁ L) (L i) ∧
      ∃ (s : L i ⟶ ⨁ L) (r : (⨁ L) ⟶ L i), s ≫ r = 𝟙 (L i) := by sorry

end OMA.S_mo_488898

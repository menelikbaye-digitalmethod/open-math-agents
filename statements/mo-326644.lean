import Mathlib

/-!
# Telescope colimits

Source: https://mathoverflow.net/questions/326644 (AIM).
Credit: @NicholasWierenga

The source's comment identifies the specified commuting square as the pullback.
Both proposed conclusions are included, with integral homology for the homology
equivalence. Weak homotopy equivalence is tested on the geometric realizations.
-/

namespace OMA.S_mo_326644

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ContinuousMap
universe u

/-- The disjoint union of one topological simplex for each simplex of a simplicial set. -/
abbrev SimplexPoints (X : SSet.{u}) :=
  Σ s : (Σ n : ℕ, X.obj (op (SimplexCategory.mk n))),
    ↥(stdSimplex ℝ (Fin (s.1 + 1)))

/-- The face and degeneracy identifications of the geometric realization. -/
inductive Glue (X : SSet.{u}) : SimplexPoints X → SimplexPoints X → Prop
  | identify {n m : ℕ} (φ : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
      (σ : X.obj (op (SimplexCategory.mk m))) (t : ↥(stdSimplex ℝ (Fin (n + 1)))) :
      Glue X ⟨⟨n, X.map φ.op σ⟩, t⟩
        ⟨⟨m, σ⟩, stdSimplex.map φ.toOrderHom t⟩

/-- Geometric realization with the quotient topology. -/
abbrev Realization (X : SSet.{u}) := Quot (Glue X)

/-- The continuous map induced on realizations by a simplicial map. -/
noncomputable def realizationMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    ContinuousMap (Realization X) (Realization Y) := by
  let onPoints : SimplexPoints X → Realization Y :=
    fun ⟨⟨n, σ⟩, t⟩ ↦ Quot.mk (Glue Y) ⟨⟨n, f.app _ σ⟩, t⟩
  have identifies : ∀ a b, Glue X a b → onPoints a = onPoints b := by
    intro a b h
    cases h with
    | identify φ σ t =>
      apply Quot.sound
      have hnat := congrArg (fun k => k σ) (f.naturality φ.op)
      change f.app _ (X.map φ.op σ) = Y.map φ.op (f.app _ σ) at hnat
      change Glue Y ⟨⟨_, f.app _ (X.map φ.op σ)⟩, t⟩
        ⟨⟨_, f.app _ σ⟩, stdSimplex.map φ.toOrderHom t⟩
      rw [hnat]
      exact .identify φ _ t
  refine ⟨Quot.lift onPoints identifies, continuous_quot_lift _ ?_⟩
  apply continuous_sigma
  rintro ⟨n, σ⟩
  exact continuous_quot_mk.comp continuous_sigmaMk

/-- Postcomposition of a based cube by a continuous map. -/
def mapLoop {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : ContinuousMap A B) {n : ℕ} {x : A} (p : GenLoop (Fin n) A x) :
    GenLoop (Fin n) B (f x) :=
  ⟨f.comp p.1, fun y hy ↦ congrArg f (p.2 y hy)⟩

/-- Bijection on path components and on every positive homotopy group at every base point.
The group conditions are written on representatives of the homotopy classes. -/
def WeakHomotopyEquivalence {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : ContinuousMap A B) : Prop :=
  (∀ y : B, ∃ x : A, Joined (f x) y) ∧
  (∀ x x' : A, Joined (f x) (f x') → Joined x x') ∧
  ∀ (n : ℕ) (x : A),
    (∀ p q : GenLoop (Fin (n + 1)) A x,
      GenLoop.Homotopic (mapLoop f p) (mapLoop f q) → GenLoop.Homotopic p q) ∧
    (∀ q : GenLoop (Fin (n + 1)) B (f x),
      ∃ p : GenLoop (Fin (n + 1)) A x, GenLoop.Homotopic (mapLoop f p) q)

/-- The sequence with the same simplicial set and endomorphism at every step. -/
abbrev tower {X : SSet.{u}} (a : X ⟶ X) : ℕ ⥤ SSet.{u} :=
  Functor.ofSequence (X := fun _ ↦ X) (fun _ ↦ a)

/-- The colimit map induced by a morphism commuting with the tower endomorphisms. -/
noncomputable def towerMap {X Y : SSet.{u}} {a : X ⟶ X} {b : Y ⟶ Y} (f : X ⟶ Y)
    (h : a ≫ f = f ≫ b) : colimit (tower a) ⟶ colimit (tower b) :=
  colimMap (NatTrans.ofSequence (F := tower a) (G := tower b) (fun _ ↦ f) (by
    intro n
    simp only [tower, Functor.ofSequence_map_homOfLE_succ]
    exact h))

theorem main :
    ∀ (X Y : SSet.{u}) [X.IsConnected] [Y.IsConnected]
      (a : X ⟶ X) (b : Y ⟶ Y) (f : X ⟶ Y) [Mono a] [Mono b] [Mono f]
      (sq : IsPullback a f f b),
      WeakHomotopyEquivalence (realizationMap (towerMap f sq.w)) →
      WeakHomotopyEquivalence (realizationMap f) ∧
        ∀ n : ℕ, IsIso (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n) := by
  sorry

end OMA.S_mo_326644

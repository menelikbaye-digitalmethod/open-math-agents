import OMAStatements.S_mo_361098
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_361098.main := by
  rintro ⟨C, _, T₁, T₂, σ, X, Y, f, hf, hn⟩
  apply hn
  unfold OMA.S_mo_361098.Thunkable at hf ⊢
  have e1 : T₂.η.app X = T₁.η.app X ≫ σ.app X := (σ.app_η X).symm
  have e2 : T₂.η.app Y = T₁.η.app Y ≫ σ.app Y := (σ.app_η Y).symm
  have n1 : σ.app X ≫ T₂.map f = T₁.map f ≫ σ.app (T₁.obj Y) := (σ.naturality f).symm
  have n2 : T₁.map (T₁.η.app Y) ≫ σ.app (T₁.obj Y) = σ.app Y ≫ T₂.map (T₁.η.app Y) :=
    σ.naturality (T₁.η.app Y)
  rw [e1, e2, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% n1, ← reassoc_of% hf, reassoc_of% n2]


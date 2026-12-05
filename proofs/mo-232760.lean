import OMAStatements.S_mo_232760
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232760.main := by
  intro D hEI X Y φ hφ
  have hEq : Equivalence (fun y₁ y₂ : Y => ∀ x, φ x y₁ ↔ φ x y₂) :=
    ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm, fun h1 h2 x => (h1 x).trans (h2 x)⟩
  obtain ⟨Z, f, hf, hker⟩ := hEI _ hEq (D.definable_kernel φ hφ)
  have L : ∀ y x, (∃ y', f y' = f y ∧ φ x y') ↔ φ x y := by
    intro y x
    constructor
    · rintro ⟨y', hy', hx⟩
      exact ((hker y' y).2 hy' x).1 hx
    · intro h
      exact ⟨y, rfl, h⟩
  refine ⟨Z, Set.range f, fun x z => ∃ y, f y = z ∧ φ x y,
    D.definable_range f hf, D.definable_exists_preimage f φ hf hφ, ?_⟩
  intro y
  refine ⟨f y, ⟨⟨y, rfl⟩, fun x => (L y x).symm⟩, ?_⟩
  rintro z ⟨⟨y'', rfl⟩, h⟩
  have hE : ∀ x, φ x y ↔ φ x y'' := fun x => (h x).trans (L y'' x)
  exact ((hker y y'').1 hE).symm

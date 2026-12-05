import Mathlib
/-! # Parametrization of topological algebraic objects
https://mathoverflow.net/questions/451044

A nonarchimedean universal-algebra parametrization theorem. The operations may be arbitrary families of unary and binary operations (constants impose no restrictions). The hypotheses on the uniformity are an equivalence-entourage basis and uniform equicontinuity of a composition-closed family containing all elementary translations. The conclusion is a generating family of compatible real-valued ultrapseudometrics. -/
namespace OMA.S_mo_451044

def Compatible (A U B : Type*) (u : U → A → A) (b : B → A → A → A) (d : A → A → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ max (d x y) (d y z)) ∧
  (∀ i x y, d (u i x) (u i y) ≤ d x y) ∧
  (∀ i x y z w, d (b i x z) (b i y w) ≤ max (d x y) (d z w))

theorem main : ∀ (A U B : Type*) [UniformSpace A] (u : U → A → A) (b : B → A → A → A)
    (T : Set (A → A)), id ∈ T → (∀ f ∈ T, ∀ g ∈ T, f ∘ g ∈ T) →
    (∀ i, u i ∈ T) → (∀ i a, b i a ∈ T) → (∀ i a, (fun x => b i x a) ∈ T) →
    (∀ V ∈ uniformity A, ∃ r : Setoid A, {p : A × A | r.r p.1 p.2} ∈ uniformity A ∧ {p : A × A | r.r p.1 p.2} ⊆ V) →
    (∀ V ∈ uniformity A, {p : A × A | ∀ f ∈ T, (f p.1, f p.2) ∈ V} ∈ uniformity A) →
    ∃ D : Set (A → A → ℝ), (∀ d ∈ D, Compatible A U B u b d) ∧
    (uniformity A).HasBasis (fun q : (A → A → ℝ) × ℝ => q.1 ∈ D ∧ 0 < q.2)
      (fun q => {p | q.1 p.1 p.2 < q.2}) := by sorry
end OMA.S_mo_451044

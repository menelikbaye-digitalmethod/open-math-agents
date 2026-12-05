import Mathlib

/-!
# A weaker ball intersection property for a word metric

Source: https://mathoverflow.net/questions/478591 (Matt Zaremsky, CC BY-SA 4.0)

The group uses additive notation. The word metric is specified by the length of
a shortest word in a finite symmetric generating set. Diameter is represented
by a bound on all distances together with a pair attaining that bound.
The failure of the Helly property is witnessed by a finite family of balls.
-/

namespace OMA.S_mo_478591

def UsesGenerators {G : Type} (S : Finset G) (w : List G) : Prop :=
  ∀ x ∈ w, x ∈ S

def IsWordMetric {G : Type} [AddGroup G] (S : Finset G) (d : G → G → ℕ) : Prop :=
  ∀ x y,
    (∃ w : List G, UsesGenerators S w ∧ w.sum = -x + y ∧ w.length = d x y) ∧
    (∀ w : List G, UsesGenerators S w → w.sum = -x + y → d x y ≤ w.length)

def HasExample (G : Type) [AddGroup G] : Prop :=
  ∃ (S : Finset G) (d : G → G → ℕ),
    (∀ x ∈ S, -x ∈ S) ∧ IsWordMetric S d ∧
    (∃ n : ℕ, ∀ (T : Finset G) (D : ℕ), n < D →
      (∀ x ∈ T, ∀ y ∈ T, d x y ≤ D) →
      (∃ x ∈ T, ∃ y ∈ T, d x y = D) →
      ∃ g : G, (∀ s ∈ T, d g s ≤ D - 1) ∧ ∃ s₀ ∈ T, d g s₀ ≤ 1) ∧
    ∃ (k : ℕ) (c : Fin k → G) (r : Fin k → ℕ),
      (∀ i j, ∃ x : G, d x (c i) ≤ r i ∧ d x (c j) ≤ r j) ∧
      ¬ ∃ x : G, ∀ i, d x (c i) ≤ r i

theorem main : ∃ (G : Type) (group : AddGroup G), @HasExample G group := by
  sorry

end OMA.S_mo_478591

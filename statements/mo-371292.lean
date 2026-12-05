import Mathlib

/-!
# Subobject classifiers with a quantale structure
Source: https://mathoverflow.net/questions/371292

Example: the full category of countable sets and all functions. Monomorphisms
are injections, and their isomorphism classes over X are exactly subsets of X.
The countable object Bool with truth point true classifies them naturally.
The native multiplication on subobjects is intersection, making their complete
lattices commutative unital quantales. Pullback is inverse image and preserves
joins, multiplication, and unit. No extra structure is added to the objects.
This category is not a topos: the last clause rules out even the exponential
Bool^Nat. The example uses idempotent quantales (the question does not require
non-idempotent ones).
-/
namespace OMA.S_mo_371292

abbrev MonoFn {A X : Type} [Countable A] (m : A → X) :=
  ∀ (T : Type) [Countable T] (f g : T → A), m ∘ f = m ∘ g → f = g

theorem main :
  (∀ (A X : Type) [Countable A] [Countable X] (m : A → X), MonoFn m ↔ Function.Injective m) ∧
  (∀ (X : Type) [Countable X] (s : Set X), ∃ (A : Type) (_ : Countable A) (m : A → X), Function.Injective m ∧ Set.range m = s) ∧
  (∀ (A B X : Type) [Countable A] [Countable B] [Countable X] (m : A → X) (n : B → X), Function.Injective m → Function.Injective n → (Set.range m = Set.range n ↔ ∃ e : A ≃ B, n ∘ e = m)) ∧
  (∃ (χ : ∀ (X : Type) [Countable X], Set X ≃ (X → Bool)),
    (∀ (X : Type) [Countable X] (s : Set X), s = (χ X s) ⁻¹' {true}) ∧
    (∀ (X Y : Type) [Countable X] [Countable Y] (f : X → Y) (s : Set Y), χ X (f ⁻¹' s) = χ Y s ∘ f)) ∧
  (∀ (X : Type) [Countable X] (a b c : Set X), (a ∩ b) ∩ c = a ∩ (b ∩ c) ∧ a ∩ b = b ∩ a ∧ a ∩ Set.univ = a ∧ ∀ (S : Set (Set X)), a ∩ ⋃₀ S = ⋃₀ ((fun s => a ∩ s) '' S)) ∧
  (∀ (X Y : Type) [Countable X] [Countable Y] (f : X → Y) (a b : Set Y) (S : Set (Set Y)), f ⁻¹' (a ∩ b) = (f ⁻¹' a) ∩ (f ⁻¹' b) ∧ f ⁻¹' Set.univ = Set.univ ∧ f ⁻¹' (⋃₀ S) = ⋃₀ ((fun s => f ⁻¹' s) '' S)) ∧
  (∀ (E : Type) [Countable E] (ev : E → ℕ → Bool), ¬ Function.Surjective ev) := by sorry
end OMA.S_mo_371292

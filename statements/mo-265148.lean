import Mathlib

/-!
# Is the partition hypothesis necessary for the higher-dimensional Δ-system lemma?

Source: https://mathoverflow.net/questions/265148/higher-dimensional-delta-system-lemma
This states the affirmative direction asked about in dimensions at least two, for infinite
cardinals. The problem requires intersections for every pair, including unaligned pairs.
Credit: @ihor-sokoliuk
-/

namespace OMA.S_mo_265148

open Cardinal Ordinal
open scoped Cardinal

abbrev Points (μ : Cardinal.{0}) := μ.ord.ToType

def OnLevel {X : Type} (E : Set X) (d : ℕ) (u : Finset X) : Prop :=
  u.card = d ∧ (u : Set X) ⊆ E

/-- The ambient order isomorphism restricts to an isomorphism of the marked subsets. -/
def Carries {X : Type} [LinearOrder X] {a b : Set X} (e : a ≃o b)
    (p q : Set X) : Prop :=
  ∃ hp : p ⊆ a, q ⊆ b ∧ ∃ f : p ≃o q,
    ∀ x : p, (e ⟨x.1, hp x.2⟩).1 = (f x).1

def MarkedIso {X : Type} [LinearOrder X] (a p b q : Set X) : Prop :=
  ∃ e : a ≃o b, Carries e p q

/-- Total functions extend the given and enlarged families outside their specified levels.
Those values place no additional requirements on witnesses. -/
def Delta (d : ℕ) (κ μ : Cardinal.{0}) : Prop :=
  ∀ raw : Finset (Points μ) → Set (Points μ), (∀ u, u.card = d → #(raw u) ≤ κ) →
    ∃ E : Set (Points μ), #E = κ ∧ ∃ A : Finset (Points μ) → Set (Points μ),
      (∀ u, u.card ≤ d → #(A u) ≤ κ) ∧
      (∀ u, OnLevel E d u → raw u ⊆ A u) ∧
      (∀ u v, OnLevel E d u → OnLevel E d v →
        ∃ e : A u ≃o A v, Carries e u v ∧ Carries e (raw u) (raw v)) ∧
      (∀ u v, OnLevel E d u → OnLevel E d v → A u ∩ A v = A (u ∩ v)) ∧
      (∀ u v, OnLevel E d u → OnLevel E d v →
        ∀ s ⊆ u, ∀ t ⊆ v, MarkedIso (u : Set (Points μ)) s v t → MarkedIso (A u) (A s) (A v) (A t))

def Arrow (μ κ : Cardinal.{0}) (d : ℕ) (colors : Cardinal.{0}) : Prop :=
  ∀ c : Finset (Points μ) → Points colors,
    ∃ E : Set (Points μ), #E = κ ∧
      ∀ u v, OnLevel E d u → OnLevel E d v → c u = c v

theorem main :
    ∀ (d : ℕ) (κ μ : Cardinal.{0}), 2 ≤ d → ℵ₀ ≤ κ → κ < μ →
      Delta d κ μ → Arrow μ κ (2 * d) (2 ^ κ) := by
  sorry

end OMA.S_mo_265148


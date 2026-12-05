import Mathlib

/-!
# Lifting directional recurrence through a factor map

Ilkka Törmä, *Countable Sofic Shifts with a Periodic Direction*, Section 3,
Lemma 3. https://arxiv.org/abs/1809.03717

Under a factor map of shift spaces, a point uniformly recurrent in one
direction has a lift uniformly recurrent in that direction. If the source
is countable, the lift can be chosen periodic in that direction. Uniform
recurrence is expressed by minimality of the forward orbit closure.
-/

namespace OMA.S_arxiv_1809_03717

open Set Function

def shift {d : ℕ} {A : Type*} (v : Fin d → ℤ) (x : (Fin d → ℤ) → A) :
    (Fin d → ℤ) → A := fun p => x (p + v)

def shiftOn {d : ℕ} {A : Type*} (X : Set ((Fin d → ℤ) → A))
    (hX : ∀ v, MapsTo (shift v) X X) (v : Fin d → ℤ) (x : X) : X :=
  ⟨shift v x, hX v x.property⟩

def UniformlyRecurrent {A : Type*} [TopologicalSpace A] (f : A → A) (x : A) : Prop :=
  ∀ z ∈ closure (range fun n : ℕ => f^[n] x),
    closure (range fun n : ℕ => f^[n] z) = closure (range fun n : ℕ => f^[n] x)

theorem main :
    ∀ (d : ℕ) (A B : Type) [Finite A] [Finite B]
      [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B]
      (X : Set ((Fin d → ℤ) → A)) (Y : Set ((Fin d → ℤ) → B)),
      IsClosed X → IsClosed Y →
      ∀ (hX : ∀ v, MapsTo (shift v) X X) (hY : ∀ v, MapsTo (shift v) Y Y)
        (φ : X → Y), Continuous φ → Surjective φ →
        (∀ v, Semiconj φ (shiftOn X hX v) (shiftOn Y hY v)) →
        ∀ v (y : Y), UniformlyRecurrent (shiftOn Y hY v) y →
        ∃ x : X, φ x = y ∧ UniformlyRecurrent (shiftOn X hX v) x ∧
          (X.Countable → ∃ n : ℕ, 0 < n ∧ (shiftOn X hX v)^[n] x = x) := by
  sorry

end OMA.S_arxiv_1809_03717

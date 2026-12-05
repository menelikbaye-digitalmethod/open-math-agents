import Mathlib

namespace OMA.S_mo_165534

abbrev Point (n : ℕ) := Fin n → ℝ

def projection {n : ℕ} (v : Point n) (S : Set (Point n)) :=
  dotProduct v '' S

def grid {n : ℕ} (B : Fin n → Point n) (S : Set (Point n)) :=
  {x | ∀ i, dotProduct (B i) x ∈ projection (B i) S}

theorem main : ∀ (n N : ℕ) (S : Finset (Point n)), S.card = N →
    ∀ B : Fin n → Point n, Function.Injective (fun x : Point n => fun i => dotProduct (B i) x) →
    (∃ w : Point n, (grid B (S : Set (Point n))).InjOn (dotProduct w)) ∧
    ∀ (V : Set (Point n)), Set.range B ⊆ V →
      (∃ w ∈ V, (grid B S).InjOn (dotProduct w)) →
      {x : Point n | ∀ v ∈ V, dotProduct v x ∈ projection v S} = S := by
  sorry

end OMA.S_mo_165534

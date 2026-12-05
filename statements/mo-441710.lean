import Mathlib

namespace OMA.S_mo_441710

def FinitelyMeetable (C : Set (ℕ → ℕ)) : Prop :=
  ∀ (n : ℕ) (r : Fin n → ℕ),
    ∃ (m : ℕ) (hm : n ≤ m) (s : Fin m → ℕ),
      (∀ i : Fin n, s (Fin.castLE hm i) = r i) ∧
      ∀ f : ℕ → ℕ, (∀ i : Fin m, f i = s i) → f ∈ C

theorem main :
    ∀ (C : ℕ → Set (ℕ → ℕ)), (∀ i, FinitelyMeetable (C i)) →
    (⋂ i, C i).Nonempty ∧
    Cardinal.mk {f : ℕ → ℕ // ∀ i, f ∈ C i} = Cardinal.mk (ℕ → ℕ) := by
  sorry

end OMA.S_mo_441710

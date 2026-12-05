import Mathlib

namespace OMA.S_mo_64383

def HasPath {V : Type*} (E : V → V → Prop) (s : V) (X : Set V) : Prop :=
  ∃ p : ℕ → V, p 0 = s ∧ (∀ i, E (p i) (p (i+1))) ∧ ∀ i, p i ∈ X

abbrev Rejected {V : Type*} (N : Set (Set V)) (s : V) :=
  {U : Set V // s ∈ U ∧ U ∉ N}

def forbidden {V : Type*} {N : Set (Set V)} {s : V}
    (c : Rejected N s → V) (v : V) : Set V :=
  {w | ∃ U : Rejected N s, c U = v ∧ w ∈ U.val}

theorem main : ∀ (V : Type*) (N : Set (Set V)),
    (∃ (s : V) (E : V → V → Prop),
      (∀ v, ∃ w, E v w) ∧ ∀ X, X ∈ N ↔ HasPath E s X) ↔
    (∀ X ∈ N, ∀ Y, X ⊆ Y → Y ∈ N) ∧
    ∃ (s : V) (c : Rejected N s → V),
      (∀ U, c U ∈ U.val) ∧ (∀ v, ∃ w, w ∉ forbidden c v) ∧
      ∀ X ∈ N, ∃ T : Set V, T ⊆ X ∧ s ∈ T ∧
        ∀ v ∈ T, ∃ w ∈ T, w ∉ forbidden c v := by sorry

end OMA.S_mo_64383

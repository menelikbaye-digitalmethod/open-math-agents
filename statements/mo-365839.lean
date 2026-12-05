import Mathlib

namespace OMA.S_mo_365839

open Finset

def boundary (S : Finset ℕ) : Finset ℕ := S.filter fun n => n + 1 ∉ S

def Adjacent (S T : Finset ℕ) : Prop :=
  S ≠ T ∧ ∃ x ∈ S, ∃ y ∈ T, x ≤ y + 1 ∧ y ≤ x + 1

noncomputable def degree (C : Finset (Finset ℕ)) (S : Finset ℕ) : ℕ := by
  classical
  exact (C.filter (Adjacent S)).card

def Connected (D : Finset (Finset ℕ)) : Prop :=
  D.Nonempty ∧ ∀ U ⊆ D, U.Nonempty → (D \ U).Nonempty →
    ∃ S ∈ U, ∃ T ∈ D \ U, Adjacent S T

/-- The assumptions on the cover do not force a linear boundary, even with
minimum degree three. We use the translated ground set {0, ..., N - 1}. -/
theorem main :
    ∀ B : ℕ, ∃ N ≥ B, ∃ C : Finset (Finset ℕ),
      C.biUnion id = range N ∧
      (∀ S ∈ C, 2 ≤ S.card ∧ S.card ≤ 13 ∧ S.card < 2 * (boundary S).card) ∧
      (∀ p : ℕ, (C.filter fun S => p ∈ S).card ≤ 4) ∧
      (∀ S ∈ C, 3 ≤ degree C S) ∧
      ∀ D ⊆ C, Connected D → (boundary (D.biUnion id)).card ≤ 14 := by sorry

end OMA.S_mo_365839

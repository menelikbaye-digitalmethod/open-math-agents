import Mathlib

/-! A set-family where in each coloring, at least one set is single-colored.
https://mathoverflow.net/questions/289791 -/
namespace OMA.S_mo_289791
open Finset
abbrev V (k m : ℕ) := Fin (m * k)
def mono {α : Type*} (c : α → Bool) (A : Finset α) := ∃ b, ∀ x ∈ A, c x = b
def forces {α : Type*} (F : Finset (Finset α)) := ∀ c : α → Bool, ∃ A ∈ F, mono c A
noncomputable def edges (k m : ℕ) (T : Finset (V k m → Bool)) := by
  classical
  exact (univ.powersetCard k).filter (fun A => ∀ c ∈ T, ¬mono c A)
noncomputable def count (k m : ℕ) : ℤ := ∑ T ∈ (univ : Finset (V k m → Bool)).powerset,
  (-1)^T.card * (((edges k m T).card.choose m : ℕ) : ℤ)
noncomputable def answer (k : ℕ) := sInf {m : ℕ | count k m ≠ 0}
theorem main : ∀ k : ℕ, 1 ≤ k → IsLeast {m : ℕ | ∃ n, ∃ F : Finset (Finset (Fin n)),
    F.card = m ∧ (∀ A ∈ F, A.card = k) ∧ forces F} (answer k) := by sorry
end OMA.S_mo_289791

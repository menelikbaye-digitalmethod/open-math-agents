import Mathlib

/-!
# 0,1 solution to system of linear integer equations

Source: https://mathoverflow.net/questions/92470
Credit: @marcusbuffett
-/

namespace OMA.S_mo_92470

open scoped BigOperators

open Finset

def halfSplit (n : ℕ) : Fin (n / 2) ⊕ Fin (n - n / 2) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

def selectedSum {m n : ℕ} (A : Fin m → Fin n → ℕ) (x : Fin n → Bool) :
    Fin m → ℤ :=
  fun i => ∑ j, if x j then (A i j : ℤ) else 0

noncomputable def sums {m n : ℕ} (A : Fin m → Fin n → ℕ) :
    Finset (Fin m → ℤ) := by
  classical
  exact univ.image (selectedSum A)

theorem main : ∀ (m n B : ℕ) (A : Fin m → Fin n → ℕ) (b : Fin m → ℕ),
    (∀ i j, A i j ≤ B) → (∀ i, b i ≤ B) →
    let L := fun i j => A i (halfSplit n (Sum.inl j))
    let R := fun i j => A i (halfSplit n (Sum.inr j))
    let target := fun i => (b i : ℤ)
    (sums L).card ≤ 2 ^ (n / 2) ∧ (sums R).card ≤ 2 ^ (n - n / 2) ∧
    ((∃ x : Fin n → Bool, selectedSum A x = target) ↔
      ∃ y ∈ sums L, target - y ∈ sums R) := by
  sorry

end OMA.S_mo_92470

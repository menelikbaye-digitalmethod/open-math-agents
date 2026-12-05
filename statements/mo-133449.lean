import Mathlib

/-!
Source: https://mathoverflow.net/questions/133449
Credit: @joaonevess

The question asks: So what's the explicit matching/counting going on between
the $k$-cycle permutations and the $k$-step descents?

The sole answer orders the cycles of a permutation by the largest label
remaining, and uses the size of each cycle as the drop in the descent.
The permutation lives on the n ordered labels of Fin n. Its cycles are
the orbits of repeated application, including singleton orbits.
A descent is encoded by its positive drops in chronological order, of
total sum n. Its exact probability is the product of 1 divided by each
positive state before a drop. The theorem gives the unique descent of
each permutation, counts its steps by the number of cycles, and proves
that each specified descent has the probability of its permutation fiber
under the uniform distribution on the n! permutations. For n = 4 the three
two-step path probabilities evaluate to 1/12, 1/8 and 1/4, summing to 11/24.
-/

namespace OMA.S_mo_133449

open Equiv

noncomputable def orbit {α : Type} [Fintype α] (σ : Perm α) (a : α) : Finset α := by
  classical
  exact Finset.univ.filter (σ.SameCycle a)

noncomputable def cycleCount {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) : ℕ :=
  (Finset.univ.image (orbit σ)).card

noncomputable def follows : List ℕ → (α : Type) → [Fintype α] → [LinearOrder α] → Perm α → Prop
  | [], α, _, _, _ => IsEmpty α
  | d :: ds, α, _, _, σ => by
    classical
    exact ∃ a : α, (∀ x, x ≤ a) ∧ ∃ s : Finset α, s = orbit σ a ∧ s.card = d ∧
      ∃ h : ∀ x, σ x ∈ sᶜ ↔ x ∈ sᶜ, follows ds (↑(sᶜ : Finset α)) (σ.subtypePerm h)

def pathProb : ℕ → List ℕ → ℚ
  | _, [] => 1
  | n, d :: ds => (1 / (n : ℚ)) * pathProb (n - d) ds

theorem main : (∀ n (σ : Perm (Fin n)), ∃! ds : List ℕ, (∀ d ∈ ds, 0 < d) ∧
      ds.sum = n ∧ ds.length = cycleCount σ ∧ follows ds (Fin n) σ) ∧
    ∀ n (ds : List ℕ), (∀ d ∈ ds, 0 < d) → ds.sum = n →
      (Nat.card {σ : Perm (Fin n) // follows ds (Fin n) σ} : ℚ) / n.factorial =
        pathProb n ds := by
  sorry

end OMA.S_mo_133449

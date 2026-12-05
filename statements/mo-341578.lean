import Mathlib

/-!
# Perfect-matching duplication in the complete windy postman problem

Source: https://mathoverflow.net/questions/341578

The first question asks whether an optimum on a complete non-Eulerian graph always has
its repeated edges forming a perfect matching, with each of them traversed exactly twice.
A walk is given by its cyclic vertex sequence; the last step returns to the first vertex.
The cost is directional and the traversal count is undirected.
-/

open scoped BigOperators

namespace OMA.S_mo_341578

def target {n m : ℕ} (walk : Fin (m+1) → Fin n) (i : Fin (m+1)) : Fin n := walk (i + 1)

def count {n m : ℕ} (walk : Fin (m+1) → Fin n) (u v : Fin n) : ℕ :=
  (Finset.univ.filter (fun i => (walk i = u ∧ target walk i = v) ∨
    (walk i = v ∧ target walk i = u))).card

def tour {n m : ℕ} (walk : Fin (m+1) → Fin n) : Prop :=
  (∀ i, walk i ≠ target walk i) ∧ ∀ u v, u ≠ v → 0 < count walk u v

def cost {n m : ℕ} (c : Fin n → Fin n → ℝ) (walk : Fin (m+1) → Fin n) : ℝ :=
  ∑ i, c (walk i) (target walk i)

def matchingRepeat {n m : ℕ} (walk : Fin (m+1) → Fin n) : Prop :=
  (∀ u, ∃! v, u ≠ v ∧ 1 < count walk u v) ∧
    ∀ u v, u ≠ v → count walk u v ≤ 2

theorem main : ∀ (n : ℕ), 2 ≤ n → Even n → ∀ c : Fin n → Fin n → ℝ,
    (∀ u v, u ≠ v → 0 < c u v) → ∀ (m : ℕ) (walk : Fin (m+1) → Fin n),
      tour walk →
        (∀ (l : ℕ) (alt : Fin (l+1) → Fin n), tour alt → cost c walk ≤ cost c alt) →
        matchingRepeat walk := by
  sorry

end OMA.S_mo_341578

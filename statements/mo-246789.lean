import Mathlib
/-! # Need a graph theory problem with nontrivial faster approximation algorithm
https://mathoverflow.net/questions/246789

Use the diameter of a complete, positive integer weighted undirected graph whose weights satisfy the triangle inequality, in the random-access weight matrix model. A row scan takes linear time. On the unit matrix, an exact deterministic algorithm must inspect every unordered off-diagonal pair (otherwise the transcript does not certify its answer).
-/
namespace OMA.S_mo_246789
abbrev W (n : ℕ) := Fin n → Fin n → ℕ
def Valid {n} (w : W n) : Prop := (∀ i j, w i j = w j i) ∧ (∀ i j, w i j = 0 ↔ i = j) ∧ ∀ i j k, w i k ≤ w i j + w j k
def row {n} (w : W n) (s : Fin n) := Finset.univ.sup (w s)
def diam {n} (w : W n) := Finset.univ.sup (row w)
def unitW {n} : W n := fun i j => if i = j then 0 else 1
def mainCostCert {n} (Q : Finset (Fin n × Fin n)) := ∀ v : W n, Valid v → (∀ p ∈ Q, v p.1 p.2 = unitW p.1 p.2) → diam v = diam (@unitW n)
theorem main : ∀ n : ℕ, 2 ≤ n → (∀ (w : W n), Valid w → ∀ s, row w s ≤ diam w ∧ diam w ≤ 2 * row w s) ∧ (Valid (@unitW n) ∧ ∀ Q, mainCostCert Q → ∀ a b : Fin n, a ≠ b → (a,b) ∈ Q ∨ (b,a) ∈ Q) := by sorry
end OMA.S_mo_246789

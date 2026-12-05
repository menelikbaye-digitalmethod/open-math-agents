import Mathlib

/-!
# Existence of a 6-regular subgraph

Source: https://mathoverflow.net/questions/469713
Credit: @jarrettbranch

The question: *It's well known that any loopless graph G = (V,E) with average degree bigger than
2p − 2 and maximum degree at most 2p − 1 contains a p-regular subgraph for any prime power p. But
we don't know if it is true for all integers p. As an example or counterexample, I want to check
the case with p = 6.*

Conventions:
* As in the theorem for prime powers (Alon–Friedland–Kalai), graphs are finite loopless
  multigraphs. A multigraph on `Fin n` is a symmetric multiplicity function `m v w` with `m v v = 0`;
  the degree of `v` is `Σ_w m v w`.
* A `6`-regular subgraph is a sub-multigraph `m' ≤ m` with at least one edge in which every vertex
  has degree `0` or `6` (the vertices of degree `6` span it).
* For `p = 6`: average degree `> 10` means `Σ_v deg v > 10 n`; maximum degree at most `11`.
* `main` states the affirmative answer for `p = 6`.
-/

namespace OMA.S_mo_469713

/-- The degree of `v` in the multigraph `m`. -/
def deg {n : ℕ} (m : Fin n → Fin n → ℕ) (v : Fin n) : ℕ := ∑ w, m v w

/-- The question of mo-469713 for `p = 6`, in the affirmative. -/
theorem main : ∀ (n : ℕ) (m : Fin n → Fin n → ℕ), (∀ v w, m v w = m w v) → (∀ v, m v v = 0) →
    10 * n < ∑ v, deg m v → (∀ v, deg m v ≤ 11) →
    ∃ m' : Fin n → Fin n → ℕ, (∀ v w, m' v w = m' w v) ∧ (∀ v w, m' v w ≤ m v w) ∧
      (∃ v w, 0 < m' v w) ∧ ∀ v, deg m' v = 0 ∨ deg m' v = 6 := by
  sorry

end OMA.S_mo_469713

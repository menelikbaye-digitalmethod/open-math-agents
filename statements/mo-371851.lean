import Mathlib

/-!
# Largest number of simple paths between two vertices

Source: https://mathoverflow.net/questions/371851

Credit: @max-otc

Claim: for every k ≥ 1 with k ≠ 3 there is a finite simple graph G with f(G) = k, where f(G) is the maximum over pairs of distinct vertices u ≠ v of the number of simple paths from u to v.
Conventions: graphs are SimpleGraph (Fin n) for some n; paths are Walk.IsPath, so they are counted as walks with no repeated vertex.
Not stated here: the known fact that no graph has f(G) = 3. The question is whether any other value is missed, and the expected answer is no.
-/

namespace OMA.S_mo_371851

/-- f(G): the maximum over ordered pairs of distinct vertices (u, v) of the number of simple paths from u to v. -/
noncomputable def pathMax {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.offDiag : Finset (Fin n × Fin n)).sup
    (fun p => Set.ncard {w : G.Walk p.1 p.2 | w.IsPath})

theorem main : ∀ k : ℕ, 1 ≤ k → k ≠ 3 →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = k := by
  sorry

end OMA.S_mo_371851

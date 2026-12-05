import Mathlib

/-!
# When is a `k`-distance-transitive graph distance-transitive?

Source: https://mathoverflow.net/questions/362954
Credit: @petepp2

A finite connected graph is `k`-distance-transitive if its automorphism group acts transitively on
each set `D_δ = {(i, j) : d(i, j) = δ}` for `δ ∈ {0, …, k}`; for `k = diam(G)` these are the
distance-transitive graphs. Is it true that for `k` large enough every `k`-distance-transitive graph
is distance-transitive (or are there examples of arbitrarily large diameter that are
`(diam(G) - 1)`-distance-transitive but not distance-transitive)?

We state the first alternative with an absolute bound: there is `K` such that every finite
connected `K`-distance-transitive graph is distance-transitive.
-/

namespace OMA.S_mo_362954

/-- `G` is `k`-distance-transitive. -/
def KDistTrans {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ a b c d : Fin n, G.dist a b ≤ k → G.dist a b = G.dist c d →
    ∃ σ : G ≃g G, σ a = c ∧ σ b = d

/-- `G` is distance-transitive. -/
def DistTrans {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d : Fin n, G.dist a b = G.dist c d → ∃ σ : G ≃g G, σ a = c ∧ σ b = d

/-- MathOverflow 362954 (first alternative): for some `K`, every finite connected
`K`-distance-transitive graph is distance-transitive. -/
theorem main : ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    KDistTrans G K → DistTrans G := by
  sorry

end OMA.S_mo_362954

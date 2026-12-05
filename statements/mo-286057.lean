import Mathlib

/-!
# When is the union of a graph and a random permutation thereof connected?

Source: https://mathoverflow.net/questions/286057
-- Credit: @max-otc

Claim stated (the asker's intuition for part (a), which the answer of Aaron Meyerowitz
refutes: for the uniform distribution on a perfect matching, the probability of a component
with more than `0.9 n` vertices stays bounded away from `0`).

Setting: for each `n`, `Γ n` is a graph on `Fin n` in which every vertex lies on at least one
edge, and `w n` is a probability distribution on `Equiv.Perm (Fin n)` that is a "random
permutation in the weak sense": for every `k ≤ 100` (ordered, injective `k`-tuples), the
probability that a given `k`-tuple `a` is mapped to a given `k`-tuple `b` lies in the open
interval `((1-ε)/|Ω^(k)|, (1+ε)/|Ω^(k)|)`, where `|Ω^(k)| = n.descFactorial k` and `ε` is
very small (here: any `0 < ε < 1/100`).

The claim ("the answer to (a) is no"): the probability that `Γ ∪ Γ^π` has a connected
component with more than `0.9 n` vertices tends to `0` as `n → ∞`.

Conventions: `Γ^π` is `SimpleGraph.map π.toEmbedding Γ`; a "large connected component" is a set
`S` of more than `0.9 n` vertices that are pairwise reachable in `Γ ⊔ Γ^π`.
-/

namespace OMA.S_mo_286057

/-- The graph `Γ^π` to which `π` sends `Γ`. -/
def permGraph {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    SimpleGraph (Fin n) :=
  Γ.map π.toEmbedding

/-- `G` has a connected component with more than `0.9 n` vertices. -/
def HasLargeComponent {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), (9 / 10 : ℝ) * n < S.card ∧ ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v

open Classical in
theorem main : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
    ∀ (Γ : ∀ n : ℕ, SimpleGraph (Fin n)) (w : ∀ n : ℕ, Equiv.Perm (Fin n) → ℝ),
      (∀ n (v : Fin n), ∃ u, (Γ n).Adj v u) →
      (∀ n π, 0 ≤ w n π) →
      (∀ n, ∑ π, w n π = 1) →
      (∀ n k, 1 ≤ k → k ≤ 100 → k ≤ n →
        ∀ a b : Fin k → Fin n, Function.Injective a → Function.Injective b →
          (1 - ε) / (n.descFactorial k : ℝ) <
              ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (a i) = b i), w n π ∧
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (a i) = b i), w n π <
              (1 + ε) / (n.descFactorial k : ℝ)) →
      Filter.Tendsto
        (fun n : ℕ => ∑ π : Equiv.Perm (Fin n),
          if HasLargeComponent (Γ n ⊔ permGraph (Γ n) π) then w n π else 0)
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_286057

import Mathlib

/-!
# Linear bounds on treewidth in terms of excluded planar minors

Source: https://arxiv.org/abs/2402.17255
-- Credit: @max-otc

Claim (abstract): for an `n`-vertex graph `H` which is a disjoint union of `r` cycles,
`f(H) ≤ 3n/2 + O(r^2 log r)`, where `f(H)` is the least integer such that every graph with no
minor isomorphic to `H` has treewidth at most `f(H)`.

Reading: there is an absolute constant `C` such that for every `r ≥ 2` and every disjoint union
`H` of `r` cycles (lengths `ℓ i ≥ 3`, `n = ∑ ℓ i`), every finite graph `G` with no `H`-minor has
treewidth at most `3n/2 + C r^2 log r`. (`r ≥ 2` keeps `log r > 0`.)

Conventions:
* `cycUnion r ℓ` is the disjoint union of cycles of lengths `ℓ 0, ..., ℓ (r-1)`.
* `IsMinor H G`: `H` is a minor of `G`, via pairwise disjoint nonempty connected branch sets
  with an edge of `G` between the branch sets of every edge of `H`.
* `HasTreewidthLE G k`: `G` has a tree decomposition with all bags of size at most `k + 1`.
-/

namespace OMA.S_arxiv_2402_17255

/-- Disjoint union of cycles of lengths `ℓ 0, ..., ℓ (r-1)` (each length should be `≥ 3`). -/
def cycUnion (r : ℕ) (ℓ : Fin r → ℕ) : SimpleGraph (Σ i : Fin r, Fin (ℓ i)) :=
  SimpleGraph.fromRel fun x y =>
    x.1 = y.1 ∧ (x.2.val + 1) % ℓ x.1 = y.2.val

/-- `H` is a minor of `G`: branch sets are nonempty, connected, pairwise disjoint, and
adjacent vertices of `H` have adjacent branch sets. -/
def IsMinor {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ φ : V → Set W,
    (∀ v, (φ v).Nonempty) ∧
    (∀ v, (G.induce (φ v)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (φ u) (φ v)) ∧
    ∀ u v, H.Adj u v → ∃ a ∈ φ u, ∃ b ∈ φ v, G.Adj a b

/-- `G` has a tree decomposition of width at most `k` (all bags of size at most `k + 1`). -/
def HasTreewidthLE {W : Type} (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset W),
    T.IsTree ∧
    (∀ v, ∃ t, v ∈ bag t) ∧
    (∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
    (∀ v, (T.induce {t | v ∈ bag t}).Connected) ∧
    (∀ t, (bag t).card ≤ k + 1)

theorem main :
    ∃ C : ℝ, ∀ r : ℕ, 2 ≤ r → ∀ ℓ : Fin r → ℕ, (∀ i, 3 ≤ ℓ i) →
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)), ¬ IsMinor (cycUnion r ℓ) G →
        ∃ k : ℕ, HasTreewidthLE G k ∧
          (k : ℝ) ≤ 3 * ((∑ i, ℓ i : ℕ) : ℝ) / 2 + C * (r : ℝ) ^ 2 * Real.log r := by
  sorry

end OMA.S_arxiv_2402_17255

import Mathlib

/-!
# Maximally Edge-Connected Realizations and Kundu's $k$-factor Theorem

Source: https://arxiv.org/abs/2204.04299 (v2, 2023), James M. Shook, *Maximally Edge-Connected
Realizations and Kundu's k-factor Theorem*.
Credit: @lightsmite

The abstract mentions "a conjecture that strengthens the regular case of Kundu's k-factor
theorem"; the paper states it as Conjecture 1 (posed by Brualdi, 1978, and independently by
Busch, Ferrara, Hartke, Jacobson, Kaul and West, 2012), quoted:

"Conjecture 1. Some realization of a degree sequence (d1, . . . , dn) with even n has k
edge-disjoint 1-factors if and only if (d1 − k, . . . , dn − k) is graphic."

The paper notes that Seacrest proved it for k ≤ 5 and Busch et al. for dn ≥ n/2 + k − 2 and
d1 ≤ n/2 + 1; the paper itself gives a partial result for large k. It is open in general.

Formalization notes.
* The paper's definitions: a sequence of non-negative integers π = (d1, ..., dn) is a degree
  sequence (graphic) if some simple graph on vertices v1, ..., vn has deg(vi) = di; such a graph
  realizes π. Here a sequence is `d : Fin n → ℕ`, a realization is a `SimpleGraph (Fin n)` in
  which vertex `i` has exactly `d i` neighbours (`IsRealization`), and `IsGraphic d` says a
  realization exists. "Degree sequence" in the conjecture means `d` is graphic; this hypothesis
  is needed (e.g. (2, 2) is not graphic although (2 − 1, 2 − 1) is).
* (d1 − k, ..., dn − k) is a sequence of integers; being graphic requires its entries to be
  non-negative. Since `ℕ` subtraction truncates, the right side is stated as
  `(∀ i, k ≤ d i) ∧ IsGraphic (fun i => d i - k)`, where every subtraction is then exact.
* A 1-factor of `G` is a spanning subgraph in which every vertex has exactly one neighbour
  (a perfect matching); `k` edge-disjoint 1-factors are `k` such subgraphs `M i ≤ G` that are
  pairwise `Disjoint` in the lattice of simple graphs, i.e. share no edge.
* All `n` that are even are allowed, including `n = 0`, and all `k ≥ 0`, as in the source
  (the cases `n = 0` and `k = 0` are trivially true).
* The ordering of the sequence plays no role (the statement is invariant under permuting
  vertices), so no non-increasing assumption is made.
* Reading checked by brute force for n ∈ {2, 4, 6}: for every graphic d and every k, the
  maximum number of edge-disjoint perfect matchings over all realizations is ≥ k exactly when
  all d i ≥ k and d − k is graphic (no mismatch among the 6944 graphic sequences for n = 6).
-/

namespace OMA.S_arxiv_2204_04299

/-- `G` realizes the sequence `d`: vertex `i` of `G` has exactly `d i` neighbours. -/
def IsRealization {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, (G.neighborSet i).ncard = d i

/-- `d` is graphic (a degree sequence): some simple graph on `Fin n` realizes it. -/
def IsGraphic {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), IsRealization G d

/-- `M` is a 1-factor of `G`: a spanning subgraph of `G` in which every vertex has exactly one
neighbour. -/
def IsOneFactorOf {n : ℕ} (M G : SimpleGraph (Fin n)) : Prop :=
  M ≤ G ∧ ∀ v : Fin n, ∃! w : Fin n, M.Adj v w

/-- `G` has `k` pairwise edge-disjoint 1-factors. -/
def HasDisjointOneFactors {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ M : Fin k → SimpleGraph (Fin n),
    (∀ i, IsOneFactorOf (M i) G) ∧ Pairwise fun i j => Disjoint (M i) (M j)

/-- Conjecture 1 (Brualdi; Busch, Ferrara, Hartke, Jacobson, Kaul, West): for even `n`, some
realization of the degree sequence `d` has `k` edge-disjoint 1-factors if and only if
`(d 1 - k, ..., d n - k)` is graphic. -/
theorem main :
    ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d → ∀ k : ℕ,
      ((∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k) ↔
        ((∀ i, k ≤ d i) ∧ IsGraphic fun i => d i - k)) := by
  sorry

end OMA.S_arxiv_2204_04299

import Mathlib

/-!
# Turán numbers of tight linear forests (Wang and Yang, Conjecture 1.3)

Source: https://arxiv.org/abs/1812.01940
Authors: Jian Wang, Weihua Yang, "The Turán problem for a family of tight linear forests".

Conjecture 1.3 (quoted): "Let L_{n,k}^{(r)} be the family of all tight linear forests of order n
with k edges. For k > r and k ≡ 1 (mod r),
  ex_r(n; L_{n,k}^{(r)}) = max { binom(k+r-2, r), binom(n, r) - binom(n - (k-1)/r, r) }."

Formalization notes.
* An r-graph on n vertices is a finset `H` of r-element subsets of `Fin n`.
* A tight path with vertex sequence v_1, ..., v_m (m ≥ r, distinct vertices) has the edges
  {v_i, ..., v_{i+r-1}}, i = 1, ..., m-r+1; `windows r l` lists them, so it has
  `l.length + 1 - r` edges. A tight linear forest (paper: an r-graph whose components are
  tight paths or isolated vertices) is given by a list of vertex-disjoint tight paths
  (`P.flatten.Nodup`); isolated vertices carry no edges and fill the order up to n.
  `ContainsForest r k H` says that H contains a member of L_{n,k}^{(r)} as a subgraph.
* `ex r n k` is the largest number of edges of an r-graph on n vertices containing no
  member of L_{n,k}^{(r)} (an `sSup` of a set bounded by 2^n).
* The conjecture states no range of n. We assume `k + r - 1 ≤ n`, the least order for which
  L_{n,k}^{(r)} is nonempty (below it the formula exceeds binom(n, r) trivially), and
  `2 ≤ r` (r = 2 is the theorem of Ning and Wang that the conjecture generalizes).
  `(k - 1) / r` is natural-number division, exact since k ≡ 1 (mod r).
-/

namespace OMA.S_arxiv_1812_01940

/-- The edges of the tight path with vertex sequence `l`: its consecutive `r`-windows. -/
def windows {n : ℕ} (r : ℕ) (l : List (Fin n)) : List (Finset (Fin n)) :=
  (List.range (l.length + 1 - r)).map (fun i => ((l.drop i).take r).toFinset)

/-- `H` contains a tight linear forest with exactly `k` edges. -/
def ContainsForest {n : ℕ} (r k : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∃ P : List (List (Fin n)), P.flatten.Nodup ∧ (∀ p ∈ P, r ≤ p.length) ∧
    (P.map (fun p => p.length + 1 - r)).sum = k ∧ ∀ p ∈ P, ∀ e ∈ windows r p, e ∈ H

/-- The Turán number ex_r(n; L_{n,k}^{(r)}). -/
noncomputable def ex (r n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) ∧
    ¬ ContainsForest r k H ∧ H.card = m}

theorem main : ∀ r k n : ℕ, 2 ≤ r → r < k → k % r = 1 → k + r - 1 ≤ n →
    ex r n k = max (Nat.choose (k + r - 2) r)
      (Nat.choose n r - Nat.choose (n - (k - 1) / r) r) := by
  sorry

end OMA.S_arxiv_1812_01940

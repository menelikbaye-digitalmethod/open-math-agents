import Mathlib

/-!
# OEIS A359628: conjecture T(n,n-2) = A000435(n-1)*(n-2)

Source: https://oeis.org/A359628
Credit: @max-otc

Claim: for n > 2, T(n,n-2) = A000435(n-1)*(n-2), where T(n,k) is the maximum number of
connected endofunctions that are spanning subgraphs of a loopless digraph on n vertices
in which every vertex has out-degree k.
Conventions: a digraph is a map out : Fin n → Finset (Fin n) with v ∉ out v and card (out v) = k
(simple, loopless). An endofunction f is a subgraph if f v ∈ out v for all v. It is connected
if its underlying undirected graph is connected. A000435(m) is taken as
(number of connected endofunctions on m points) - m^(m-1), via the standard formula
sum_{k=1}^m m!/(m-k)! * m^(m-k-1) for the connected count (each term computed exactly in ℕ).
Not stated here: the other formulas and inequalities in the entry.
-/

namespace OMA.S_oeis_a359628

open Classical

/-- Underlying undirected graph of an endofunction. -/
def funGraph {n : ℕ} (f : Fin n → Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => f a = b)

/-- Number of connected endofunctions that are subgraphs of the digraph `out`. -/
noncomputable def countConn {n : ℕ} (out : Fin n → Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun f : Fin n → Fin n =>
    (∀ v, f v ∈ out v) ∧ (funGraph f).Connected)).card

/-- T(n,k): maximum over loopless digraphs with all out-degrees k of the count. -/
noncomputable def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun out : Fin n → Finset (Fin n) =>
    ∀ v, v ∉ out v ∧ (out v).card = k)).sup countConn

/-- A000435(m): connected endofunctions on m points minus m^(m-1). -/
def A000435 (m : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 1 m, m.descFactorial k * m ^ (m - k) / m) - m ^ (m - 1)

theorem main : ∀ n : ℕ, 2 < n → T n (n - 2) = A000435 (n - 1) * (n - 2) := by
  sorry

end OMA.S_oeis_a359628

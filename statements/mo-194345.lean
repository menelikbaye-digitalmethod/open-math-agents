import Mathlib

/-!
# Counting labelled graphs according to sets of size 3

Source: https://mathoverflow.net/questions/194345
Credit: @zarnab222-dev

G(n,e,t) is the number of labelled simple graphs with n vertices, e edges, and t sets of three
vertices which induce an odd number (1 or 3) of edges. The source states: by considering the graph
complement, G(n,e,t) = G(n, binom(n,2) - e, binom(n,3) - t). This states that identity for all n,
with labelled graphs being the simple graphs on Fin n, for 0 <= e <= binom(n,2) and
0 <= t <= binom(n,3) (outside that range natural subtraction would truncate). The number of edges
inside a vertex set s is the number of 2-element subsets of s whose two vertices are adjacent.
-/

namespace OMA.S_mo_194345

open Classical in
/-- The number of edges of G with both ends in s. -/
noncomputable def inner {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : ℕ :=
  ((s.powersetCard 2).filter (fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b)).card

/-- The number of edges of G. -/
noncomputable def numEdges {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := inner G Finset.univ

open Classical in
/-- The number of 3-element vertex sets inducing an odd number of edges. -/
noncomputable def oddTriples {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ.powersetCard 3).filter (fun s => Odd (inner G s))).card

open Classical in
/-- G(n,e,t). -/
noncomputable def count (n e t : ℕ) : ℕ :=
  (Finset.univ.filter (fun G : SimpleGraph (Fin n) => numEdges G = e ∧ oddTriples G = t)).card

theorem main : ∀ n e t : ℕ, e ≤ n.choose 2 → t ≤ n.choose 3 →
    count n e t = count n (n.choose 2 - e) (n.choose 3 - t) := by
  sorry

end OMA.S_mo_194345

import Mathlib

/-!
# Group of local complementation as a Coxeter group

Source: https://mathoverflow.net/questions/60401
Credit: @zarnab222-dev

The source considers the local complementations lc_i, i = 1, ..., n, acting on simple graphs
on n vertices, and asserts: After all these obey < lc_i | (lc_i lc_j)^(m_ij) = 1 > where
m_ij = {2,3,6}. This states that assertion for every n: for all vertices i, j there is
m in {2, 3, 6} such that (lc_i o lc_j)^m is the identity on all simple graphs on Fin n.
Local complementation at k replaces the subgraph induced on the neighbourhood of k by its
complement: in lc_k G, distinct x, y are adjacent iff exactly one of (x ~ y in G) and
(x ~ k and y ~ k in G) holds, which is the source's adjacency rule A_xy + A_xk A_yk mod 2
with zero diagonal.
-/

namespace OMA.S_mo_60401

/-- Local complementation of `G` at the vertex `k`. -/
def lc {n : ℕ} (k : Fin n) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ Xor (G.Adj x y) (G.Adj x k ∧ G.Adj y k)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [G.adj_comm y x, and_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main : ∀ n : ℕ, ∀ i j : Fin n, ∃ m ∈ ({2, 3, 6} : Finset ℕ),
    ∀ G : SimpleGraph (Fin n), (lc i ∘ lc j)^[m] G = G := by
  sorry

end OMA.S_mo_60401

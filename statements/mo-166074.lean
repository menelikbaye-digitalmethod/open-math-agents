import Mathlib

/-!
# A small unavoidable collection of subgraphs

Source: https://mathoverflow.net/questions/166074
Credit: @yhay81

The question asks for the smallest number `S(k,n)` of unlabeled graphs on `k` vertices such
that every simple graph on `n` vertices contains at least one of them as an induced subgraph,
and for the terminology and earliest references. As an example it states that `S(3,5) = 3`:
the empty graph, the triangle `K₃` and one more graph on three vertices form such a set.

Stated here: that example, `S(3,5) = 3`. A family of graphs on the vertex set `Fin 3` is
unavoidable for graphs on `Fin 5` when every simple graph on `Fin 5` has an induced copy of one
of them, that is, a graph embedding (`↪g`, which preserves and reflects adjacency) of one of them.
Listing isomorphic graphs more than once does not change the least size, so labeled graphs can be
used in place of unlabeled ones.

Not stated here: the values of `S(k,n)` for other `k` and `n`, the bound of an answer showing
that `S(k,n)` grows exponentially in `k` when `n` is about `2^(k/4)`, and the request for
terminology and references.
-/

namespace OMA.S_mo_166074

/-- A family `H` of `t` graphs on `k` vertices is unavoidable for graphs on `n` vertices if every
simple graph on `n` vertices contains one of them as an induced subgraph. -/
def Unavoidable (k n t : ℕ) (H : Fin t → SimpleGraph (Fin k)) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ i, Nonempty (H i ↪g G)

/-- `S(3,5) = 3`: the least size of an unavoidable family of graphs on three vertices for graphs
on five vertices is `3`. -/
theorem main :
    IsLeast {t : ℕ | ∃ H : Fin t → SimpleGraph (Fin 3), Unavoidable 3 5 t H} 3 := by
  sorry

end OMA.S_mo_166074

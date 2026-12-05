import Mathlib

/-! The 5-spread number of the McLaughlin graph (MathOverflow 193356). -/

namespace OMA.S_mo_193356

/-- A `k`-spread of `G`: a set of `k`-cliques of `G` that partitions the vertex set. -/
def IsSpread {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : Finset (Finset V)) : Prop :=
  (∀ C ∈ S, G.IsNClique k C) ∧ ∀ v : V, ∃! C, C ∈ S ∧ v ∈ C

/-- A partial `k`-resolution of `G`: a set of pairwise disjoint `k`-spreads of `G`
(two spreads are disjoint when they have no clique in common). -/
def IsPartialResolution {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (R : Finset (Finset (Finset V))) : Prop :=
  (∀ S ∈ R, IsSpread G k S) ∧ (R : Set (Finset (Finset V))).Pairwise Disjoint

/-- The `k`-spread number `s_k(G)`: the maximum cardinality of a partial `k`-resolution of `G`. -/
noncomputable def spreadNumber {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ R : Finset (Finset (Finset V)), IsPartialResolution G k R ∧ R.card = m}

/-- Felix Goldberg's question "Is `s_5(McL) = 7`?", where `McL` is the McLaughlin graph, the unique
strongly regular graph with parameters `(275, 112, 30, 56)`.
See https://mathoverflow.net/questions/193356. -/
theorem main :
    ∀ (G : SimpleGraph (Fin 275)) [DecidableRel G.Adj],
      G.IsSRGWith 275 112 30 56 → spreadNumber G 5 = 7 := by
  sorry

end OMA.S_mo_193356

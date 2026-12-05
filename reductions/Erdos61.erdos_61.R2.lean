import FormalConjectures.ErdosProblems.«61»

/-!
# Erdős Problem 61 (Erdős–Hajnal): an integer core over exponents `1/k`

The target asks, for every finite graph `H`, for a real `c > 0` with homogeneous sets of size at
least `n^c` in every `H`-free graph on `n` vertices. `H2` is the integer core, stated for graphs on
`Fin m`: a natural `k ≥ 1` such that eventually every `H`-free graph on `n` vertices has
`n ≤ α(G)^k` or `n ≤ ω(G)^k`. `H1` is the bridge: `(n^(1/k))^k = n`, so `k`-th roots give
`n^(1/k) ≤ α(G)` or `n^(1/k) ≤ ω(G)`. `main` transports a graph on any finite type to `Fin m` along
`Fintype.equivFin`; `H`-freeness is invariant under this relabelling.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos61_erdos_61_R2

open Filter SimpleGraph Real

/-- Bridge: the integer `k`-th power bounds give the real `n^(1/k)` Erdős–Hajnal bound
(for graphs on `Fin m`). -/
def H1 : Prop :=
  (∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
        (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k) →
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c)

/-- Integer core: for every graph `H` on `Fin m`, eventually every `H`-free graph on `n` vertices
has `n ≤ α(G)^k` or `n ≤ ω(G)^k`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k

theorem main : H1 → H2 → type_of% @Erdos61.erdos_61 := by
  intro h1 h2 α _ _ H
  obtain ⟨c, hc, hb⟩ := h1 h2 (Fintype.card α) (H.comap (Fintype.equivFin α).symm)
  refine ⟨c, hc, ?_⟩
  unfold Erdos61.IsErdosHajnalLowerBound at hb ⊢
  filter_upwards [hb] with n hn G hG
  apply hn G
  rintro ⟨g, hg⟩
  apply hG
  refine ⟨(Fintype.equivFin α).toEmbedding.trans g, ?_⟩
  ext x y
  have h := congrArg (fun K : SimpleGraph (Fin (Fintype.card α)) =>
    K.Adj (Fintype.equivFin α x) (Fintype.equivFin α y)) hg
  simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply] at h
  simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  exact Iff.of_eq h

end OMA.R_Erdos61_erdos_61_R2

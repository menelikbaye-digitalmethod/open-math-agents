import FormalConjectures.ErdosProblems.«813»

-- Reduction Erdos813.erdos_813.variants.upper.R2 of Erdős Problem 813 — upper
-- Credit: @palvimaki
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos813_erdos_813_variants_upper_R2

/-- A graph that is `(k + 1)`-clique-free has clique number at most `k`. -/
private theorem cliqueNum_le_of_cliqueFree {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.CliqueFree (k + 1)) : G.cliqueNum ≤ k := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hc : s.card = G.cliqueNum := hs.card_eq
  by_contra hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ s.card by omega)
  exact h t ⟨hs.isClique.subset hts, htc⟩

/-- If every 7-vertex graph without an independent 3-set and without a 4-clique contains `M`,
then every 4-clique-free graph `H` that does not contain `M` has a triangle in the complement
inside every set of 7 vertices. -/
private theorem everySevenHasTriangle_compl {n : ℕ} (M : SimpleGraph (Fin 7))
    (h1 : ∀ G : SimpleGraph (Fin 7), (∀ s : Finset (Fin 7), s.card = 3 → ¬ G.IsIndepSet s) →
      G.CliqueFree 4 → SimpleGraph.IsContained M G)
    {H : SimpleGraph (Fin n)} (hfree : H.CliqueFree 4) (hnot : ¬ SimpleGraph.IsContained M H) :
    Erdos813.EverySevenHasTriangle Hᶜ := by
  intro S hS
  by_contra hno
  push Not at hno
  -- No 3-subset of `S` is independent in `H`, since such a set would be a triangle of `Hᶜ`.
  have hnoi : ∀ t ⊆ S, ¬ H.IsNIndepSet 3 t := by
    intro t ht hti
    exact hno t ht (SimpleGraph.isNClique_compl _ |>.mpr hti)
  -- Transport `S` to `Fin 7` along an embedding `f`.
  obtain ⟨f, hmem⟩ : ∃ f : Fin 7 ↪ Fin n, ∀ x, f x ∈ S :=
    ⟨(S.equivFinOfCardEq hS).symm.toEmbedding.trans (Function.Embedding.subtype _),
      fun x => ((S.equivFinOfCardEq hS).symm x).2⟩
  have H7le : SimpleGraph.IsContained (H.comap f) H :=
    SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨f, le_rfl⟩
  have hnoi7 : ∀ s : Finset (Fin 7), s.card = 3 → ¬ (H.comap f).IsIndepSet s := by
    intro s hs hsind
    refine hnoi _ (fun x hx => ?_) ⟨?_, (Finset.card_map f).trans hs⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact hmem a
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hsind ha hb fun h => hxy (congrArg f h)
  exact hnot ((h1 _ hnoi7 (SimpleGraph.CliqueFree.comap H7le hfree)).trans H7le)

/--
The finite local lemma. It is Lemma 3.6 of Bucić and Sudakov (arXiv 2007.03667), where `M`
has the name `H7`. Write `M` for the Moser spindle on `Fin 7`: two copies of `K₄` minus an
edge that share one vertex `0` (the hub), plus the edge `(3, 6)` between the two vertices that
are not adjacent to the hub.
If a graph `G` on 7 vertices has no independent set of size 3 and no clique of size 4,
then `G` contains `M` as a subgraph. Brute force over all `2 ^ 21` graphs on 7 vertices
gives 9 isomorphism classes of such `G`, and each contains `M`.
-/
def H1 : Prop :=
  let E : Finset (Fin 7 × Fin 7) :=
    {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)}
  let M : SimpleGraph (Fin 7) :=
    { Adj := fun a b => a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  ∀ G : SimpleGraph (Fin 7),
    (∀ s : Finset (Fin 7), s.card = 3 → ¬ G.IsIndepSet s) → G.CliqueFree 4 →
    SimpleGraph.IsContained M G

/--
The construction, in the form of the complement. There are integers `q ≥ 3`, `C > 0` and `N₀`
such that for every `n ≥ N₀` there is a graph `H` on `n` vertices that is `K₄`-free, contains
no Moser spindle `M` as a subgraph, and whose independence number is at most `k` for a `k`
with `k ^ (2 * q) ≤ C * n ^ (q - 2)`, that is, `k = O(n ^ (1 / 2 - 1 / q))`.
This is the open part of the upper half of Erdős Problem 813. The condition on each set of 7
vertices in the reduction `Erdos813.erdos_813.variants.upper.R1` becomes two forbidden
subgraphs here.
-/
def H2 : Prop :=
  let E : Finset (Fin 7 × Fin 7) :=
    {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)}
  let M : SimpleGraph (Fin 7) :=
    { Adj := fun a b => a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  ∃ q : ℕ, 3 ≤ q ∧ ∃ C N₀ : ℕ, 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
    ∃ H : SimpleGraph (Fin n),
      H.CliqueFree 4 ∧ ¬ SimpleGraph.IsContained M H ∧
      ∃ k : ℕ, k ^ (2 * q) ≤ C * n ^ (q - 2) ∧ Hᶜ.CliqueFree (k + 1)

theorem main : H1 → H2 → type_of% @Erdos813.erdos_813.variants.upper := by
  intro h1 h2
  obtain ⟨q, hq, C, N₀, _hC, hH⟩ := h2
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have h2qR : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * q by omega)
  refine ⟨1 / (q : ℝ), one_div_pos.mpr hqR, Asymptotics.isBigO_iff.mpr
    ⟨(C : ℝ) ^ (1 / ((2 * q : ℕ) : ℝ)), Filter.eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩⟩⟩
  obtain ⟨H, hfree, hnot, k, hk, hkfree⟩ := hH n hn
  have tri : Erdos813.EverySevenHasTriangle Hᶜ :=
    everySevenHasTriangle_compl _ h1 hfree hnot
  have hmem : Hᶜ.cliqueNum ∈ {k : ℕ | ∃ G : SimpleGraph (Fin n),
      Erdos813.EverySevenHasTriangle G ∧ G.cliqueNum = k} := ⟨Hᶜ, tri, rfl⟩
  have hhn : Erdos813.h n ≤ k :=
    (Nat.sInf_le hmem).trans (cliqueNum_le_of_cliqueFree hkfree)
  -- The real inequality between `k`, `C` and `n`.
  have hkR : (k : ℝ) ^ ((2 * q : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((q - 2 : ℕ) : ℝ) := by
    simp only [Real.rpow_natCast]
    exact_mod_cast hk
  have e1 : ((q - 2 : ℕ) : ℝ) * (1 / ((2 * q : ℕ) : ℝ)) = 1 / 2 - 1 / (q : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have e2 : (((2 * q : ℕ) : ℝ) * (1 / ((2 * q : ℕ) : ℝ))) = 1 := by
    rw [one_div]
    exact mul_inv_cancel₀ (ne_of_gt h2qR)
  have hbound : ((k : ℝ) ^ ((2 * q : ℕ) : ℝ)) ^ (1 / ((2 * q : ℕ) : ℝ)) ≤
      ((C : ℝ) * (n : ℝ) ^ ((q - 2 : ℕ) : ℝ)) ^ (1 / ((2 * q : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg k) _) hkR
      (le_of_lt (one_div_pos.mpr h2qR))
  rw [← Real.rpow_mul (x := (k : ℝ)) (by positivity), Real.mul_rpow (Nat.cast_nonneg C)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Real.rpow_mul (x := (n : ℝ)) (by positivity),
    e1, e2, Real.rpow_one] at hbound
  have hnorm : ‖(Erdos813.h n : ℝ)‖ ≤
      (C : ℝ) ^ (1 / ((2 * q : ℕ) : ℝ)) * ‖(n : ℝ) ^ (1 / 2 - 1 / (q : ℝ))‖ := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact (by exact_mod_cast hhn : (Erdos813.h n : ℝ) ≤ (k : ℝ)).trans hbound
  exact hnorm

end OMA.R_Erdos813_erdos_813_variants_upper_R2

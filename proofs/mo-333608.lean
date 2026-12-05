import OMAStatements.S_mo_333608

/-!
Each perfect matching of a triangular prism uses a rung, since the
three vertices of the left triangle cannot be matched internally.
Putting the rung matching first leaves room for only one further
appearance of each rung, whereas five further matchings are required.
-/

open SimpleGraph

namespace TriangularPrism

private abbrev PrismVertex (n : ℕ) := Fin n ⊕ Fin n

private def rungs {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Sym2 (PrismVertex n)) :=
  {e | ∃ i : Fin n, e = s(Sum.inl i, Sum.inr (σ i))}

private def prism {n : ℕ} (σ : Equiv.Perm (Fin n)) : SimpleGraph (PrismVertex n) :=
  ((cycleGraph n).sum (cycleGraph n)) ⊔ fromEdgeSet (rungs σ)

private def ExtendsToFulkersonCover {V : Type} (G : SimpleGraph V) (rungEdges : Set (Sym2 V)) :
    Prop :=
  ∃ M : Fin 6 → G.Subgraph,
    (∀ i, (M i).IsPerfectMatching) ∧
    (M 0).edgeSet = rungEdges ∧
    ∀ e ∈ G.edgeSet, {i : Fin 6 | e ∈ (M i).edgeSet}.ncard = 2


private abbrev rung (a : Fin 3) : Sym2 (PrismVertex 3) := s(Sum.inl a, Sum.inr a)

private lemma rung_mem (a : Fin 3) : rung a ∈ rungs (Equiv.refl (Fin 3)) :=
  ⟨a, rfl⟩

private lemma rung_edge (a : Fin 3) : rung a ∈ (prism (Equiv.refl (Fin 3))).edgeSet := by
  exact Or.inr ⟨rung_mem a, by simp⟩

private lemma no_triangle_matching :
    ¬ ∃ f : Fin 3 → Fin 3, (∀ a, f (f a) = a) ∧ (∀ a, f a ≠ a) := by
  decide

private lemma uses_rung (M : (prism (Equiv.refl (Fin 3))).Subgraph)
    (hM : M.IsPerfectMatching) : ∃ a : Fin 3, rung a ∈ M.edgeSet := by
  by_contra! h
  have hmatch := Subgraph.isPerfectMatching_iff.mp hM
  have hleft (a : Fin 3) : ∃! b : Fin 3, M.Adj (.inl a) (.inl b) := by
    obtain ⟨b, hb, hu⟩ := hmatch (Sum.inl a)
    cases b with
    | inl b =>
      exact ⟨b, hb, fun c hc => Sum.inl.inj (hu (Sum.inl c) hc)⟩
    | inr b =>
      have hp := M.adj_sub hb
      change (prism (Equiv.refl (Fin 3))).Adj (Sum.inl a) (Sum.inr b) at hp
      rw [prism, SimpleGraph.sup_adj, fromEdgeSet_adj] at hp
      rcases hp with hsum | ⟨hrung, _⟩
      · simp [SimpleGraph.sum] at hsum
      · rcases hrung with ⟨c, hc⟩
        rw [Sym2.eq_iff] at hc
        have hac : a = c ∧ b = c := by simpa using hc
        have hab := hac.1.trans hac.2.symm
        subst b
        exact (h a hb).elim
  choose f hf hu using hleft
  exact no_triangle_matching ⟨f,
    fun a => (hu (f a) a (hf a).symm).symm,
    fun a he => (M.adj_sub (he ▸ hf a)).ne rfl⟩

private lemma no_triangular_prism_cover :
    ¬ ExtendsToFulkersonCover (prism (Equiv.refl (Fin 3))) (rungs (Equiv.refl (Fin 3))) := by
  classical
  rintro ⟨M, hM, h0, hcover⟩
  choose f hf using fun i : Fin 5 => uses_rung (M i.succ) (hM i.succ)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    let S : Set (Fin 6) := {k | rung (f i) ∈ (M k).edgeSet}
    have hS : S.ncard = 2 := hcover _ (rung_edge (f i))
    have hScard : S.toFinset.card = 2 := (Set.ncard_eq_toFinset_card' S).symm.trans hS
    have hsubset : ({0, i.succ, j.succ} : Finset (Fin 6)) ⊆ S.toFinset := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · apply Set.mem_toFinset.mpr
        change rung (f i) ∈ (M 0).edgeSet
        rw [h0]
        exact rung_mem (f i)
      · exact Set.mem_toFinset.mpr (hf i)
      · apply Set.mem_toFinset.mpr
        change rung (f i) ∈ (M j.succ).edgeSet
        rw [hij]
        exact hf j
    have hc := Finset.card_le_card hsubset
    have hsucc : i.succ ≠ j.succ := fun eq => hne (Fin.succ_injective _ eq)
    rw [hScard] at hc
    simp [hsucc, Ne.symm (Fin.succ_ne_zero i), Ne.symm (Fin.succ_ne_zero j)] at hc
  have hc := Fintype.card_le_of_injective f hinj
  simp at hc

end TriangularPrism

open TriangularPrism in
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_mo_333608.main) := by
  change ¬ (∀ (n : ℕ), 3 ≤ n → ∀ σ : Equiv.Perm (Fin n),
    ExtendsToFulkersonCover (prism σ) (rungs σ))
  intro h
  exact no_triangular_prism_cover (h 3 le_rfl (Equiv.refl (Fin 3)))


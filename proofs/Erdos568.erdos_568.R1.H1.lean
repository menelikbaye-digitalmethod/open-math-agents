import OMAReductions.R_Erdos568_erdos_568_R1

/-!
# Step H1 of the reduction Erdos568.erdos_568.R1

Induction on the two clique sizes, partitioning a finite vertex set around one vertex, makes the set defining
`graphRamsey G H` nonempty, and restricting a colouring along `Fin.castLE` makes it upward closed,
so `graphRamsey G H ≤ M` gives the Ramsey alternative on `Fin M`. With `C₁ = ⌈c₁⌉₊` and
`C₂ = ⌈c₂⌉₊` this turns the tree and clique bounds into the embedding hypotheses of H2 for `G`
transported to `Fin (card V)`. The constant `C₀` of H2 then puts `C₀` times the number of adjacent
pairs `a < b` of `H` into the Ramsey set, and that count is at most `|E(H)|`.
-/

open scoped Classical

namespace E568

open SimpleGraph

/-- A clique inside a specified part of the vertex set. -/
private def Has {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : Finset V) :=
  ∃ T ⊆ S, G.IsNClique k T

private theorem grow {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k}
    {S T : Finset V} {v : V} (hv : v ∈ S) (sub : T ⊆ S) (adj : ∀ x ∈ T, G.Adj v x) :
    Has G k T → Has G (k+1) S := by
  rintro ⟨U, hu, clique⟩
  exact ⟨insert v U, Finset.insert_subset hv (hu.trans sub), clique.insert (fun x hx => adj x (hu hx))⟩

private theorem lift_clique {V : Type*} {G : SimpleGraph V} {k} {S T : Finset V}
    (sub : S ⊆ T) : Has G k S → Has G k T :=
  fun ⟨U, hu, hc⟩ => ⟨U, hu.trans sub, hc⟩

private theorem finite_bound (k l : ℕ) : ∃ N, ∀ {V : Type} (G : SimpleGraph V)
    (S : Finset V), N ≤ S.card → Has G k S ∨ Has Gᶜ l S := by
  classical
  induction k generalizing l with
  | zero => exact ⟨0, fun G S _ => Or.inl ⟨∅, Finset.empty_subset _, by simp⟩⟩
  | succ k ih =>
    induction l with
    | zero => exact ⟨0, fun G S _ => Or.inr ⟨∅, Finset.empty_subset _, by simp⟩⟩
    | succ l ihl =>
      obtain ⟨m, redBound⟩ := ih (l+1)
      obtain ⟨n, blueBound⟩ := ihl
      refine ⟨m+n+1, fun {V} G S size => ?_⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
      let R := (S.erase v).filter (G.Adj v)
      let B := (S.erase v).filter (fun w => ¬ G.Adj v w)
      have rsub : R ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have bsub : B ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      by_cases large : m ≤ R.card
      · exact (redBound G R large).imp
          (grow hv rsub (fun w hw => (Finset.mem_filter.1 hw).2)) (lift_clique rsub)
      · have sum : R.card + B.card = (S.erase v).card := Finset.card_filter_add_card_filter_not _
        have er := Finset.card_erase_of_mem hv
        exact (blueBound G B (by omega)).imp (lift_clique bsub) (grow hv bsub (by
          intro w hw
          obtain ⟨he, hn⟩ := Finset.mem_filter.1 hw
          exact ⟨(Finset.mem_erase.1 he).1.symm, hn⟩))

/-- Any graph on `α` is contained in the complete graph on `Fin (card α)`. -/
lemma le_complete {α : Type*} [Fintype α] (G : SimpleGraph α) :
    G.IsContained (completeGraph (Fin (Fintype.card α))) :=
  ⟨⟨⟨Fintype.equivFin α, fun {u v} h => by
      simpa [completeGraph, top_adj] using (Fintype.equivFin α).injective.ne h.ne⟩,
    (Fintype.equivFin α).injective⟩⟩

/-- Finiteness of graph Ramsey numbers. -/
lemma ramsey_finite {α β : Type*} [Fintype α] [Fintype β] (G : SimpleGraph α)
    (H : SimpleGraph β) :
    ∃ N, ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ := by
  obtain ⟨N, hN⟩ := finite_bound (Fintype.card α) (Fintype.card β)
  refine ⟨N, fun C => ?_⟩
  rcases hN C Finset.univ (by simp) with ⟨T, -, hT⟩ | ⟨T, -, hT⟩
  · exact Or.inl ((le_complete G).trans ((not_cliqueFree_iff_top_isContained _).mp (fun h => h T hT)))
  · exact Or.inr ((le_complete H).trans ((not_cliqueFree_iff_top_isContained _).mp (fun h => h T hT)))

lemma ramsey_up {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) {N M : ℕ} (hNM : N ≤ M)
    (h : ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ) :
    ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ H.IsContained Cᶜ := by
  intro C
  let f : Fin N ↪ Fin M := Fin.castLEEmb hNM
  rcases h (C.comap f) with hG | hH
  · exact Or.inl (hG.trans (Embedding.comap f C).isContained)
  · right
    have hc : (C.comap f)ᶜ = Cᶜ.comap f := by
      ext x y
      simp [compl_adj, comap_adj, f.injective.ne_iff]
    rw [hc] at hH
    exact hH.trans (Embedding.comap f Cᶜ).isContained

lemma ramsey_of_le {α β : Type*} [Fintype α] [Fintype β] (G : SimpleGraph α)
    (H : SimpleGraph β) {M : ℕ} (hle : graphRamsey G H ≤ M) :
    ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ H.IsContained Cᶜ := by
  have hmem : graphRamsey G H ∈
      {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ} :=
    Nat.sInf_mem (ramsey_finite G H)
  exact ramsey_up G H hle hmem

lemma sym2_inj_of_lt {α : Type*} [LinearOrder α] {a b c d : α} (hab : a < b) (hcd : c < d)
    (h : s(a, b) = s(c, d)) : (a, b) = (c, d) := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · subst h1; subst h2
    exact absurd (hab.trans hcd) (lt_irrefl _)

lemma pairs_le_univ (n : ℕ) (H : SimpleGraph (Fin n)) :
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card ≤
      H.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun e : Fin n × Fin n => s(e.1, e.2))
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    exact (SimpleGraph.mem_edgeSet H).mpr he.2
  · intro e he e' he' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    exact sym2_inj_of_lt he.1 he'.1 heq

end E568

open SimpleGraph E568 in
theorem OMA.solution : OMA.R_Erdos568_erdos_568_R1.H1 := by
  intro h2 V _ G ⟨c₁, hc₁, htree⟩ ⟨c₂, hc₂, hclique⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  -- a copy of `G` gives the injective homomorphism of `G'`
  have toF : ∀ {N : ℕ} (C : SimpleGraph (Fin N)), G.IsContained C →
      ∃ f : Fin (Fintype.card V) → Fin N, Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v) := by
    intro N C ⟨φ⟩
    refine ⟨fun i => φ (e.symm i), φ.injective.comp e.symm.injective, fun u v h => ?_⟩
    exact φ.toHom.map_adj h
  have hyp1 : ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin (Fintype.card V) → Fin (C₁ * n), Function.Injective f ∧
          ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧
          ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v)) := by
    refine ⟨⌈c₁⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc₁).ne', ?_⟩
    intro n T hT C
    have hle : graphRamsey G T ≤ ⌈c₁⌉₊ * n := by
      have h1 := htree n T hT
      have h2 : c₁ * n ≤ (⌈c₁⌉₊ : ℝ) * n :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil c₁) (Nat.cast_nonneg n)
      exact_mod_cast h1.trans h2
    rcases ramsey_of_le G T hle C with hG | hT
    · exact Or.inl (toF C hG)
    · obtain ⟨ψ⟩ := hT
      refine Or.inr ⟨ψ, ψ.injective, fun u v h => ?_⟩
      have := ψ.toHom.map_adj h
      rw [compl_adj] at this
      exact this.2
  have hyp2 : ∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin (Fintype.card V) → Fin (C₂ * n ^ 2), Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v) := by
    refine ⟨⌈c₂⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc₂).ne', ?_⟩
    intro n C
    have hle : graphRamsey G (completeGraph (Fin n)) ≤ ⌈c₂⌉₊ * n ^ 2 := by
      have h1 := hclique n
      have h2 : c₂ * (n : ℝ) ^ 2 ≤ (⌈c₂⌉₊ : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil c₂) (by positivity)
      exact_mod_cast h1.trans h2
    rcases ramsey_of_le G (completeGraph (Fin n)) hle C with hG | hK
    · exact Or.inl (toF C hG)
    · obtain ⟨ψ⟩ := hK
      refine Or.inr ⟨Finset.univ.map ⟨ψ, ψ.injective⟩, by simp, ?_⟩
      intro u hu v hv huv
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv
      have hab : a ≠ b := fun h => huv (by rw [h])
      have := ψ.toHom.map_adj (show (completeGraph (Fin n)).Adj a b from hab)
      rw [compl_adj] at this
      exact this.2
  obtain ⟨C₀, hC₀, hmain⟩ := h2 (Fintype.card V) G' hyp1 hyp2
  refine ⟨C₀, by exact_mod_cast hC₀, ?_⟩
  intro n H inst hdeg
  have hiso : ∀ v : Fin n, ∃ w, H.Adj v w := fun v =>
    (H.degree_pos_iff_exists_adj v).mp (hdeg v)
  clear hdeg inst
  have hmem : graphRamsey G H ≤
      C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card := by
    apply Nat.sInf_le
    intro C
    rcases hmain n H hiso C with ⟨f, hf, hfa⟩ | ⟨g, hg, hga⟩
    · left
      refine ⟨⟨⟨fun x => f (e x), fun {u v} h => hfa _ _ ?_⟩, hf.comp e.injective⟩⟩
      simpa [G'] using h
    · right
      refine ⟨⟨⟨g, fun {u v} h => ?_⟩, hg⟩⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨hg.ne h.ne, hga u v h⟩
  exact_mod_cast hmem.trans (Nat.mul_le_mul_left C₀ (pairs_le_univ n H))

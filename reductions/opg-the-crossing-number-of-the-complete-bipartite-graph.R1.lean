import OMAStatements.S_opg_the_crossing_number_of_the_complete_bipartite_graph

-- Reduction opg-the-crossing-number-of-the-complete-bipartite-graph.R1 of The Crossing Number of the Complete Bipartite Graph
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: for m <= n there is a good drawing of K_{m,n} (vertices Fin m + Fin n, edges Fin m x Fin n,
--     arcs = continuous injective maps of [0,1]) with exactly Z(m,n) crossing pairs (upper bound).
-- H2: for 3 <= m <= n every such good drawing has at least Z(m,n) crossing pairs (lower bound).
-- main proves the symmetry cr(K_{m,n}) = cr(K_{n,m}) (reversing every arc), the trivial lower bound
-- for m <= 2 (Z = 0), and the sInf glue.

namespace OMA.R_opg_the_crossing_number_of_the_complete_bipartite_graph_R1

open Classical in
def H1 : Prop := ∀ m n : ℕ, m ≤ n →
  ∃ (pos : Fin m ⊕ Fin n → EuclideanSpace ℝ (Fin 2))
    (arc : Fin m × Fin n → unitInterval → EuclideanSpace ℝ (Fin 2)),
    Function.Injective pos ∧ (∀ e, Continuous (arc e)) ∧ (∀ e, Function.Injective (arc e)) ∧
    (∀ e, arc e 0 = pos (Sum.inl e.1)) ∧ (∀ e, arc e 1 = pos (Sum.inr e.2)) ∧
    (∀ e v, v ≠ Sum.inl e.1 → v ≠ Sum.inr e.2 → pos v ∉ Set.range (arc e)) ∧
    (∀ e e', e ≠ e' → e.1 = e'.1 → Set.range (arc e) ∩ Set.range (arc e') = {pos (Sum.inl e.1)}) ∧
    (∀ e e', e ≠ e' → e.2 = e'.2 → Set.range (arc e) ∩ Set.range (arc e') = {pos (Sum.inr e.2)}) ∧
    (∀ e e', ¬ (e.1 = e'.1 ∨ e.2 = e'.2) → (Set.range (arc e) ∩ Set.range (arc e')).Subsingleton) ∧
    (∀ p, p ∉ Set.range pos → ∀ e₁ e₂ e₃, p ∈ Set.range (arc e₁) → p ∈ Set.range (arc e₂) →
      p ∈ Set.range (arc e₃) → e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃) ∧
    (Finset.univ.filter fun q : (Fin m × Fin n) × (Fin m × Fin n) =>
      ¬ (q.1.1 = q.2.1 ∨ q.1.2 = q.2.2) ∧ (Set.range (arc q.1) ∩ Set.range (arc q.2)).Nonempty).card / 2
      = (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)

open Classical in
def H2 : Prop := ∀ m n : ℕ, 3 ≤ m → m ≤ n →
  ∀ (pos : Fin m ⊕ Fin n → EuclideanSpace ℝ (Fin 2))
    (arc : Fin m × Fin n → unitInterval → EuclideanSpace ℝ (Fin 2)),
    Function.Injective pos → (∀ e, Continuous (arc e)) → (∀ e, Function.Injective (arc e)) →
    (∀ e, arc e 0 = pos (Sum.inl e.1)) → (∀ e, arc e 1 = pos (Sum.inr e.2)) →
    (∀ e v, v ≠ Sum.inl e.1 → v ≠ Sum.inr e.2 → pos v ∉ Set.range (arc e)) →
    (∀ e e', e ≠ e' → e.1 = e'.1 → Set.range (arc e) ∩ Set.range (arc e') = {pos (Sum.inl e.1)}) →
    (∀ e e', e ≠ e' → e.2 = e'.2 → Set.range (arc e) ∩ Set.range (arc e') = {pos (Sum.inr e.2)}) →
    (∀ e e', ¬ (e.1 = e'.1 ∨ e.2 = e'.2) → (Set.range (arc e) ∩ Set.range (arc e')).Subsingleton) →
    (∀ p, p ∉ Set.range pos → ∀ e₁ e₂ e₃, p ∈ Set.range (arc e₁) → p ∈ Set.range (arc e₂) →
      p ∈ Set.range (arc e₃) → e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃) →
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
    (Finset.univ.filter fun q : (Fin m × Fin n) × (Fin m × Fin n) =>
      ¬ (q.1.1 = q.2.1 ∨ q.1.2 = q.2.2) ∧ (Set.range (arc q.1) ∩ Set.range (arc q.2)).Nonempty).card / 2

open OMA.S_opg_the_crossing_number_of_the_complete_bipartite_graph

lemma range_swap {m n : ℕ} (D : Drawing m n) (e : Fin n × Fin m) :
    Set.range (fun t => D.arc e.swap (unitInterval.symm t)) = Set.range (D.arc e.swap) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, by simp⟩

open Classical in
lemma exists_swap {m n : ℕ} (D : Drawing m n) : ∃ D' : Drawing n m, D'.crossings = D.crossings := by
  refine ⟨{
    pos := D.pos ∘ Sum.swap
    pos_inj := D.pos_inj.comp Sum.swap_leftInverse.injective
    arc := fun e t => D.arc e.swap (unitInterval.symm t)
    arc_cont := fun e => (D.arc_cont e.swap).comp unitInterval.continuous_symm
    arc_inj := by
      intro e t t' h
      have h1 := D.arc_inj e.swap h
      have h2 := congrArg unitInterval.symm h1
      simpa using h2
    arc_zero := by
      intro e
      show D.arc e.swap (unitInterval.symm 0) = D.pos (Sum.inr e.1)
      rw [unitInterval.symm_zero]
      exact D.arc_one e.swap
    arc_one := by
      intro e
      show D.arc e.swap (unitInterval.symm 1) = D.pos (Sum.inl e.2)
      rw [unitInterval.symm_one]
      exact D.arc_zero e.swap
    no_vertex := by
      intro e v hv1 hv2
      rw [range_swap]
      apply D.no_vertex e.swap v.swap
      · intro h
        apply hv2
        have h5 := congrArg Sum.swap h
        simpa using h5
      · intro h
        apply hv1
        have h5 := congrArg Sum.swap h
        simpa using h5
    adjacent_meet := by
      intro e e' hne h1
      rw [range_swap, range_swap]
      exact D.adjacent_meet' e.swap e'.swap (fun h => hne (Prod.swap_injective h)) h1
    adjacent_meet' := by
      intro e e' hne h1
      rw [range_swap, range_swap]
      exact D.adjacent_meet e.swap e'.swap (fun h => hne (Prod.swap_injective h)) h1
    nonadjacent_meet := by
      intro e e' hadj
      rw [range_swap, range_swap]
      apply D.nonadjacent_meet e.swap e'.swap
      intro h
      apply hadj
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    no_triple := by
      intro p hp e₁ e₂ e₃ h1 h2 h3
      rw [range_swap] at h1 h2 h3
      have hp' : p ∉ Set.range D.pos := by
        rintro ⟨v, hv⟩
        apply hp
        refine ⟨v.swap, ?_⟩
        rw [Function.comp_apply, Sum.swap_swap]
        exact hv
      rcases D.no_triple p hp' e₁.swap e₂.swap e₃.swap h1 h2 h3 with h | h | h
      · left
        exact Prod.swap_injective h
      · right
        left
        exact Prod.swap_injective h
      · right
        right
        exact Prod.swap_injective h }, ?_⟩
  unfold Drawing.crossings
  have key : ∀ a b : ℕ, a = b → a / 2 = b / 2 := by
    intro a b h
    rw [h]
  apply key
  have hA : ∀ p : (Fin n × Fin m) × (Fin n × Fin m),
      Adjacent p.1 p.2 ↔ Adjacent p.1.swap p.2.swap := by
    intro p
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
  apply Finset.card_bij (fun p _ => (p.1.swap, p.2.swap))
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := hp.2
    simp only [range_swap] at h
    rw [hA] at h
    exact h
  · intro p _ q _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Prod.swap_injective h1) (Prod.swap_injective h2)
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(q.1.swap, q.2.swap), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨?_, ?_⟩
      swap
      · rw [range_swap, range_swap]
        simpa using hq.2.2
      intro h
      apply hq.2.1
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    · simp

lemma crK_comm (m n : ℕ) : crK m n = crK n m := by
  unfold crK
  have hr : Set.range (Drawing.crossings (m := m) (n := n)) =
      Set.range (Drawing.crossings (m := n) (n := m)) := by
    ext k
    constructor
    · rintro ⟨D, rfl⟩
      exact exists_swap D
    · rintro ⟨D, rfl⟩
      exact exists_swap D
  rw [hr]

lemma crK_eq_of_core {m n k : ℕ} (hU : ∃ D : Drawing m n, D.crossings = k)
    (hL : ∀ D : Drawing m n, k ≤ D.crossings) : crK m n = k := by
  unfold crK
  obtain ⟨D, hD⟩ := hU
  apply le_antisymm
  · exact Nat.sInf_le ⟨D, hD⟩
  · apply le_csInf
    · exact ⟨k, D, hD⟩
    · rintro _ ⟨D', rfl⟩
      exact hL D'

open Classical in
lemma crossings_eq {m n : ℕ} (D : Drawing m n) : D.crossings =
    (Finset.univ.filter fun q : (Fin m × Fin n) × (Fin m × Fin n) =>
      ¬ (q.1.1 = q.2.1 ∨ q.1.2 = q.2.2) ∧
        (Set.range (D.arc q.1) ∩ Set.range (D.arc q.2)).Nonempty).card / 2 := by
  unfold Drawing.crossings Adjacent
  congr 2
  exact Finset.filter_congr_decidable _ _ _

lemma le_of_small {m n : ℕ} (hm : m ≤ 2) (D : Drawing m n) :
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤ D.crossings := by
  have : (m - 1) / 2 = 0 := by omega
  rw [this]
  simp

lemma core (h1 : H1) (h2 : H2) (m n : ℕ) (hmn : m ≤ n) :
    crK m n = (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) := by
  apply crK_eq_of_core
  · obtain ⟨pos, arc, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h1 m n hmn
    refine ⟨⟨pos, a1, arc, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, ?_⟩
    rw [crossings_eq]
    exact a11
  · intro D
    by_cases hm : m ≤ 2
    · exact le_of_small hm D
    · rw [crossings_eq]
      exact h2 m n (by omega) hmn D.pos D.arc D.pos_inj D.arc_cont D.arc_inj D.arc_zero D.arc_one
        D.no_vertex D.adjacent_meet D.adjacent_meet' D.nonadjacent_meet D.no_triple

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_crossing_number_of_the_complete_bipartite_graph.main := by
  intro h1 h2 m n
  rcases le_total m n with hmn | hnm
  · exact core h1 h2 m n hmn
  · rw [crK_comm m n, core h1 h2 n m hnm]
    ring

end OMA.R_opg_the_crossing_number_of_the_complete_bipartite_graph_R1

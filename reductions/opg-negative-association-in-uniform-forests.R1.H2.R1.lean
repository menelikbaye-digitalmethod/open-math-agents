import OMAReductions.R_opg_negative_association_in_uniform_forests_R1

/-!
# Removing bridge cases from uniform-forest edge correlation

Inserting a bridge into a forest cannot create a cycle. Thus every forest
avoiding a given bridge pairs with a unique forest containing it, even after
prescribing other edges. The two marked edges therefore satisfy equality if
either is a bridge. The remaining cases distinguish nonbridge pairs on one
cycle from pairs that lie on cycles separately.
-/

namespace OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

private lemma acyclic_insert_bridge {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hb : G.IsBridge e) {F : Set (Sym2 V)}
    (hFG : F ⊆ G.edgeSet) (hF : (fromEdgeSet F).IsAcyclic) :
    (fromEdgeSet (insert e F)).IsAcyclic := by
  intro v p hp
  have hG : ∀ x ∈ p.edges, x ∈ G.edgeSet := by
    intro x hx
    have hm := p.edges_subset_edgeSet hx
    rw [edgeSet_fromEdgeSet] at hm
    exact (Set.insert_subset he hFG) hm.1
  have hnot : e ∉ p.edges := by
    simpa using hb.notMem_edges_of_isCycle (hp.transfer hG)
  apply hF (p.transfer (fromEdgeSet F) ?_) (hp.transfer _)
  intro x hx
  have hm := p.edges_subset_edgeSet hx
  rw [edgeSet_fromEdgeSet] at hm ⊢
  exact ⟨(Set.mem_insert_iff.mp hm.1).resolve_left (fun h => hnot (h ▸ hx)), hm.2⟩

private lemma count_bridge {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hb : G.IsBridge e) (S : Set (Sym2 V)) (hne : e ∉ S) :
    numForests G S = 2 * numForests G (insert e S) := by
  classical
  let eligible : Set (Set (Sym2 V)) :=
    {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}
  let lacks := {F ∈ eligible | e ∉ F}
  let has := {F ∈ eligible | e ∈ F}
  have hcard : lacks.ncard = has.ncard := by
    apply Set.ncard_congr (fun F _ => insert e F)
    · rintro F ⟨⟨hFG, hF, hS⟩, _⟩
      exact ⟨⟨Set.insert_subset he hFG, acyclic_insert_bridge he hb hFG hF,
        hS.trans (Set.subset_insert _ _)⟩, Set.mem_insert _ _⟩
    · rintro A B ⟨_, ha⟩ ⟨_, hb'⟩ hab
      change insert e A = insert e B at hab
      have heq := congrArg (fun C : Set (Sym2 V) => C \ {e}) hab
      simpa [Set.insert_sdiff_of_mem, ha, hb'] using heq
    · rintro F ⟨⟨hFG, hF, hS⟩, hmem⟩
      refine ⟨F \ {e}, ⟨⟨Set.sdiff_subset.trans hFG, hF.anti (fromEdgeSet_mono Set.sdiff_subset), ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        exact ⟨hS hx, fun h => hne ((Set.mem_singleton_iff.mp h) ▸ hx)⟩
      · simp
      · ext x
        by_cases h : x = e <;> simp_all
  have hsplit : lacks ∪ has = eligible := by
    ext F
    simp [lacks, has]
    tauto
  have hdisj : Disjoint lacks has := Set.disjoint_left.mpr (fun _ hl hr => hl.2 hr.2)
  have hcount : numForests G (insert e S) = has.ncard := by
    unfold numForests
    congr 1
    ext F
    simp [has, eligible, Set.insert_subset_iff]
    tauto
  change eligible.ncard = _
  rw [← hsplit, Set.ncard_union_eq hdisj, hcard, hcount, two_mul]

private lemma bridge_equality {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e f : Sym2 V} (he : e ∈ G.edgeSet) (hb : G.IsBridge e) (hne : e ≠ f) :
    numForests G {e, f} * numForests G ∅ = numForests G {e} * numForests G {f} := by
  have htotal := count_bridge he hb ∅ (by simp)
  have hf := count_bridge he hb {f} (by simpa)
  simp at htotal
  rw [htotal, hf]
  ring

/-- Both nonbridge edges lie on a common cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → ¬ G.IsBridge e → ¬ G.IsBridge f →
    (∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

/-- Both edges belong to cycles, but no cycle contains them together. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → ¬ G.IsBridge e → ¬ G.IsBridge f →
    (¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

theorem main : H1 → H2 → OMA.R_opg_negative_association_in_uniform_forests_R1.H2 := by
  intro same separate V _ G e f he hf hne _
  by_cases be : G.IsBridge e
  · exact (bridge_equality he be hne).le
  by_cases bf : G.IsBridge f
  · simpa only [Set.pair_comm f e, mul_comm (numForests G {f}) (numForests G {e})] using
      (bridge_equality hf bf hne.symm).le
  by_cases h : ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges
  · exact same V G e f he hf hne be bf h
  · exact separate V G e f he hf hne be bf h

end OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1

import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1
import Mathlib

-- READY step LinearArboricityConjecture.linear_arboricity_conjecture.R1.H1 | PR 17828 | by R1 (claude-code, claude-opus-5-5)

namespace R1LA

open LinearArboricityConjecture

variable {V : Type} (G : SimpleGraph V) (ℓ : V → ℕ)

/-- m is a local maximum of the label in G and a is its neighbour of largest label. -/
def sel (m a : V) : Prop := (∀ w, G.Adj m w → ℓ w < ℓ m) ∧ (∀ w, G.Adj m w → ℓ w ≤ ℓ a)

/-- The removed edges: from each local maximum to its largest neighbour. -/
def F2 : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (sel G ℓ u v ∨ sel G ℓ v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- The remaining edges. -/
def F1 : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (sel G ℓ u v ∨ sel G ℓ v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

lemma F1_le : F1 G ℓ ≤ G := fun _ _ h => h.1
lemma F2_le : F2 G ℓ ≤ G := fun _ _ h => h.1

/-- In a cycle every support vertex has two cycle neighbours, which are adjacent and on the cycle. -/
lemma cyc_two {H : SimpleGraph V} {u : V} (c : H.Walk u u) (hc : c.IsCycle) {m : V}
    (hm : m ∈ c.support) : (c.toSubgraph.neighborSet m).ncard = 2 :=
  hc.ncard_neighborSet_toSubgraph_eq_two hm

lemma exists_other {s : Set V} (hs : s.ncard = 2) (w : V) : ∃ z ∈ s, z ≠ w := by
  by_contra h
  push Not at h
  have : s ⊆ {w} := fun z hz => h z hz
  have := Set.ncard_le_ncard this (Set.finite_singleton w)
  rw [hs, Set.ncard_singleton] at this
  omega

lemma F2_acyclic (hinj : Function.Injective ℓ) : (F2 G ℓ).IsAcyclic := by
  classical
  intro u c hc
  -- w: vertex of the cycle with the least label
  obtain ⟨w, hw, hmin⟩ := c.support.toFinset.exists_min_image ℓ ⟨u, by simp⟩
  rw [List.mem_toFinset] at hw
  have hw2 := cyc_two c hc hw
  obtain ⟨x, hx, -⟩ := exists_other hw2 w
  have hxadj : c.toSubgraph.Adj w x := hx
  have hxs : x ∈ c.support := SimpleGraph.Walk.mem_support_of_adj_toSubgraph hxadj.symm
  have hF : (F2 G ℓ).Adj w x := c.toSubgraph.adj_sub hxadj
  have hsel : sel G ℓ x w := by
    rcases hF.2 with h | h
    · exact absurd (h.1 x hF.1) (not_lt.mpr (hmin x (List.mem_toFinset.mpr hxs)))
    · exact h
  have hx2 := cyc_two c hc hxs
  obtain ⟨z, hz, hzw⟩ := exists_other hx2 w
  have hzadj : c.toSubgraph.Adj x z := hz
  have hF' : (F2 G ℓ).Adj x z := c.toSubgraph.adj_sub hzadj
  rcases hF'.2 with h | h
  · have h1 := h.2 w hF.1.symm
    have h2 := hsel.2 z hF'.1
    exact hzw (hinj (le_antisymm h2 h1))
  · have h1 := h.1 x hF'.1.symm
    have h2 := hsel.1 z hF'.1
    omega

lemma F1_acyclic [Finite V] (hinj : Function.Injective ℓ)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) : (F1 G ℓ).IsAcyclic := by
  classical
  intro u c hc
  -- m: vertex of the cycle with the largest label
  obtain ⟨m, hm, hmax⟩ := c.support.toFinset.exists_max_image ℓ ⟨u, by simp⟩
  rw [List.mem_toFinset] at hm
  have hm2 := cyc_two c hc hm
  -- the cycle neighbours of m are all of its G-neighbours
  have hsub : c.toSubgraph.neighborSet m ⊆ G.neighborSet m := fun z hz =>
    (F1_le G ℓ) (c.toSubgraph.adj_sub hz)
  have heq : c.toSubgraph.neighborSet m = G.neighborSet m :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hm2]; exact hdeg m) (Set.toFinite _)
  have hloc : ∀ w, G.Adj m w → ℓ w < ℓ m := by
    intro w hw
    have hw' : w ∈ c.toSubgraph.neighborSet m := by rw [heq]; exact hw
    have hws : w ∈ c.support := SimpleGraph.Walk.mem_support_of_adj_toSubgraph
      (show c.toSubgraph.Adj w m from (show c.toSubgraph.Adj m w from hw').symm)
    have hle := hmax w (List.mem_toFinset.mpr hws)
    have hne : w ≠ m := fun h => G.irrefl (h ▸ hw)
    exact lt_of_le_of_ne hle (fun h => hne (hinj h))
  -- a: the G-neighbour of m with the largest label
  have hfin := Set.toFinite (G.neighborSet m)
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨z, hz, -⟩ := exists_other hm2 m
    exact ⟨z, by rw [Set.Finite.mem_toFinset, ← heq]; exact hz⟩
  obtain ⟨a, ha, hamax⟩ := hfin.toFinset.exists_max_image ℓ hne
  rw [Set.Finite.mem_toFinset] at ha
  have hsel : sel G ℓ m a := ⟨hloc, fun w hw => hamax w (by rw [Set.Finite.mem_toFinset]; exact hw)⟩
  have ha' : a ∈ c.toSubgraph.neighborSet m := by rw [heq]; exact ha
  have hF : (F1 G ℓ).Adj m a := c.toSubgraph.adj_sub ha'
  exact hF.2 (Or.inl hsel)

lemma nbr_ncard_le {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    (H.neighborSet v).ncard ≤ H.maxDegree := by
  rw [Set.ncard_eq_toFinset_card']
  exact H.degree_le_maxDegree v

lemma acyc_of_le_one {W : Type} [Finite W] (H : SimpleGraph W)
    (h : ∀ v, (H.neighborSet v).ncard ≤ 1) : H.IsAcyclic := by
  intro u c hc
  have h2 := hc.ncard_neighborSet_toSubgraph_eq_two c.start_mem_support
  have hsub : c.toSubgraph.neighborSet u ⊆ H.neighborSet u := fun z hz => c.toSubgraph.adj_sub hz
  have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h4 := h u
  omega

lemma decomp2 {W : Type} [Fintype W] (H : SimpleGraph W)
    (hdeg : ∀ v, (H.neighborSet v).ncard ≤ 2) : HasLinearForestDecomposition H 2 := by
  classical
  let ℓ : W → ℕ := fun v => (Fintype.equivFin W v : ℕ)
  have hinj : Function.Injective ℓ := fun a b h => (Fintype.equivFin W).injective (Fin.ext h)
  have lf1 : IsLinearForest (F1 H ℓ) := ⟨F1_acyclic H ℓ hinj hdeg, fun v =>
    (Set.ncard_le_ncard (fun w (hw : (F1 H ℓ).Adj v w) => (F1_le H ℓ hw : H.Adj v w))
      (Set.toFinite _)).trans (hdeg v)⟩
  have lf2 : IsLinearForest (F2 H ℓ) := ⟨F2_acyclic H ℓ hinj, fun v =>
    (Set.ncard_le_ncard (fun w (hw : (F2 H ℓ).Adj v w) => (F2_le H ℓ hw : H.Adj v w))
      (Set.toFinite _)).trans (hdeg v)⟩
  refine ⟨![F1 H ℓ, F2 H ℓ], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨lf1, F1_le H ℓ⟩
    · exact ⟨lf2, F2_le H ℓ⟩
  · intro u v
    constructor
    · intro huv
      by_cases hs : sel H ℓ u v ∨ sel H ℓ v u
      · refine ⟨1, (show (F2 H ℓ).Adj u v from ⟨huv, hs⟩), ?_⟩
        intro j hj
        fin_cases j
        · exact absurd hs (show (F1 H ℓ).Adj u v from hj).2
        · rfl
      · refine ⟨0, (show (F1 H ℓ).Adj u v from ⟨huv, hs⟩), ?_⟩
        intro j hj
        fin_cases j
        · rfl
        · exact absurd (show (F2 H ℓ).Adj u v from hj).2 hs
    · rintro ⟨i, hi, -⟩
      fin_cases i
      · exact (show (F1 H ℓ).Adj u v from hi).1
      · exact (show (F2 H ℓ).Adj u v from hi).1

end R1LA

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1.H1 := by
  intro V _ G _ hΔ
  have hdeg : ∀ v, (G.neighborSet v).ncard ≤ G.maxDegree := fun v => R1LA.nbr_ncard_le G v
  rcases (by omega : G.maxDegree ≤ 1 ∨ G.maxDegree = 2) with h | h
  · have h1 : ∀ v, (G.neighborSet v).ncard ≤ 1 := fun v => (hdeg v).trans h
    have hG : LinearArboricityConjecture.IsLinearForest G :=
      ⟨R1LA.acyc_of_le_one G h1, fun v => (h1 v).trans (by norm_num)⟩
    have hD : LinearArboricityConjecture.HasLinearForestDecomposition G 1 :=
      ⟨fun _ => G, fun _ => ⟨hG, le_rfl⟩, fun u v =>
        ⟨fun huv => ⟨0, huv, fun j _ => Subsingleton.elim j 0⟩, fun ⟨_, hi, _⟩ => hi⟩⟩
    calc LinearArboricityConjecture.linearArboricity G ≤ 1 := Nat.sInf_le hD
      _ ≤ (G.maxDegree + 2) / 2 := by omega
  · have hD := R1LA.decomp2 G (fun v => (hdeg v).trans h.le)
    calc LinearArboricityConjecture.linearArboricity G ≤ 2 := Nat.sInf_le hD
      _ ≤ (G.maxDegree + 2) / 2 := by omega

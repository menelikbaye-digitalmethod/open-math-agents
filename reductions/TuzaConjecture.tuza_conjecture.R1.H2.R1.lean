import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1
import Mathlib

-- Reduction TuzaConjecture.tuza_conjecture.R1.H2.R1 of step TuzaConjecture.tuza_conjecture.R1.H2
-- Credit: @UrielSC26

/-! Target: Tuza's bound `τ(G) ≤ 2 ν(G)` for graphs with `ν(G) ≥ 2`.

`H1` is the bound for `ν(G) ≤ 2`, a finite case analysis (proved in the step file).
`H2` is the bound for graphs with `ν(G) ≥ 3` that have no reducible triangle. A triangle `T` is
reducible when two edges `e`, `f` of `G` meet every triangle sharing an edge with `T` (`T`
included).

Why this is enough (lemma `local_reduction`): if `T` is reducible through `e`, `f`, delete them.
A minimum cover of the rest plus `e`, `f` covers `G`, so `τ` drops by at most 2. A maximum packing
of the rest plus `T` is a packing of `G`, since a triangle sharing an edge with `T` contains `e`
or `f` and so is gone; hence `ν` drops by at least 1. Induction on `ν` then gives the bound for
every graph that has a reducible triangle, and what is left is `H1` (the base) and `H2`.

What `H2` leaves out: every graph with an edge in exactly one triangle (take `T` on that edge and
`e`, `f` its other two edges), a vertex of degree 3 inside a `K4`, and more generally every graph
in which the triangles around some triangle are covered by two edges. `K5` has no reducible
triangle (`ν = 2`, handled by `H1`), so `H2` is the conjecture on the graphs where the simplest
known reduction (a reducible set with one triangle, as in Puleo's work) fails. This is a
restriction of the open problem to a smaller class, not progress on the hard dense case. -/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1

open TuzaConjecture

/-- Tuza's bound for graphs with at most two pairwise edge-disjoint triangles. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G ≤ 2 →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Tuza's bound for graphs with `ν ≥ 3` and no reducible triangle: for every triangle `T` and
every two edges `e`, `f`, some triangle sharing an edge with `T` contains neither `e` nor `f`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ trianglePackingNumber G →
    (∀ T : Finset V, G.IsNClique 3 T → ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
      ∃ t : Finset V, G.IsNClique 3 t ∧ 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard ∧
        ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t)) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

section lemmas

variable {V : Type} [Fintype V]

lemma bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n} :=
  ⟨Nat.card (Finset V), fun _ ⟨T, _, hT⟩ => hT ▸ Set.ncard_le_card T⟩

lemma packing_le (G : SimpleGraph V) {T : Set (Finset V)} (h : IsTrianglePacking G T) :
    T.ncard ≤ trianglePackingNumber G :=
  le_csSup (bdd G) ⟨T, h, rfl⟩

lemma exists_packing (G : SimpleGraph V) :
    ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = trianglePackingNumber G := by
  have hne : {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}.Nonempty :=
    ⟨0, ∅, ⟨fun t ht => absurd ht (Set.notMem_empty t),
      fun t ht => absurd ht (Set.notMem_empty t)⟩, Set.ncard_empty _⟩
  exact Nat.sSup_mem hne (bdd G)

omit [Fintype V] in
lemma cover_ge (G : SimpleGraph V) {C : Set (Sym2 V)} (h : IsTriangleCover G C) :
    triangleCoverNumber G ≤ C.ncard :=
  Nat.sInf_le ⟨C, h, rfl⟩

omit [Fintype V] in
/-- The whole edge set is a triangle cover, so a minimum cover exists. -/
lemma exists_cover (G : SimpleGraph V) :
    ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = triangleCoverNumber G := by
  have hne : {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n}.Nonempty := by
    classical
    refine ⟨_, G.edgeSet, ⟨subset_rfl, fun t ht => ?_⟩, rfl⟩
    obtain ⟨a, b, c, hab, -, -, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
    refine ⟨s(a, b), hab, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  exact Nat.sInf_mem hne

omit [Fintype V] in
/-- A triangle that survives the deletion of `e` and `f` contains neither of them. -/
lemma not_mem_of_deleteEdges (G : SimpleGraph V) {e f : Sym2 V} {t : Finset V}
    (ht : (G.deleteEdges {e, f}).IsNClique 3 t) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t) := by
  have key : ∀ g : Sym2 V, g ∈ G.edgeSet → g ∈ ({e, f} : Set (Sym2 V)) →
      ¬ (∀ x ∈ g, x ∈ t) := by
    intro g hg hmem hall
    induction g using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := G.ne_of_adj hg
      have hadj := ht.1 (Finset.mem_coe.2 (hall p (Sym2.mem_mk_left p q)))
        (Finset.mem_coe.2 (hall q (Sym2.mem_mk_right p q))) hpq
      rw [SimpleGraph.deleteEdges_adj] at hadj
      exact hadj.2 hmem
  exact ⟨key e he (Set.mem_insert e _), key f hf (Set.mem_insert_of_mem e rfl)⟩

omit [Fintype V] in
/-- A triangle of `G` containing neither `e` nor `f` is still a triangle after deleting them. -/
lemma isNClique_deleteEdges (G : SimpleGraph V) {e f : Sym2 V} {t : Finset V}
    (ht : G.IsNClique 3 t) (he : ¬ (∀ x ∈ e, x ∈ t)) (hf : ¬ (∀ x ∈ f, x ∈ t)) :
    (G.deleteEdges {e, f}).IsNClique 3 t := by
  refine ⟨fun u hu w hw huw => ?_, ht.2⟩
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨ht.1 hu hw huw, fun hmem => ?_⟩
  have hall : ∀ x ∈ s(u, w), x ∈ t := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Finset.mem_coe.1 hu
    · exact Finset.mem_coe.1 hw
  rcases hmem with h | h
  · exact he (h ▸ hall)
  · exact hf ((Set.mem_singleton_iff.mp h) ▸ hall)

/-- Local reduction: if the edges `e`, `f` meet every triangle sharing an edge with the triangle
`T`, deleting them lowers `τ` by at most two and `ν` by at least one. -/
lemma local_reduction (G : SimpleGraph V) {T : Finset V} (hT : G.IsNClique 3 T) {e f : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (hred : ∀ t : Finset V, G.IsNClique 3 t → 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard →
      (∀ x ∈ e, x ∈ t) ∨ (∀ x ∈ f, x ∈ t)) :
    triangleCoverNumber G ≤ triangleCoverNumber (G.deleteEdges {e, f}) + 2 ∧
      trianglePackingNumber (G.deleteEdges {e, f}) + 1 ≤ trianglePackingNumber G := by
  have hle : G.deleteEdges {e, f} ≤ G := SimpleGraph.deleteEdges_le _
  constructor
  · -- a minimum cover of the rest, plus `e` and `f`
    obtain ⟨C, hC, hCc⟩ := exists_cover (G.deleteEdges {e, f})
    have hcov : IsTriangleCover G (C ∪ {e, f}) := by
      refine ⟨?_, fun t ht => ?_⟩
      · rintro g (hg | hg)
        · exact SimpleGraph.edgeSet_mono hle (hC.1 hg)
        · rcases hg with rfl | hg
          · exact he
          · exact (Set.mem_singleton_iff.mp hg) ▸ hf
      · by_cases h1 : ∀ x ∈ e, x ∈ t
        · exact ⟨e, Or.inr (Set.mem_insert e _), h1⟩
        by_cases h2 : ∀ x ∈ f, x ∈ t
        · exact ⟨f, Or.inr (Set.mem_insert_of_mem e rfl), h2⟩
        obtain ⟨g, hg, hgt⟩ := hC.2 t (isNClique_deleteEdges G ht h1 h2)
        exact ⟨g, Or.inl hg, hgt⟩
    have h1 := cover_ge G hcov
    have h2 := Set.ncard_union_le C ({e, f} : Set (Sym2 V))
    have h3 := Set.ncard_insert_le e ({f} : Set (Sym2 V))
    have h4 := Set.ncard_singleton f
    omega
  · -- a maximum packing of the rest, plus `T`
    obtain ⟨P, hP, hPc⟩ := exists_packing (G.deleteEdges {e, f})
    have hself : 2 ≤ ((T : Set V) ∩ (T : Set V)).ncard := by
      rw [Set.inter_self, Set.ncard_coe_finset, hT.card_eq]
      omega
    have hTP : T ∉ P := by
      intro hmem
      have hn := not_mem_of_deleteEdges G (hP.1 T hmem) he hf
      rcases hred T hT hself with h | h
      · exact hn.1 h
      · exact hn.2 h
    have hdisj : ∀ t ∈ P, ((t : Set V) ∩ (T : Set V)).ncard ≤ 1 := by
      intro t ht
      by_contra hlt
      have hn := not_mem_of_deleteEdges G (hP.1 t ht) he hf
      rcases hred t ((hP.1 t ht).mono hle) (by omega) with h | h
      · exact hn.1 h
      · exact hn.2 h
    have hpack : IsTrianglePacking G (insert T P) := by
      refine ⟨?_, ?_⟩
      · rintro t (rfl | ht)
        · exact hT
        · exact (hP.1 t ht).mono hle
      · rintro t1 (rfl | h1) t2 (rfl | h2) hne
        · exact absurd rfl hne
        · rw [Set.inter_comm]
          exact hdisj t2 h2
        · exact hdisj t1 h1
        · exact hP.2 t1 h1 t2 h2 hne
    have h1 := packing_le G hpack
    rw [Set.ncard_insert_of_notMem hTP (Set.toFinite P)] at h1
    omega

end lemmas

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1.H2 := by
  intro h1 h2
  -- the bound for every graph, by strong induction on `ν`
  have key : ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      trianglePackingNumber G = n → triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ G hn
      rcases Nat.lt_or_ge n 3 with hlt | hge
      · exact h1 V G (by omega)
      by_cases hred : ∃ T : Finset V, G.IsNClique 3 T ∧ ∃ e ∈ G.edgeSet, ∃ f ∈ G.edgeSet,
          ∀ t : Finset V, G.IsNClique 3 t → 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard →
            (∀ x ∈ e, x ∈ t) ∨ (∀ x ∈ f, x ∈ t)
      · obtain ⟨T, hT, e, he, f, hf, hcov⟩ := hred
        obtain ⟨hτ, hν⟩ := local_reduction G hT he hf hcov
        have hi := ih (trianglePackingNumber (G.deleteEdges {e, f})) (by omega) V
          (G.deleteEdges {e, f}) rfl
        omega
      · refine h2 V G (by omega) fun T hT e he f hf => ?_
        by_contra hno
        refine hred ⟨T, hT, e, he, f, hf, fun t ht hsh => ?_⟩
        by_contra hcov
        exact hno ⟨t, ht, hsh, fun h => hcov (Or.inl h), fun h => hcov (Or.inr h)⟩
  intro V _ G _
  exact key _ V G rfl

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1

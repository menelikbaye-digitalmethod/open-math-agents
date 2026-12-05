import FormalConjectures.Paper.ReedOmegaDeltaChi

/-!
Credit: @LordMike

Reed's conjecture in its simplest open case: a graph with maximum degree 6 and clique number 2
has chromatic number at most 5. The vertex type is arbitrary, so infinite graphs are included.
Split by the de Bruijn–Erdős compactness theorem.

* `H1` (classical, de Bruijn–Erdős 1951 for 5 colours): a graph is 5-colourable as soon as every
  finite induced subgraph is. Provable from the Rado selection lemma
  (`Finset.rado_selection_subtype`).
* `H2` (open): the conjecture for finite graphs, in the form 'maximum degree at most 6 and
  triangle-free implies 5-colourable'. This is where the open problem lives. (Finite graphs of
  maximum degree at most 5 are covered by Brooks' theorem, and adding a disjoint star with 6
  leaves turns any finite triangle-free graph of maximum degree at most 6 with an edge into one
  with maximum degree exactly 6 and clique number 2, so `H2` is the finite case of the target.)

`main`: clique number 2 forces triangle-freeness (an unbounded clique-size set would give
`sSup = 0`), every finite induced subgraph inherits degree at most 6 and triangle-freeness, so
`H2` colours it and `H1` glues the colourings.
-/

namespace OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1

/-- Classical (de Bruijn–Erdős): 5-colourability is decided by the finite induced subgraphs. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V),
    (∀ s : Finset V, (G.induce (s : Set V)).Colorable 5) → G.Colorable 5

/-- Open: the case of finite graphs. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.emaxDegree ≤ 6 → G.CliqueFree 3 → G.Colorable 5

lemma cliqueFree_three_of_cliqueNum_eq_two {V : Type} (G : SimpleGraph V)
    (h : G.cliqueNum = 2) : G.CliqueFree 3 := by
  intro s hs
  have hbdd : BddAbove {n | ∃ s, G.IsNClique n s} := by
    by_contra hb
    have h0 : G.cliqueNum = 0 := by
      unfold SimpleGraph.cliqueNum
      exact Nat.sSup_of_not_bddAbove hb
    omega
  have h3 : 3 ≤ G.cliqueNum := le_csSup hbdd ⟨s, hs⟩
  omega

lemma emaxDegree_induce_le {V : Type} (G : SimpleGraph V) (s : Set V) :
    (G.induce s).emaxDegree ≤ G.emaxDegree := by
  unfold SimpleGraph.emaxDegree
  refine iSup_le fun v => le_trans ?_ (le_iSup _ (v : V))
  unfold SimpleGraph.edegree
  have hsub : Subtype.val '' ((G.induce s).neighborSet v) ⊆ G.neighborSet v := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  calc ((G.induce s).neighborSet v).encard
      = (Subtype.val '' ((G.induce s).neighborSet v)).encard :=
        (Subtype.val_injective.encard_image _).symm
    _ ≤ (G.neighborSet v).encard := Set.encard_le_encard hsub

theorem main : H1 → H2 → type_of% @ReedOmegaDeltaChi.reed_conjecture_Δ_6_ω_2 := by
  intro h1 h2 V G hG
  obtain ⟨hdeg, hcl⟩ := hG
  have hfree : G.CliqueFree 3 := cliqueFree_three_of_cliqueNum_eq_two G hcl
  have hcol : G.Colorable 5 := by
    refine h1 G fun s => ?_
    have : Finite (s : Set V) := s.finite_toSet.to_subtype
    refine h2 (G.induce (s : Set V)) ?_ ?_
    · exact (emaxDegree_induce_le G _).trans hdeg.le
    · exact hfree.comap ⟨(SimpleGraph.Embedding.induce _).toCopy⟩
  exact hcol.chromaticNumber_le

end OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1

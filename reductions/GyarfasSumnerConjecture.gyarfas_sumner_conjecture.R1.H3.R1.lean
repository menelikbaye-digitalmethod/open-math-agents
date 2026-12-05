import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1

/-! Local chromatic control for the branching-tree case of the Gyarfas-Sumner conjecture.
A clique in an open neighborhood extends by its center, permitting induction on clique number.
The two hypotheses transfer a uniform coloring bound first to radius-two hosts and then to
arbitrary connected hosts. -/

-- Reduction GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R1 of step GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3
-- Credit: @Aranduil

namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1

open SimpleGraph

/-- Uniform local control inside a connected host of radius at most two,
assuming a uniform coloring bound on its open neighborhoods. -/
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : W, ∀ w : W, T.dist c w ≤ 2) → (∃ w : W, 3 ≤ T.degree w) →
    ∀ b : ℕ, ∃ d : ℕ, ∀ {U : Type} [Fintype U] (B : SimpleGraph U),
      B.Connected → (∃ c : U, ∀ w : U, B.dist c w ≤ 2) → ¬ T.IsIndContained B →
      (∀ u, (B.induce (B.neighborSet u)).Colorable b) → B.Colorable d

/-- Uniform control of a connected host by its connected induced subgraphs
of radius at most two. The distances are internal to each induced copy. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : W, ∀ w : W, T.dist c w ≤ 2) → (∃ w : W, 3 ≤ T.degree w) →
    ∀ d : ℕ, ∃ m : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → ¬ T.IsIndContained G →
      (∀ {U : Type} [Fintype U] (B : SimpleGraph U), B.IsIndContained G →
        B.Connected → (∃ c : U, ∀ w : U, B.dist c w ≤ 2) → B.Colorable d) →
      G.Colorable m

/-- At fixed clique cap and number of colors, it suffices to color the connected hosts. -/
lemma colorable_of_connected_hosts {W : Type} (T : SimpleGraph W) (k b : ℕ)
    (connected_bound : ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → G.cliqueNum ≤ k → ¬ T.IsIndContained G → G.Colorable b)
    {V : Type} [Fintype V] (G : SimpleGraph V) (size_bound : G.cliqueNum ≤ k)
    (avoids : ¬ T.IsIndContained G) : G.Colorable b := by
  classical
  apply SimpleGraph.colorable_iff_forall_connectedComponent.mpr
  intro C
  let : Fintype C := Fintype.ofFinite C
  apply connected_bound C.toSimpleGraph C.connected_toSimpleGraph
  · exact (G.cliqueNum_induce_le C.supp).trans size_bound
  · intro copy
    exact avoids (copy.trans ⟨SimpleGraph.Embedding.induce C.supp⟩)


/-- The center extends any clique in its open neighborhood by one vertex. -/
lemma neighborhood_clique_succ_le {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.induce (G.neighborSet v)).cliqueNum + 1 ≤ G.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet v)).exists_isNClique_cliqueNum
  have mapped := (G.isNClique_induce_iff _ _ _).mp hs
  have enlarged := mapped.insert (a := v) (by
    intro w hw
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
    exact u.property)
  exact enlarged.card_eq ▸ enlarged.isClique.card_le_cliqueNum


/-- For a fixed forbidden induced graph, local bounds on the chromatic number
of open neighborhoods suffice if they control the chromatic number of connected hosts. -/
lemma chiBoundedBy_of_connected_local {W : Type} (T : SimpleGraph W)
    (control : ∀ b : ℕ, ∃ d : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → ¬ T.IsIndContained G →
      (∀ v, (G.induce (G.neighborSet v)).Colorable b) → G.Colorable d) :
    ∃ f : ℕ → ℕ, GyarfasSumnerConjecture.IsChiBoundedBy T f := by
  classical
  have bound (k : ℕ) : ∃ b : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.cliqueNum ≤ k → ¬ T.IsIndContained G → G.Colorable b := by
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      intro V _ G cap _
      apply SimpleGraph.colorable_zero_iff.mpr
      exact ⟨fun v => by have := neighborhood_clique_succ_le G v; omega⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨d, hd⟩ := control b
      refine ⟨d, ?_⟩
      intro V _ G cap avoids
      refine colorable_of_connected_hosts T (k + 1) d ?_ G cap avoids
      intro U _ H conn capH freeH
      apply hd H conn freeH
      intro v
      apply hb (H.induce (H.neighborSet v))
      · have := neighborhood_clique_succ_le H v
        omega
      · intro embedding
        exact freeH (embedding.trans ⟨SimpleGraph.Embedding.induce _⟩)
  choose f hf using bound
  refine ⟨f, ?_⟩
  intro V _ _ G _ avoids
  exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr (hf _ G le_rfl avoids)

theorem main : H1 → H2 → OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1.H3 := by
  intro small global W _ _ T _ tree radius degree
  apply chiBoundedBy_of_connected_local T
  intro b
  obtain ⟨d, color_small⟩ := small T tree radius degree b
  obtain ⟨m, color_global⟩ := global T tree radius degree d
  refine ⟨m, ?_⟩
  intro V _ G conn freeG neighborhoods
  apply color_global G conn freeG
  intro U _ B sub connected centered
  obtain ⟨e⟩ := sub
  apply color_small B connected centered (fun hasT => freeG (hasT.trans ⟨e⟩))
  intro u
  apply SimpleGraph.Colorable.of_hom _ (neighborhoods (e u))
  exact ⟨e.mapNeighborSet u, fun adj => e.toHom.map_adj adj⟩

end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1

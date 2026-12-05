import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1

/-! Non-1-tough vs. 1-tough split for the open triangle leaf of WOWII Conjecture 199.
For any nonempty separator achieving the tight scattering bound `c(G - U) = |U| + 1`,
we prove that `G - U` is disconnected and `κ(G) ≤ |U|`, isolating the non-1-tough branch
`H1` (which admits a structural quotient-bipartite proof) from the 1-tough core `H2`. -/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem disconnected_of_tight_nonempty_separator (G : SimpleGraph V) (U : Finset V)
    (hUne : U.Nonempty)
    (htight : Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent = U.card + 1) :
    ¬ (G.induce ((U : Set V)ᶜ)).Connected := by
  intro hconn
  let K := G.induce ((U : Set V)ᶜ)
  let I := K.ConnectedComponent
  let _ : Finite I := Finite.of_surjective K.connectedComponentMk Quot.mk_surjective
  let _ : Fintype I := Fintype.ofFinite I
  have hsub : Subsingleton I :=
    ⟨fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
      ConnectedComponent.eq.mpr (hconn a b)⟩
  have hle1 : Nat.card I ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  change Nat.card I = U.card + 1 at htight
  have hpos : 1 ≤ U.card := Finset.one_le_card.mpr hUne
  omega

omit [DecidableEq V] in
private theorem connectivity_le_card_of_disconnected (G : SimpleGraph V) (U : Finset V)
    (hdisc : ¬ (G.induce ((U : Set V)ᶜ)).Connected) :
    vertexConnectivity G ≤ U.card := by
  classical
  unfold vertexConnectivity
  split_ifs
  · exact Nat.zero_le _
  · exact csInf_le' ⟨U, rfl, Or.inl hdisc⟩

end

/-- Non-1-tough branch: some nonempty separator `U` of size at least `κ(G)` disconnects `G`
into exactly `|U| + 1` connected components. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.CliqueFree 3 →
    2 * G.indepNum ≤ Fintype.card V →
    (∃ U : Finset V, U.Nonempty ∧ vertexConnectivity G ≤ U.card ∧
      ¬ (G.induce ((U : Set V)ᶜ)).Connected ∧
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent = U.card + 1) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- 1-tough core: every nonempty vertex subset `U` leaves at most `|U|` connected components. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ¬ G.CliqueFree 3 →
    2 * G.indepNum ≤ Fintype.card V →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main :
    H1 → H2 →
      OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hnonTough h1tough V _ _ G hG hGc hk halpha ht hscatter htri hcard
  by_cases hnt : ∃ U : Finset V, U.Nonempty ∧
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent = U.card + 1
  · obtain ⟨U, hUne, htight⟩ := hnt
    have hdisc := disconnected_of_tight_nonempty_separator G U hUne htight
    have hUge := connectivity_le_card_of_disconnected G U hdisc
    exact hnonTough G hG hGc hk halpha ht hscatter htri hcard ⟨U, hUne, hUge, hdisc, htight⟩
  · apply h1tough G hG hGc hk halpha ht _ htri hcard
    intro U hUne
    have hle := hscatter U
    have hne : Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≠ U.card + 1 :=
      fun heq => hnt ⟨U, hUne, heq⟩
    omega

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1

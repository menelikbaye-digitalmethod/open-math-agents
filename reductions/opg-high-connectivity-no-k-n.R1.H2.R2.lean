import OMAReductions.R_opg_high_connectivity_no_k_n_R1

/-!
# Split the six-connected apex theorem by treewidth

This follows the proof of Theorem 1.3 in Kawarabayashi–Norine–Thomas–Wollan,
`K₆ minors in large 6-connected graphs` (arXiv:1203.2192). Its Theorem 1.4
is the bounded-treewidth case, proved as Theorem 1.2 of the companion
`K₆ minors in 6-connected graphs of bounded tree-width` (arXiv:1203.2171).
Theorem 1.5 supplies an elementary wall minor above a width threshold.
The rest of the proof of Theorem 1.3 in §11 uses that wall to obtain the
apex conclusion. Elementary walls have maximum degree three, so a
wall minor can be realized as a subdivision for the wall argument.

A tree decomposition uses a finite tree `T`, bags of size at most `w + 1`,
a common bag for every edge, and a connected induced subtree of bags
for every vertex. The last condition includes vertex coverage because
`SimpleGraph.Connected` includes nonemptiness.
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2

open OMA.S_opg_high_connectivity_no_k_n

/-- For each width bound, the bounded-treewidth companion theorem gives a size threshold. -/
def H1 : Prop :=
  ∀ w : ℕ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → IsKVertexConnected G 6 →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    (∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset V),
      T.IsTree ∧ (∀ i, (bag i).card ≤ w+1) ∧
      (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
      (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)) →
    ∃ a : V, IsPlanar (G.induce ({a} : Set V)ᶜ)

/-- The excluded-grid input, stated in terms of the elementary wall minor. -/
def H2 : Prop :=
  ∀ h : ℕ, 2 ≤ h → Even h → ∃ w : ℕ,
    let wall : SimpleGraph (Fin (2*h+2) × Fin (h+1)) :=
      SimpleGraph.fromRel fun a b =>
        (a.2 = b.2 ∧ a.1.val + 1 = b.1.val) ∨
        (a.1 = b.1 ∧ a.2.val + 1 = b.2.val ∧ (a.1.val + b.2.val) % 2 = 0)
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (¬ ∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset V),
        T.IsTree ∧ (∀ i, (bag i).card ≤ w+1) ∧
        (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
        (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)) →
      IsMinor wall G

/-- The wall and society argument, once a sufficiently large wall minor is available. -/
def H3 : Prop :=
  ∃ h : ℕ, 2 ≤ h ∧ Even h ∧
    let wall : SimpleGraph (Fin (2*h+2) × Fin (h+1)) :=
      SimpleGraph.fromRel fun a b =>
        (a.2 = b.2 ∧ a.1.val + 1 = b.1.val) ∨
        (a.1 = b.1 ∧ a.2.val + 1 = b.2.val ∧ (a.1.val + b.2.val) % 2 = 0)
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsKVertexConnected G 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G → IsMinor wall G →
      ∃ a : V, IsPlanar (G.induce ({a} : Set V)ᶜ)

theorem main : H1 → H2 → H3 → OMA.R_opg_high_connectivity_no_k_n_R1.H2 := by
  classical
  intro bounded grid large
  obtain ⟨h, hpos, heven, hlarge⟩ := large
  obtain ⟨w, hgrid⟩ := grid h hpos heven
  obtain ⟨N, hbounded⟩ := bounded w
  refine ⟨N, ?_⟩
  intro V _ G hN hconn hminor
  have apex : ∃ a : V, IsPlanar (G.induce ({a} : Set V)ᶜ) := by
    by_cases h : ∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset V),
        T.IsTree ∧ (∀ i, (bag i).card ≤ w+1) ∧
        (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
        (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)
    · exact hbounded V G hN hconn hminor h
    · exact hlarge V G hconn hminor (hgrid V G h)
  obtain ⟨a, ha⟩ := apex
  let X : Finset V := {a}
  have hX : (X : Set V) = {a} := Finset.coe_singleton a
  refine ⟨X, Finset.card_singleton a, ?_⟩
  rw [hX]
  exact ha

end OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2

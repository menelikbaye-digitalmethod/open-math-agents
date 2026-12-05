import OMAReductions.R_aist_three_mols_order_10_R1

/-!
Reduction aist-three-mols-order-10.R1.H2.R1 of step aist-three-mols-order-10.R1.H2.

The step asks for an orthogonal pair of order-ten Latin squares together with a
conflict graph, a two-cell-per-row remainder D, an eight-colouring of the complement
and no odd closed walk inside D. The proved public parent lemma `extend_eight_iff`
is the bridge: for a prescribed eight-colouring of D complement, a ten-colouring
of the whole graph that keeps those eight labels and uses only the two spare labels
on D exists exactly when every closed walk inside D is even.

The open core therefore asks for the configuration together with such an extending
ten-colouring instead of the even-walk condition; the bridge converts that colouring
into the required parity condition. Both hypotheses are load-bearing: without the
core there are no witnesses, and without the bridge the parity condition cannot be
recovered. This is an equivalent reformulation through a proved iff, not a new
mathematical assumption.

Credit: @PetrouilFan
-/

namespace OMA.R_aist_three_mols_order_10_R1_H2_R1

open OMA.S_aist_three_mols_order_10
open SimpleGraph

/-- Open core: an orthogonal pair and a two-cells-per-row remainder whose complement
    is eight-colourable and whose ten-colouring extension keeps the eight labels and
    uses only the two spare labels on the remainder. -/
def H1 : Prop :=
  ∃ (A B : Fin 10 → Fin 10 → Fin 10) (G : SimpleGraph (Fin 10 × Fin 10))
    (D : Set (Fin 10 × Fin 10)),
    IsLatin A ∧ IsLatin B ∧ Orthogonal A B ∧
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨
      A x.1 x.2 = A y.1 y.2 ∨ B x.1 x.2 = B y.1 y.2)) ∧
    (∀ r, ∃ a b : Fin 10, a ≠ b ∧ ∀ c, (r, c) ∈ D ↔ c = a ∨ c = b) ∧
    ∃ f : (G.induce Dᶜ).Coloring (Fin 8),
      ∃ F : G.Coloring (Fin 10),
        (∀ v : (Dᶜ : Set (Fin 10 × Fin 10)), F v.1 = Fin.castAdd 2 (f v)) ∧
        (∀ v : D, 8 ≤ (F v.1).val)

/-- Proved bridge: the parent lemma extend_eight_iff. An eight-colouring of the
    complement extends to a ten-colouring using the spare labels on D precisely when
    all closed walks in D have even length. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (D : Set V)
    (f : (G.induce Dᶜ).Coloring (Fin 8)),
    (∃ F : G.Coloring (Fin 10),
      (∀ v : (Dᶜ : Set V), F v.1 = Fin.castAdd 2 (f v)) ∧
      (∀ v : D, 8 ≤ (F v.1).val)) ↔
    ∀ u, ∀ w : (G.induce D).Walk u u, Even w.length

lemma bridge_proved : H2 := by
  intro V G D f
  exact OMA.R_aist_three_mols_order_10_R1.extend_eight_iff G D f

theorem main : H1 → H2 → OMA.R_aist_three_mols_order_10_R1.H2 := by
  rintro ⟨A, B, G, D, hA, hB, hAB, hedge, hD, f, F, hFext, hFhigh⟩ hbridge
  refine ⟨A, B, G, D, hA, hB, hAB, hedge, hD, ⟨f⟩, ?_⟩
  exact (hbridge (Fin 10 × Fin 10) G D f).mp ⟨F, hFext, hFhigh⟩

end OMA.R_aist_three_mols_order_10_R1_H2_R1

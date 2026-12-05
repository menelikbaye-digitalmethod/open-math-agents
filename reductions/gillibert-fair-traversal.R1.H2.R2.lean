import OMAReductions.R_gillibert_fair_traversal_R1

/-!
Separate the normal Cayley graphs in which the conjugates of each generator commute.
This includes the normal Cayley graphs of groups of nilpotency class at most two.

Order the paired conjugacy classes by averaged edge cost. Their prefixes generate normal
subgroups, with abelian quotients between successive subgroups. Lift each quotient
Hamiltonian path by traversing one copy of the previous path in each coset. The resulting
path uses at least the uniform target number of edges from every prefix. Summation by
parts and separation give a rational fair mixture. The corresponding subgroup-ordering
argument for abelian Cayley graphs appears in Ming-Chih Kao's Fair Traversal paper.
-/

namespace OMA.R_gillibert_fair_traversal_R1_H2_R2

open SimpleGraph OMA.S_gillibert_fair_traversal

/-- Fair traversal for normal Cayley graphs whose generators have commuting conjugates. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → 2 ≤ Fintype.card V →
    (∃ (_ : Group V) (S : Set V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ s ∈ S, ∀ g h : V, Commute (g * s * g⁻¹) (h * s * h⁻¹)) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- The remaining vertex-transitive graphs after excluding this Cayley representation. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
    ¬ ((∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = e') ∧
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) →
    ¬ (∃ (_ : Group V) (S : Set V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ s ∈ S, ∀ g h : V, Commute (g * s * g⁻¹) (h * s * h⁻¹)) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

theorem main : H1 → H2 → OMA.R_gillibert_fair_traversal_R1.H2 := by
  intro h1 h2 V _ _ G hc hvt hn hprev
  by_cases h : ∃ (_ : Group V) (S : Set V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ s ∈ S, ∀ g h : V, Commute (g * s * g⁻¹) (h * s * h⁻¹)) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)
  · exact h1 G hc hn h
  · exact h2 G hc hvt hn hprev h

end OMA.R_gillibert_fair_traversal_R1_H2_R2

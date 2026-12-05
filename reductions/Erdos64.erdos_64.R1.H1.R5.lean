import OMAReductions.R_Erdos64_erdos_64_R1

namespace OMA.R_Erdos64_erdos_64_R1_H1_R5
open SimpleGraph
open scoped Classical

/-- Extract the odd components in Tutte's obstruction after four deletions.
The set I lists the singleton components and z counts the other odd components. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    ¬ (∀ D : Finset V, D.card = 4 →
        6 ≤ ∑ u ∈ D, ((G.neighborFinset u) ∩ D).card →
        ∃ m : V → V, ∀ v, v ∉ D → m v ∉ D ∧ G.Adj v (m v) ∧ m (m v) = v) →
    (∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
        (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3) ∨
      ∃ T I : Finset V, ∃ z : ℕ, 4 ≤ T.card ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧
        T.card ≤ I.card + z + 2 ∧
        3 * I.card + 5 * z + 6 ≤ 3 * T.card

/-- Descend across a small cut or a deficient independent neighborhood. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    ((∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
        (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3) ∨ (∃ I T : Finset V, 2 ≤ I.card ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧ T.card < I.card + 3)) →
    ¬ (∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k) →
    ∃ (m : ℕ) (K : SimpleGraph (Fin m)) (_ : DecidableRel K.Adj),
      m < Fintype.card V ∧ Nonempty (Fin m) ∧ (∀ v, K.degree v = 3) ∧
      ¬ (∃ (k : ℕ) (v : Fin m) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k)

/-- The residual has a perfect matching after every four-vertex deletion
spanning at least three edges, including the vertices of each three-edge path. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    ¬ (∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
        (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3) → ¬ (∃ I T : Finset V, 2 ≤ I.card ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧ T.card < I.card + 3) →
    (∀ D : Finset V, D.card = 4 →
        6 ≤ ∑ u ∈ D, ((G.neighborFinset u) ∩ D).card →
        ∃ m : V → V, ∀ v, v ∉ D → m v ∉ D ∧ G.Adj v (m v) ∧ m (m v) = v) →
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1.H1 := by
  classical
  intro barrier sparse rich
  suffices solve : ∀ n : ℕ, ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V = n → Nonempty V → (∀ v, G.degree v = 3) → ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k by
    intro V G _ _ ne cubic
    exact solve _ V G rfl ne cubic
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V G _ _ order ne cubic
    by_contra bad
    have desc (hs : ((∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
        (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3) ∨ (∃ I T : Finset V, 2 ≤ I.card ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧ T.card < I.card + 3))) : False := by
      obtain ⟨m,K,instK,lt,kn,kc,kbad⟩ := sparse V G ne cubic hs bad
      exact kbad (@ih m (by omega) (Fin m) K _ instK (Fintype.card_fin m) kn kc)
    by_cases cut : (∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
          (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3)
    · exact (desc (Or.inl cut)).elim
    by_cases poor : (∃ I T : Finset V, 2 ≤ I.card ∧
          (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
          (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧ T.card < I.card + 3)
    · exact (desc (Or.inr poor)).elim
    apply bad
    apply rich V G ne cubic cut poor
    by_contra fail
    obtain cut' | ⟨T,I,z,ht,hi,hn,hq,he⟩ := barrier V G ne cubic fail
    · exact cut cut'
    · apply poor
      refine ⟨I,T,?_,hi,hn,?_⟩ <;> omega

end OMA.R_Erdos64_erdos_64_R1_H1_R5

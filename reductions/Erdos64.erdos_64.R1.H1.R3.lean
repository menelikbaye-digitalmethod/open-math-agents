import OMAReductions.R_Erdos64_erdos_64_R1

/-! A parity-expanding cubic obstruction forces odd cycles inside even shores
after removing up to three vertices that contain all boundary vertices. -/
namespace OMA.R_Erdos64_erdos_64_R1_H1_R3
open SimpleGraph
open scoped Classical

/-- Parity descent can select a cubic obstruction expanding on independent sets. -/
def H1 : Prop :=
  let dyadic {V : Type} (G : SimpleGraph V) : Prop :=
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) → ¬ dyadic G →
    ∃ (n : ℕ) (K : SimpleGraph (Fin n)) (_ : DecidableRel K.Adj),
      Nonempty (Fin n) ∧ (∀ v, K.degree v = 3) ∧ ¬ dyadic K ∧
      ∀ A T : Finset (Fin n), 2 ≤ A.card →
        (∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) →
        (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ T) → A.card + 3 ≤ T.card

/-- In the remaining graphs every enclosed bipartite part of an even shore of
order at least six omits at least four vertices of that shore. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    Nonempty (Fin n) → (∀ v, K.degree v = 3) →
    (∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
      6 ≤ A.card + B.card + D.card → Even (A.card + B.card + D.card) →
      (∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ K.Adj u v) →
      (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D) →
      (∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) → 4 ≤ D.card) →
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

lemma six_exits (a b x p q : ℕ) (ha : a + 3 ≤ b + x + p)
    (hb : b + 3 ≤ a + x + q) : 6 ≤ 2*x+p+q := by omega

lemma even_shore (a b d : ℕ) (hs : 6 ≤ a+b+d) (he : Even (a+b+d))
    (ha : 2 ≤ a → a+3 ≤ b+d) (hb : 2 ≤ b → b+3 ≤ a+d) : 4 ≤ d := by
  obtain ⟨m, hm⟩ := he
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1.H1 := by
  intro select residual V G instV instAdj ne cubic
  by_contra bad
  obtain ⟨n, K, instK, hn, hk, noCycle, expand⟩ := select V G ne cubic bad
  apply noCycle
  apply @residual n K instK hn hk
  intro A B D _ _ _ hs he ia ib na nb
  apply even_shore A.card B.card D.card hs he
  · intro ha
    exact (expand A (B ∪ D) ha ia na).trans (Finset.card_union_le B D)
  · intro hb
    exact (expand B (A ∪ D) hb ib nb).trans (Finset.card_union_le A D)

end OMA.R_Erdos64_erdos_64_R1_H1_R3

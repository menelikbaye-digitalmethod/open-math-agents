import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1

-- Graph 189. Separator and degree decomposition by @ali-hamdan-007.
open SimpleGraph Finset
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7≤G.secondSmallestDegree → 3*G.secondSmallestDegree+3≤Fintype.card V → 4*G.secondSmallestDegree≤Fintype.card V+5 → 3≤G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} → (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected → 2≤A.card → 2≤B.card → (∀C D T,cut C D T → T.card=2 → A.card≤C.card) →
    let com := fun (C : Finset V) => ∃v∈C,∀i∈({p,q}:Finset V),G.Adj v i
    ¬com A → ¬com B → let clean := fun (C : Finset V) => (∀x∈C,¬(G.Adj x p ∧ G.Adj x q)) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x=2 ∨ G.dist q x=2) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x≠1 → G.dist q x≠1 → G.dist p x=2 ∧ G.dist q x=2)
    (clean A ∨ clean B) → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7≤G.secondSmallestDegree → 3*G.secondSmallestDegree+3≤Fintype.card V → 4*G.secondSmallestDegree≤Fintype.card V+5 → 3≤G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} → (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected → 2≤A.card → 2≤B.card → (∀C D T,cut C D T → T.card=2 → A.card≤C.card) →
    let com := fun (C : Finset V) => ∃v∈C,∀i∈({p,q}:Finset V),G.Adj v i
    ¬com A → ¬com B → let clean := fun (C : Finset V) => (∀x∈C,¬(G.Adj x p ∧ G.Adj x q)) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x=2 ∨ G.dist q x=2) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x≠1 → G.dist q x≠1 → G.dist p x=2 ∧ G.dist q x=2)
    ¬clean A → ¬clean B → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro cleanCase dirtyCase
  dsimp only [OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H4]
  intro V _ _ _ G _ hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb
  let clean := fun (C : Finset V) => (∀x∈C,¬(G.Adj x p ∧ G.Adj x q)) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x=2 ∨ G.dist q x=2) ∧ (∀x∈C,G.secondSmallestDegree≤G.degree x → G.dist p x≠1 → G.dist q x≠1 → G.dist p x=2 ∧ G.dist q x=2)
  by_cases ca : clean A
  · exact cleanCase G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb (Or.inl ca)
  by_cases cb : clean B
  · exact cleanCase G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb (Or.inr cb)
  exact dirtyCase G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least fa fb ca cb

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1

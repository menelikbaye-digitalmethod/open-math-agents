import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1

-- Graph 189. Mixed-separator path and contact-count decomposition by @ali-hamdan-007.
open SimpleGraph Finset
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7 ≤ G.secondSmallestDegree → 3*G.secondSmallestDegree+3 ≤ Fintype.card V →
    4*G.secondSmallestDegree ≤ Fintype.card V+5 → 3 ≤ G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} →
    (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected →
    (∀v∈B, ¬(G.Adj v p ∧ G.Adj v q)) → G.Adj p q → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7 ≤ G.secondSmallestDegree → 3*G.secondSmallestDegree+3 ≤ Fintype.card V →
    4*G.secondSmallestDegree ≤ Fintype.card V+5 → 3 ≤ G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} →
    (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected →
    (∀v∈B, ¬(G.Adj v p ∧ G.Adj v q)) → ¬G.Adj p q →
    (let k := G.secondSmallestDegree
    let marks := fun (X : Finset V) => (X.filter (fun x => ∃i∈({p,q}:Finset V),G.Adj i x)).card
    Fintype.card V ≤ 5*k-5 ∧
    ((B.card+1≤2*k ∧ A.card<2*(k-1)+marks A) ∨ (A.card+1≤2*k ∧ B.card<2*(k-1)+marks B)) ∧
    min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))+(B.card-(2*k-2))+3≤k) → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7 ≤ G.secondSmallestDegree → 3*G.secondSmallestDegree+3 ≤ Fintype.card V →
    4*G.secondSmallestDegree ≤ Fintype.card V+5 → 3 ≤ G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} →
    (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected →
    (∀v∈B, ¬(G.Adj v p ∧ G.Adj v q)) → ¬G.Adj p q → (∃v∈A,∀i∈({p,q}:Finset V),G.Adj v i) →
    ((∀ C D T,cut C D T → T.card=2 → A.card≤C.card) ∨ B.card≤A.card) →
    let k := G.secondSmallestDegree
    let marks := fun (X : Finset V) => (X.filter (fun x => ∃i∈({p,q}:Finset V),G.Adj i x)).card
    Fintype.card V ≤ 5*k-5 ∧
    ((B.card+1≤2*k ∧ A.card<2*(k-1)+marks A) ∨ (A.card+1≤2*k ∧ B.card<2*(k-1)+marks B)) ∧
    min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))+(B.card-(2*k-2))+3≤k

theorem main : H1 → H2 → H3 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro adjacent routes census
  unfold OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H3
  dsimp only
  intro V _ _ _ G _ hc point seven large floor minimum conn A B p q ne raw conA conB _ _ least branches
  classical
  let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
  let finish : Prop := ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian
  have free (Y : Finset V) (absent : ¬∃v∈Y,∀i∈({p,q}:Finset V),G.Adj v i) (v : V) (vy : v∈Y) :
      ¬(G.Adj v p ∧ G.Adj v q) := by
    rintro ⟨vp,vq⟩
    apply absent
    refine ⟨v,vy,fun i hi => ?_⟩
    rcases (show i=p ∨ i=q by simpa using hi) with rfl|rfl
    · exact vp
    · exact vq
  have oriented (X Y : Finset V) (part : cut X Y {p,q})
      (cx : (G.induce (X:Set V)).Connected) (cy : (G.induce (Y:Set V)).Connected)
      (common : ∃v∈X,∀i∈({p,q}:Finset V),G.Adj v i)
      (absent : ¬∃v∈Y,∀i∈({p,q}:Finset V),G.Adj v i)
      (choice : (∀ C D T,cut C D T → T.card=2 → X.card≤C.card) ∨ Y.card≤X.card) : finish := by
    by_cases edge : G.Adj p q
    · exact adjacent G hc point seven large floor minimum conn X Y p q ne part cx cy (free Y absent) edge
    apply routes G hc point seven large floor minimum conn X Y p q ne part cx cy (free Y absent) edge
    exact census G hc point seven large floor minimum conn X Y p q ne part cx cy (free Y absent) edge common choice
  rcases branches with ⟨commonA,absentB⟩|⟨commonB,absentA⟩
  · exact oriented A B raw conA conB commonA absentB (Or.inl least)
  have swap : cut B A {p,q} := by
    obtain ⟨an,bn,ab,as_,bs,cover,cross⟩ := raw
    refine ⟨bn,an,ab.symm,bs,as_,fun x => ?_,fun v hb u ha e => cross u ha v hb e.symm⟩
    rcases cover x with ha|hb|hs
    · exact Or.inr (Or.inl ha)
    · exact Or.inl hb
    · exact Or.inr (Or.inr hs)
  exact oriented B A swap conB conA commonB absentA (Or.inr (least B A {p,q} swap (by simp [ne])))

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1

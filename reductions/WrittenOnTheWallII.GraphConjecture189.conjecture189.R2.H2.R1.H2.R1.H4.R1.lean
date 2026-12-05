import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1

-- Written on the Wall II, Graph 189. Reduction by @ali-hamdan-007.
open SimpleGraph Finset
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    secondSmallestDegree G ≤ 6 → 3 * secondSmallestDegree G + 3 ≤ Fintype.card V →
    (∀ c : V, (G.induce {x | x ≠ c}).Connected) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    7 ≤ secondSmallestDegree G → 3 * secondSmallestDegree G + 3 ≤ Fintype.card V →
    2 ≤ G.vertexConnectivity →
    (G.minDegree < 3 ∨ (G.vertexConnectivity = 2 ∧ Fintype.card V + 5 < 4 * secondSmallestDegree G)) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    7 ≤ secondSmallestDegree G → 3 * secondSmallestDegree G + 3 ≤ Fintype.card V →
    4 * secondSmallestDegree G ≤ Fintype.card V + 5 → 3 ≤ G.minDegree →
    G.vertexConnectivity = 2 →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    22 ≤ secondSmallestDegree G → 5 * secondSmallestDegree G - 4 ≤ Fintype.card V →
    3 ≤ G.vertexConnectivity →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

section
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem two_of_deletions (hc : G.Connected) (order : 3≤Fintype.card V)
    (deletion : ∀ z : V, (G.induce {v : V | v≠z}).Connected) : 2≤G.vertexConnectivity := by
  classical
  let M : Set ℕ := {j | ∃ S : Finset V, S.card=j ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card=Fintype.card V-1)}
  have h : G.vertexConnectivity=sInf M := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬Fintype.card V≤1)]
  obtain ⟨z⟩ := hc.nonempty
  have ex : M.Nonempty := ⟨_,univ.erase z,rfl,Or.inr (by simp)⟩
  rw [h]
  obtain ⟨T,sz,bad|full⟩ := Nat.sInf_mem ex
  · by_contra! small
    apply bad
    change (G.induce {v : V | v∉T}).Connected
    by_cases empty : T=∅
    · subst T
      rw [show {v : V | v∉(∅ : Finset V)}=Set.univ by ext; simp]
      exact hc.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show T.card=1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      omega)
    rw [show {w : V | w∉({v} : Finset V)}={w : V | w≠v} by ext; simp]
    exact deletion v
  · omega
end

theorem main : H1 → H2 → H3 → H4 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1.H4 := by
  intro lowDegree shortOrder pair highDegree V _ _ _ G _ hc cap _ deletions large _ excludedWindow excludedInterval
  classical
  by_cases low : G.secondSmallestDegree ≤ 6
  · exact lowDegree G hc cap low large deletions
  have seven : 7 ≤ G.secondSmallestDegree := by omega
  have two := two_of_deletions hc (by omega) deletions
  by_cases small : G.minDegree < 3
  · exact shortOrder G hc cap seven large two (Or.inl small)
  by_cases conn : G.vertexConnectivity = 2
  · by_cases short : Fintype.card V + 5 < 4 * G.secondSmallestDegree
    · exact shortOrder G hc cap seven large two (Or.inr ⟨conn, short⟩)
    exact pair G hc cap seven large (by omega) (by omega) conn
  have three : 3 ≤ G.vertexConnectivity := by omega
  have order : 5 * G.secondSmallestDegree - 4 ≤ Fintype.card V := by
    by_contra! contrary
    exact excludedWindow ⟨seven, by omega, by omega, three⟩
  have degree : 22 ≤ G.secondSmallestDegree := by
    by_contra! contrary
    exact excludedInterval ⟨seven, by omega, order⟩
  exact highDegree G hc cap degree order three

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1

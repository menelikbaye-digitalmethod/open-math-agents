import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1

-- Credit: @edjez

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
open SimpleGraph

/-- The finite auxiliary graph may have two vertices of degree two. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
    3 ≤ Fintype.card W → Fintype.card W ≤ 21 → M.card ≤ 2 →
    (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H

/-- Cycles in a small auxiliary graph lift to doubled cycles in the apex graph. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V),
    (∀ v, 3 ≤ G.degree v) → Fintype.card V ≤ 64 →
    (G.induce {v | v ≠ z}).IsBipartite → ¬cycleGraph 4 ⊑ G →
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ Fintype.card W ≤ 21 ∧ M.card ≤ 2 ∧
      (∀ w, 2 ≤ H.degree w) ∧ (∀ w ∉ M, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro finiteCase project V _ G _ z size low _ _ _ bip _
  have dyad : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
    by_cases four : cycleGraph 4 ⊑ G
    · exact ⟨2, le_rfl, four⟩
    obtain ⟨W, fw, H, dh, M, large, small, marks, floor, ordinary, lift⟩ :=
      project V G z (fun v => low.trans (G.minDegree_le_degree v)) size bip four
    obtain ⟨k,hk,h⟩ := finiteCase W H M large small marks floor ordinary
    refine ⟨k+1, by omega, ?_⟩
    rw [pow_succ, Nat.mul_comm]
    exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) h
  obtain ⟨k,hk,h⟩ := dyad
  obtain ⟨v,q,hq,len⟩ := (cycleGraph_isContained_iff
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk))).mp h
  exact ⟨k,v,q,hk,hq,len⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1

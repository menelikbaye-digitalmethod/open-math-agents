import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# Neighborhood split at the high-degree vertex

If two neighbors of `r` are adjacent, a cycle of length `2 ^ k` stays open.
If the neighborhood of `r` is independent, the graph is `C4`-free and has
minimum degree at least 3, so those neighbors have disjoint private
neighborhoods of size at least 2 and the graph has at least
`1 + 3 * degree(r)` vertices. The cycle stays open there too.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: 6ba9baec-657f-4768-8149-0d96f5cc17b1
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1

open SimpleGraph Finset

/-- Two neighbors of `r` are adjacent. The cycle of length `2 ^ k` stays open. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    (∀ v, 3 ≤ G.degree v) → 4 ≤ G.degree r →
    (∀ u v, u ≠ r → v ≠ r → G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (G.degree r = 4 ∨ ∀ u, G.Adj r u → G.degree u = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool,
      (∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card) →
    (∃ u v, G.Adj r u ∧ G.Adj r v ∧ u ≠ v ∧ G.Adj u v) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- The neighborhood of `r` is independent, so there are at least `1 + 3 * degree(r)` vertices. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    (∀ v, 3 ≤ G.degree v) → 4 ≤ G.degree r →
    (∀ u v, u ≠ r → v ≠ r → G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (G.degree r = 4 ∨ ∀ u, G.Adj r u → G.degree u = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool,
      (∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card) →
    (∀ u v, G.Adj r u → G.Adj r v → u ≠ v → ¬ G.Adj u v) →
    1 + 3 * G.degree r ≤ Fintype.card V →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

lemma kill_square {V : Type} (G : SimpleGraph V)
    (hsq : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : False :=
  hsq a b c d ac bd ab bc.symm da.symm cd

/-- Independent neighborhood, minimum degree 3, and no 4-cycle. -/
lemma card_private {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hsq : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    (hind : ∀ u v, G.Adj r u → G.Adj r v → u ≠ v → ¬ G.Adj u v) :
    1 + 3 * G.degree r ≤ Fintype.card V := by
  classical
  let N := G.neighborFinset r
  have hN : N.card = G.degree r := by rw [card_neighborFinset_eq_degree]
  have hrN : r ∉ N := G.notMem_neighborFinset_self r
  let S0 := insert r N
  have hS0 : S0.card = N.card + 1 := by rw [card_insert_of_notMem hrN]
  let E : V → Finset V := fun u => G.neighborFinset u \ S0
  have hE : ∀ u ∈ N, 2 ≤ (E u).card := by
    intro u hu
    have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
    have honly : G.neighborFinset u ∩ S0 = {r} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwS⟩ := mem_inter.mp hw
        have huw := (G.mem_neighborFinset u w).mp hwN
        rcases mem_insert.mp hwS with rfl | hwN1
        · exact mem_singleton_self _
        · exfalso
          exact hind u w hru ((G.mem_neighborFinset r w).mp hwN1) (G.ne_of_adj huw) huw
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset u r).mpr hru.symm, mem_insert_self _ _⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset u) S0
    dsimp [E]
    rw [honly, card_singleton, card_neighborFinset_eq_degree] at hadd
    have h3 := hmin u
    omega
  have hdisj : (N : Set V).PairwiseDisjoint E := by
    intro u1 hu1 u2 hu2 hne
    change Disjoint (E u1) (E u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hu1w := (G.mem_neighborFinset u1 w).mp h1.1
    have hu2w := (G.mem_neighborFinset u2 w).mp h2.1
    have hru1 := (G.mem_neighborFinset r u1).mp hu1
    have hru2 := (G.mem_neighborFinset r u2).mp hu2
    have hrw : r ≠ w := by
      intro h
      exact h1.2 (by rw [← h]; exact mem_insert_self _ _)
    exact kill_square G hsq hru1 hu1w hu2w.symm hru2.symm hrw hne
  have hS0E : Disjoint S0 (N.biUnion E) := by
    rw [Finset.disjoint_left]
    intro w hwS hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hbi : 2 * N.card ≤ (N.biUnion E).card := by
    rw [card_biUnion hdisj]
    have hsum := sum_le_sum fun u hu => hE u hu
    simp only [sum_const, smul_eq_mul] at hsum
    omega
  have hle := card_le_univ (S0 ∪ N.biUnion E)
  rw [card_union_of_disjoint hS0E, hS0, hN] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1.H2 := by
  intro hTri hFree V G _ _ r hmin hr htouch hor hsq hcol
  classical
  by_cases htri : ∃ u v, G.Adj r u ∧ G.Adj r v ∧ u ≠ v ∧ G.Adj u v
  · exact hTri V G r hmin hr htouch hor hsq hcol htri
  · have hind : ∀ u v, G.Adj r u → G.Adj r v → u ≠ v → ¬ G.Adj u v := by
      intro u v hru hrv hne huv
      exact htri ⟨u, v, hru, hrv, hne, huv⟩
    have hcard := card_private G r hmin hsq hind
    exact hFree V G r hmin hr htouch hor hsq hcol hind hcard

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1

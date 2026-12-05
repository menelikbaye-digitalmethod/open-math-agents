import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# Degree split for the bipartite C4-free minimum-degree step

If some vertex has degree at least 4, the cycle of length `2 ^ k` stays open.
If every degree is 3, the graph is cubic, bipartite, and has no 4-cycle, so the
edge-centered ball has at least 14 vertices. The cycle stays open there too.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: 451eac36-b6d1-44c6-aef0-a5d2a10f38f2
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1

open SimpleGraph Finset

/-- A vertex of degree at least 4. The cycle of length `2 ^ k` stays open. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    (∀ u v, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
    (∃ v, 4 ≤ G.degree v) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- Every degree is 3, so the graph has at least 14 vertices. The cycle stays open. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    (∀ u v, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
    (∀ v, G.degree v = 3) →
    14 ≤ Fintype.card V →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

lemma bool_eq_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma bool_no_triangle {a b c : Bool} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma bool_no_split {a b w : Bool} (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) : False := by
  cases a <;> cases b <;> cases w <;> simp_all

lemma kill_triangle {V : Type} (G : SimpleGraph V) (color : V → Bool)
    (hcol : ∀ u v, G.Adj u v → color u ≠ color v)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False :=
  bool_no_triangle (hcol a b ab) (hcol b c bc) (hcol c a ca)

lemma kill_square {V : Type} (G : SimpleGraph V)
    (hsq : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : False :=
  hsq a b c d ac bd ab bc.symm da.symm cd

/-- Cubic bipartite graph with no 4-cycle. -/
lemma card_ge_14 {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Bool) (hcol : ∀ u v, G.Adj u v → color u ≠ color v)
    (hdeg : ∀ v, G.degree v = 3)
    (hsq : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) :
    14 ≤ Fintype.card V := by
  classical
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  have hNu : (G.neighborFinset u).card = 3 := by rw [card_neighborFinset_eq_degree, hdeg u]
  have hpos : 0 < (G.neighborFinset u).card := by rw [hNu]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  have hA : A.card = 2 := by
    rw [card_erase_of_mem hv, card_neighborFinset_eq_degree, hdeg u]
  have hB : B.card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
      card_neighborFinset_eq_degree, hdeg v]
  have hune : u ≠ v := G.ne_of_adj huv
  have hAu : u ∉ A := by simp [A]
  have hAv : v ∉ A := by intro h; exact (mem_erase.mp h).1 rfl
  have hBu : u ∉ B := by intro h; exact (mem_erase.mp h).1 rfl
  have hBv : v ∉ B := by simp [B]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have huw := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hwA)
    have hvw := (G.mem_neighborFinset v w).mp (mem_of_mem_erase hwB)
    exact kill_triangle G color hcol huv hvw huw.symm
  have hAind : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ G.Adj a a' := by
    intro a ha a' ha' hneaa haa
    have hua := (G.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have hua' := (G.mem_neighborFinset u a').mp (mem_of_mem_erase ha')
    exact kill_triangle G color hcol hua haa hua'.symm
  have hBind : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ¬ G.Adj b b' := by
    intro b hb b' hb' hnebb hbb
    have hvb := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    have hvb' := (G.mem_neighborFinset v b').mp (mem_of_mem_erase hb')
    exact kill_triangle G color hcol hvb hbb hvb'.symm
  have hAcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    have hua := (G.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have hvb := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    exact kill_square G hsq hua hab hvb.symm huv.symm
      (fun h => hBu (by rw [h]; exact hb)) (fun h => hAv (by rw [← h]; exact ha))
  let S0 := insert u (insert v (A ∪ B))
  have hS0 : S0.card = 6 := by
    have hAB' : (A ∪ B).card = 4 := by
      rw [card_union_of_disjoint hAB, hA, hB]
    have hvAB : v ∉ A ∪ B := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hAv h
      · exact hBv h
    have huAB : u ∉ insert v (A ∪ B) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact hune h
      · rcases mem_union.mp h with h | h
        · exact hAu h
        · exact hBu h
    rw [card_insert_of_notMem huAB, card_insert_of_notMem hvAB, hAB']
  let EA : V → Finset V := fun a => G.neighborFinset a \ S0
  let EB : V → Finset V := fun b => G.neighborFinset b \ S0
  have hEA : ∀ a ∈ A, (EA a).card = 2 := by
    intro a ha
    have hua := (G.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have honly : G.neighborFinset a ∩ S0 = {u} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwS⟩ := mem_inter.mp hw
        have haw := (G.mem_neighborFinset a w).mp hwN
        have hwS0 : w = u := by
          rcases mem_insert.mp hwS with rfl | hwRest
          · rfl
          rcases mem_insert.mp hwRest with rfl | hwAB
          · exfalso
            exact kill_triangle G color hcol hua haw huv.symm
          rcases mem_union.mp hwAB with hwA | hwB
          · exfalso
            exact hAind a ha w hwA (G.ne_of_adj haw) haw
          · exfalso
            exact hAcross a ha w hwB haw
        exact mem_singleton.mpr hwS0
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset a u).mpr hua.symm, mem_insert_self _ _⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset a) S0
    dsimp [EA]
    rw [honly, card_singleton, card_neighborFinset_eq_degree, hdeg a] at hadd
    omega
  have hEB : ∀ b ∈ B, (EB b).card = 2 := by
    intro b hb
    have hvb := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    have honly : G.neighborFinset b ∩ S0 = {v} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwS⟩ := mem_inter.mp hw
        have hbw := (G.mem_neighborFinset b w).mp hwN
        have hwS0 : w = v := by
          rcases mem_insert.mp hwS with rfl | hwRest
          · exfalso
            exact kill_triangle G color hcol huv hvb hbw
          rcases mem_insert.mp hwRest with rfl | hwAB
          · rfl
          rcases mem_union.mp hwAB with hwA | hwB
          · exfalso
            exact hAcross w hwA b hb hbw.symm
          · exfalso
            exact hBind b hb w hwB (G.ne_of_adj hbw) hbw
        exact mem_singleton.mpr hwS0
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset b v).mpr hvb.symm,
          mem_insert_of_mem (mem_insert_self _ _)⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset b) S0
    dsimp [EB]
    rw [honly, card_singleton, card_neighborFinset_eq_degree, hdeg b] at hadd
    omega
  have hdisjA : (A : Set V).PairwiseDisjoint EA := by
    intro a1 ha1 a2 ha2 hne12
    change Disjoint (EA a1) (EA a2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have ha1w := (G.mem_neighborFinset a1 w).mp h1.1
    have ha2w := (G.mem_neighborFinset a2 w).mp h2.1
    have hua1 := (G.mem_neighborFinset u a1).mp (mem_of_mem_erase ha1)
    have hua2 := (G.mem_neighborFinset u a2).mp (mem_of_mem_erase ha2)
    exact kill_square G hsq hua1 ha1w ha2w.symm hua2.symm
      (fun h => h1.2 (by rw [← h]; exact mem_insert_self _ _)) hne12
  have hdisjB : (B : Set V).PairwiseDisjoint EB := by
    intro b1 hb1 b2 hb2 hne12
    change Disjoint (EB b1) (EB b2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hb1w := (G.mem_neighborFinset b1 w).mp h1.1
    have hb2w := (G.mem_neighborFinset b2 w).mp h2.1
    have hvb1 := (G.mem_neighborFinset v b1).mp (mem_of_mem_erase hb1)
    have hvb2 := (G.mem_neighborFinset v b2).mp (mem_of_mem_erase hb2)
    exact kill_square G hsq hvb1 hb1w hb2w.symm hvb2.symm
      (fun h => h1.2 (by rw [← h]; exact mem_insert_of_mem (mem_insert_self _ _))) hne12
  have hdisjAB : Disjoint (A.biUnion EA) (B.biUnion EB) := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hwA
    obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hwB
    have haw := (G.mem_neighborFinset a w).mp (mem_sdiff.mp hwa).1
    have hbw := (G.mem_neighborFinset b w).mp (mem_sdiff.mp hwb).1
    have hua := (G.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have hvb := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    have haeq : color a = color v :=
      bool_eq_of_ne (Ne.symm (hcol u a hua)) (Ne.symm (hcol u v huv))
    have habc : color a ≠ color b := by
      rw [haeq]
      exact hcol v b hvb
    exact bool_no_split habc (Ne.symm (hcol a w haw)) (Ne.symm (hcol b w hbw))
  have hS0A : Disjoint S0 (A.biUnion EA) := by
    rw [Finset.disjoint_left]
    intro w hwS hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hS0B : Disjoint S0 (B.biUnion EB) := by
    rw [Finset.disjoint_left]
    intro w hwS hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hbiA : (A.biUnion EA).card = 4 := by
    rw [card_biUnion hdisjA]
    have hsum : ∑ a ∈ A, (EA a).card = ∑ _a ∈ A, 2 := sum_congr rfl fun a ha => hEA a ha
    rw [hsum, sum_const, smul_eq_mul, hA]
  have hbiB : (B.biUnion EB).card = 4 := by
    rw [card_biUnion hdisjB]
    have hsum : ∑ b ∈ B, (EB b).card = ∑ _b ∈ B, 2 := sum_congr rfl fun b hb => hEB b hb
    rw [hsum, sum_const, smul_eq_mul, hB]
  have hrest : Disjoint (S0 ∪ A.biUnion EA) (B.biUnion EB) := by
    rw [disjoint_union_left]
    exact ⟨hS0B, hdisjAB⟩
  have hle := card_le_univ (S0 ∪ A.biUnion EA ∪ B.biUnion EB)
  rw [card_union_of_disjoint hrest, card_union_of_disjoint hS0A, hS0, hbiA, hbiB] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1.H1 := by
  intro hBig hCub V G _ _ _ hmin htouch hsq hbip
  classical
  by_cases hbig : ∃ v, 4 ≤ G.degree v
  · exact hBig V G hmin htouch hsq hbip hbig
  · have hdeg : ∀ v, G.degree v = 3 := by
      intro v
      have hge : 3 ≤ G.degree v := hmin v
      have hlt : ¬ 4 ≤ G.degree v := by
        intro h
        exact hbig ⟨v, h⟩
      omega
    obtain ⟨color, hcol⟩ := hbip
    have h14 := card_ge_14 G color hcol hdeg hsq
    exact hCub V G hmin htouch hsq ⟨color, hcol⟩ hdeg h14

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1

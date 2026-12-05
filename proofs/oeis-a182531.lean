import OMAStatements.S_oeis_a182531
import Mathlib

-- Problem: A182531: Extremal graph numbers for a triangle with an edge off it.
-- Upstream: formal-conjectures statements/oeis-a182531.lean:0 (declaration OMA.S_oeis_a182531.main)
-- First Lean proof: npnelson (#34778). Subsequent proof: usjpin (#53015).
-- In a paw-free graph every triangle is isolated. Hence for n ≥ 4 each edge
-- has endpoint degree sum at most n. Partitioning the vertices into the
-- neighbors and non-neighbors of a maximum-degree vertex yields Mantel's bound.

namespace Paw182531Proof
open SimpleGraph Finset OMA.S_oeis_a182531

lemma paw_isContained {V : Type} {G : SimpleGraph V} {a b c d : V} (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (had : G.Adj a d) (hdb : d ≠ b) (hdc : d ≠ c) :
    paw ⊑ G := by
  rw [isContained_iff_exists_le_comap]
  have := hab.ne; have := hac.ne; have := hbc.ne; have := had.ne
  refine ⟨⟨![a, b, c, d], fun i j h => ?_⟩,
    fun i j h => show G.Adj (![a, b, c, d] i) (![a, b, c, d] j) from ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [paw, eq_comm, G.adj_comm]

lemma triangle_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : paw.Free G) {a b c : Fin n} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.degree a ≤ 2 := by
  -- A fourth neighbor attached to the triangle would exhibit a paw.
  have inside : G.neighborFinset a ⊆ {b, c} := by
    intro d hd
    by_contra hout
    simp only [mem_insert, mem_singleton, not_or] at hout
    exact hG (paw_isContained hab hac hbc ((G.mem_neighborFinset a d).mp hd) hout.1 hout.2)
  exact (card_le_card inside).trans card_le_two

lemma edge_degree_sum {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : paw.Free G) {a b : Fin n} (hab : G.Adj a b) : G.degree a + G.degree b ≤ n := by
  by_cases h : Disjoint (G.neighborFinset a) (G.neighborFinset b)
  · rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
      ← card_union_of_disjoint h]
    simpa using card_le_univ (G.neighborFinset a ∪ G.neighborFinset b)
  · obtain ⟨c, ha, hb⟩ := not_disjoint_iff.mp h
    have hac := (G.mem_neighborFinset a c).mp ha
    have hbc := (G.mem_neighborFinset b c).mp hb
    have := triangle_degree hG hab hac hbc
    have := triangle_degree hG hab.symm hbc hac
    omega

def g (n : ℕ) : ℕ := if n = 3 then 3 else n ^ 2 / 4

lemma mantel_bound (n : ℕ) :
    (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 = n ^ 2 / 4 := by
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have h1 : n % 2 = 0 := by omega
    rw [h1]
    simp
  · have h1 : n % 2 = 1 := by omega
    have h2 : n ^ 2 = 4 * (k * k + k) + 1 := by rw [hk]; ring
    rw [h1, h2]
    simp
    omega

theorem upper (n : ℕ) : extremalNumber n paw ≤ g n := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hG
  by_cases hn : 4 ≤ n
  · let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    let S := G.neighborFinset v
    have size : #S + #Sᶜ = n := by rw [S.card_add_card_compl, Fintype.card_fin]
    have near := S.sum_le_card_nsmul (fun w => G.degree w) (#Sᶜ) (fun w hw => by
      have bound := edge_degree_sum hn hG ((G.mem_neighborFinset v w).mp hw)
      change #S + G.degree w ≤ n at bound
      omega)
    have far := Sᶜ.sum_le_card_nsmul (fun w => G.degree w) (#S)
      (fun w _ => (G.degree_le_maxDegree w).trans_eq hv)
    -- The two parts each contribute at most the product of their sizes.
    have total := add_le_add near far
    rw [sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges] at total
    simp only [nsmul_eq_mul] at total
    have prod := four_mul_le_sq_add (#S) (#Sᶜ)
    rw [size] at prod
    simp only [Fintype.card_fin, g, if_neg (show n ≠ 3 by omega)]
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith
  · have h := G.card_edgeFinset_le_card_choose_two
    simp only [Fintype.card_fin] at h ⊢
    interval_cases n <;> simpa [g, Nat.choose] using h

theorem lower (n : ℕ) : n ^ 2 / 4 ≤ extremalNumber n paw := by
  have hK3 : (⊤ : SimpleGraph (Fin 3)) ⊑ paw := by
    rw [isContained_iff_exists_le_comap]
    refine ⟨Fin.castSuccEmb, ?_⟩
    intro i j hij
    exact ⟨Fin.castSuccEmb.injective.ne hij, Or.inl ⟨i.isLt, j.isLt⟩⟩
  have h := hK3.extremalNumber_le (n := n)
  rw [extremalNumber_top, card_edgeFinset_turanGraph, show Fintype.card (Fin 3) - 1 = 2 by simp,
    mantel_bound] at h
  exact h

theorem lower3 : 3 ≤ extremalNumber 3 paw := by
  have hfree : paw.Free (⊤ : SimpleGraph (Fin 3)) := by
    rintro ⟨f⟩
    have h := Fintype.card_le_of_injective f f.injective
    simp at h
  have h := card_edgeFinset_le_extremalNumber hfree
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h
  exact h

end Paw182531Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a182531.main := by
  intro n _
  refine le_antisymm (Paw182531Proof.upper n) ?_
  split_ifs with h3
  · exact h3 ▸ Paw182531Proof.lower3
  · exact Paw182531Proof.lower n

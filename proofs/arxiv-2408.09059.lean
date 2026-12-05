import OMAStatements.S_arxiv_2408_09059
import Mathlib

-- In each of the three graphs any two distinct edges share a vertex or are opposite edges of a
-- 4-cycle, so a B-colouring is injective on edges, and any colouring injective on edges is a
-- B-colouring. Hence q_B equals the number of edges.

namespace OMA.Proof_arxiv_2408_09059

open OMA.S_arxiv_2408_09059

theorem key {V ι : Type*} [Fintype ι] [Nonempty ι] (G : SimpleGraph V) (f : ι → Sym2 V)
    (hinj : Function.Injective f) (hrange : ∀ e, e ∈ G.edgeSet ↔ ∃ i, f i = e)
    (hconf : ∀ i j, i ≠ j → (∃ v, v ∈ f i ∧ v ∈ f j) ∨
      ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d ∧
        f i = s(a, b) ∧ f j = s(c, d)) :
    qB G = Fintype.card ι := by
  classical
  unfold qB
  have hmem : Fintype.card ι ∈ {k : ℕ | ∃ col : Sym2 V → Fin k, IsBColouring G col} := by
    let e := Fintype.equivFin ι
    let g : Sym2 V → ι := fun x => if h : ∃ i, f i = x then h.choose else Classical.arbitrary ι
    have hg : ∀ i, g (f i) = i := by
      intro i
      have h : ∃ j, f j = f i := ⟨i, rfl⟩
      simp only [g, dif_pos h]
      exact hinj h.choose_spec
    have hgi : ∀ x ∈ G.edgeSet, ∀ y ∈ G.edgeSet, x ≠ y → e (g x) ≠ e (g y) := by
      intro x hx y hy hxy h
      obtain ⟨i, rfl⟩ := (hrange x).1 hx
      obtain ⟨j, rfl⟩ := (hrange y).1 hy
      rw [e.injective.eq_iff, hg, hg] at h
      exact hxy (by rw [h])
    refine ⟨fun x => e (g x), fun x hx y hy hxy _ => hgi x hx y hy hxy, ?_⟩
    intro a b c d hab hbc hcd hda hac hbd
    have e1 : s(a, b) ∈ G.edgeSet := hab
    have e2 : s(b, c) ∈ G.edgeSet := hbc
    have e3 : s(c, d) ∈ G.edgeSet := hcd
    have e4 : s(d, a) ∈ G.edgeSet := hda
    have hab' := hab.ne
    have hbc' := hbc.ne
    have hcd' := hcd.ne
    have hda' := hda.ne
    have n12 : s(a, b) ≠ s(b, c) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have n13 : s(a, b) ≠ s(c, d) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have n14 : s(a, b) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have n23 : s(b, c) ≠ s(c, d) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have n24 : s(b, c) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have n34 : s(c, d) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hgi _ e1 _ e2 n12, hgi _ e1 _ e3 n13, hgi _ e1 _ e4 n14⟩,
      ⟨hgi _ e2 _ e3 n23, hgi _ e2 _ e4 n24⟩, hgi _ e3 _ e4 n34⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  · rintro k ⟨col, hp, hc⟩
    have hci : Function.Injective (fun i => col (f i)) := by
      intro i j hij
      by_contra hne
      rcases hconf i j hne with hv | ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hbd, hi, hj⟩
      · exact hp (f i) ((hrange _).2 ⟨i, rfl⟩) (f j) ((hrange _).2 ⟨j, rfl⟩)
          (fun h => hne (hinj h)) hv hij
      · have := hc a b c d hab hbc hcd hda hac hbd
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at this
        apply this.1.2.1
        simpa [hi, hj] using hij
    simpa using Fintype.card_le_of_injective _ hci

theorem c4 : qB (SimpleGraph.cycleGraph 4) = 4 := by
  have h := key (ι := Fin 4) (SimpleGraph.cycleGraph 4) (fun i => s(i, i + 1)) (by decide)
    (by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj]
        revert a b
        decide)
    (by
      simp only [SimpleGraph.cycleGraph_adj]
      decide)
  simpa using h

theorem k4e : qB ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}) = 5 := by
  have h := key (ι := Fin 5) ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)})
    (fun i => s(![0, 0, 0, 1, 1] i, ![1, 2, 3, 2, 3] i)) (by decide)
    (by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
        simp only [SimpleGraph.top_adj, Set.mem_singleton_iff]
        revert a b
        decide)
    (by
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
      decide)
  simpa using h

theorem k2n (n : ℕ) (hn : 2 ≤ n) : qB (completeBipartiteGraph (Fin 2) (Fin n)) = 2 * n := by
  have : NeZero n := ⟨by omega⟩
  have h := key (ι := Fin 2 × Fin n) (completeBipartiteGraph (Fin 2) (Fin n))
    (fun p => s(Sum.inl p.1, Sum.inr p.2))
    (by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Sum.inl.injEq] at h1
        rw [Sum.inr.injEq] at h2
        exact Prod.ext h1 h2
      · cases h1)
    (by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet]
        rcases a with a | a <;> rcases b with b | b
        · simp [completeBipartiteGraph]
        · simp [completeBipartiteGraph]
        · simp [completeBipartiteGraph]
        · simp [completeBipartiteGraph])
    (by
      rintro ⟨i, j⟩ ⟨i', j'⟩ hne
      by_cases hi : i = i'
      · exact Or.inl ⟨Sum.inl i, by simp, by simp [hi]⟩
      by_cases hj : j = j'
      · exact Or.inl ⟨Sum.inr j, by simp, by simp [hj]⟩
      refine Or.inr ⟨Sum.inl i, Sum.inr j, Sum.inl i', Sum.inr j', ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · simp [completeBipartiteGraph]
      · simp [completeBipartiteGraph]
      · simp [completeBipartiteGraph]
      · simp [completeBipartiteGraph]
      · simpa using hi
      · simpa using hj)
  simpa using h

end OMA.Proof_arxiv_2408_09059

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09059.main :=
  ⟨OMA.Proof_arxiv_2408_09059.c4, OMA.Proof_arxiv_2408_09059.k4e, OMA.Proof_arxiv_2408_09059.k2n⟩

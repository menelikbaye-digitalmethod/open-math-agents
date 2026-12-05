import OMAStatements.S_arxiv_2603_04876
import Mathlib

-- Proposition 3.2 and Lemma 3.4 of arXiv:2603.04876. For a maximal matching M, a maximal
-- independent subset A of the vertices covered by M has N(A) a vertex cover and |A| ≤ |M|.
-- For the bound (n-1)/2: if M misses a vertex, the same A works; otherwise pick an edge xw
-- with x outside the matching edge e2 of w and extend {x} to a maximal independent set among
-- the vertices outside e2 that are not adjacent to x.

namespace OMA.Proof_arxiv_2603_04876

open OMA.S_arxiv_2603_04876

variable {V : Type}

theorem ext_indep [Fintype V] (G : SimpleGraph V) (S I : Finset V) (hIS : I ⊆ S)
    (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    ∃ A : Finset V, I ⊆ A ∧ A ⊆ S ∧ (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∧
      ∀ s ∈ S, s ∉ A → ∃ a ∈ A, G.Adj a s := by
  classical
  obtain ⟨A, hIA, hA⟩ := Finite.exists_le_maximal
    (p := fun A : Finset V => A ⊆ S ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ⟨hIS, hI⟩
  refine ⟨A, hIA, hA.prop.1, hA.prop.2, fun s hs hsA => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h := hA.2 (y := insert s A) ⟨Finset.insert_subset hs hA.prop.1, ?_⟩
    (Finset.subset_insert _ _)
  · exact hsA (h (Finset.mem_insert_self _ _))
  · intro a ha b hb
    rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
    · rw [ha, hb]; exact G.irrefl
    · rw [ha]; exact fun h => hcon b hb h.symm
    · rw [hb]; exact hcon a ha
    · exact hA.prop.2 a ha b hb

theorem card_le (G : SimpleGraph V) (A : Finset V) (N : Finset (Sym2 V))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) (hN : ∀ e ∈ N, e ∈ G.edgeSet)
    (h : ∀ a ∈ A, ∃ e ∈ N, a ∈ e) : A.card ≤ N.card := by
  classical
  refine Finset.card_le_card_of_forall_subsingleton (fun a e => a ∈ e) h ?_
  intro e he a ha b hb
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
  by_contra hab
  have hE := hN e he
  rw [(Sym2.mem_and_mem_iff hab).1 ⟨ha.2, hb.2⟩, SimpleGraph.mem_edgeSet] at hE
  exact hA a ha.1 b hb.1 hE

theorem two_card_le (G : SimpleGraph V) (A T : Finset V) (N : Finset (Sym2 V))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) (hN : IsMatching G N) (hAT : A ⊆ T)
    (h : ∀ a ∈ A, ∃ e ∈ N, a ∈ e) (hT : ∀ e ∈ N, ∀ u ∈ e, u ∈ T) :
    2 * A.card ≤ T.card := by
  classical
  have h1 := card_le G A N hA hN.1 h
  have h2 : N.card ≤ (T \ A).card := by
    refine Finset.card_le_card_of_forall_subsingleton (fun e b => b ∈ e) ?_ ?_
    · intro e he
      have hE := hN.1 e he
      have hT' := hT e he
      induction e using Sym2.ind with
      | _ p q =>
        rw [SimpleGraph.mem_edgeSet] at hE
        by_cases hp : p ∈ A
        · refine ⟨q, Finset.mem_sdiff.2 ⟨hT' q (Sym2.mem_mk_right p q), fun hq => ?_⟩,
            Sym2.mem_mk_right p q⟩
          exact hA p hp q hq hE
        · exact ⟨p, Finset.mem_sdiff.2 ⟨hT' p (Sym2.mem_mk_left p q), hp⟩,
            Sym2.mem_mk_left p q⟩
    · intro b _ e he f hf
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at he hf
      exact hN.2 e he.1 f hf.1 b he.2 hf.2
  have h3 := Finset.card_sdiff_add_card_eq_card hAT
  omega

theorem cover_of_max (G : SimpleGraph V) (M : Finset (Sym2 V)) (hM : Maximal (IsMatching G) M)
    (u w : V) (huw : G.Adj u w) : (∃ e ∈ M, u ∈ e) ∨ (∃ e ∈ M, w ∈ e) := by
  classical
  by_contra hcon
  push_neg at hcon
  have hins : IsMatching G (insert s(u, w) M) := by
    refine ⟨fun e he => ?_, fun e he f hf v hve hvf => ?_⟩
    · rcases Finset.mem_insert.1 he with he | he
      · rw [he]; exact huw
      · exact hM.prop.1 e he
    · rcases Finset.mem_insert.1 he with he | he <;>
        rcases Finset.mem_insert.1 hf with hf | hf
      · rw [he, hf]
      · exfalso
        rw [he] at hve
        rcases Sym2.mem_iff.1 hve with hv | hv
        · exact hcon.1 f hf (hv ▸ hvf)
        · exact hcon.2 f hf (hv ▸ hvf)
      · exfalso
        rw [hf] at hvf
        rcases Sym2.mem_iff.1 hvf with hv | hv
        · exact hcon.1 e he (hv ▸ hve)
        · exact hcon.2 e he (hv ▸ hve)
      · exact hM.prop.2 e he f hf v hve hvf
  have h := hM.2 hins (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
  exact hcon.1 _ h (Sym2.mem_mk_left u w)

theorem part1 [Fintype V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : Maximal (IsMatching G) M) :
    ∃ A : Finset V, IsVSet G A ∧ A.card ≤ M.card ∧ ∀ a ∈ A, ∃ e ∈ M, a ∈ e := by
  classical
  obtain ⟨A, -, hAS, hA, hmax⟩ := ext_indep G (Finset.univ.filter fun v => ∃ e ∈ M, v ∈ e) ∅
    (Finset.empty_subset _) (by simp)
  have hcov : ∀ a ∈ A, ∃ e ∈ M, a ∈ e := fun a ha => (Finset.mem_filter.1 (hAS ha)).2
  refine ⟨A, ⟨hA, fun u w huw => ?_⟩, card_le G A M hA hM.prop.1 hcov, hcov⟩
  rcases cover_of_max G M hM u w huw with hu | hw
  · by_cases huA : u ∈ A
    · exact Or.inr ⟨u, huA, huw⟩
    · exact Or.inl (hmax u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) huA)
  · by_cases hwA : w ∈ A
    · exact Or.inl ⟨w, hwA, huw.symm⟩
    · exact Or.inr (hmax w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩) hwA)

theorem part2 [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (M : Finset (Sym2 V)) (hM : Maximal (IsMatching G) M) :
    ∃ A : Finset V, IsVSet G A ∧ 2 * A.card + 1 ≤ Fintype.card V := by
  classical
  by_cases hall : ∀ v : V, ∃ e ∈ M, v ∈ e
  · -- every vertex is covered by M
    obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨e1, he1, hv0⟩ := hall v0
    obtain ⟨c, hc⟩ : ∃ c, c ∉ e1 := by
      obtain ⟨v1, h1⟩ := Sym2.mem_iff_exists.1 hv0
      have hlt : ({v0, v1} : Finset V).card < (Finset.univ : Finset V).card := by
        have := Finset.card_le_two (a := v0) (b := v1)
        rw [Finset.card_univ]; omega
      obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨c, fun hce => hc ?_⟩
      rw [h1] at hce
      rcases Sym2.mem_iff.1 hce with h | h <;> simp [h]
    obtain ⟨p⟩ := hG.preconnected v0 c
    obtain ⟨d, -, hdx, hdw⟩ := p.exists_boundary_dart {v | v ∈ e1} hv0 hc
    have hxw : G.Adj d.fst d.snd := d.adj
    generalize d.fst = x at hdx hxw
    generalize d.snd = w at hdw hxw
    simp only [Set.mem_setOf_eq] at hdx hdw
    obtain ⟨e2, he2, hwe2⟩ := hall w
    have hxe2 : x ∉ e2 := fun hx => hdw (hM.prop.2 e1 he1 e2 he2 x hdx hx ▸ hwe2)
    obtain ⟨w', hw'⟩ := Sym2.mem_iff_exists.1 hwe2
    obtain ⟨A, hxA, hAS, hA, hmax⟩ := ext_indep G
      (Finset.univ.filter fun v => v ∉ e2 ∧ ¬ G.Adj x v) {x}
      (by simp [hxe2]) (by simp)
    have hxA' : x ∈ A := hxA (Finset.mem_singleton_self x)
    have hS : ∀ a ∈ A, a ∉ e2 ∧ ¬ G.Adj x a := fun a ha => (Finset.mem_filter.1 (hAS ha)).2
    -- every vertex other than w' lies in A or N(A)
    have hdom : ∀ v, v ≠ w' → v ∈ A ∨ ∃ a ∈ A, G.Adj a v := by
      intro v hv
      by_cases hxv : G.Adj x v
      · exact Or.inr ⟨x, hxA', hxv⟩
      by_cases hve : v ∈ e2
      · rw [hw'] at hve
        rcases Sym2.mem_iff.1 hve with h | h
        · exact absurd (h ▸ hxw) hxv
        · exact absurd h hv
      by_cases hvA : v ∈ A
      · exact Or.inl hvA
      · exact Or.inr (hmax v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hve, hxv⟩) hvA)
    refine ⟨A, ⟨hA, fun u v huv => ?_⟩, ?_⟩
    · by_contra hcon
      push_neg at hcon
      have hu : u = w' := by
        by_contra hu
        rcases hdom u hu with h | ⟨a, ha, hau⟩
        · exact hcon.2 u h huv
        · exact hcon.1 a ha hau
      have hv : v = w' := by
        by_contra hv
        rcases hdom v hv with h | ⟨a, ha, hav⟩
        · exact hcon.1 v h huv.symm
        · exact hcon.2 a ha hav
      exact G.irrefl (hu ▸ hv ▸ huv)
    · have hMe : IsMatching G (M.erase e2) :=
        ⟨fun e he => hM.prop.1 e (Finset.mem_of_mem_erase he),
          fun e he f hf => hM.prop.2 e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf)⟩
      have h2 := two_card_le G A (Finset.univ.filter fun v => v ∉ e2) (M.erase e2) hA hMe
        (fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hS a ha).1⟩)
        (fun a ha => by
          obtain ⟨e, he, hae⟩ := hall a
          refine ⟨e, Finset.mem_erase.2 ⟨fun h => (hS a ha).1 (h ▸ hae), he⟩, hae⟩)
        (fun e he u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hu2 =>
          (Finset.mem_erase.1 he).1 (hM.prop.2 e (Finset.mem_of_mem_erase he) e2 he2 u hu hu2)⟩)
      have h3 : (Finset.univ.filter fun v => v ∉ e2).card < Fintype.card V :=
        Finset.card_lt_univ_of_notMem (x := w) (by simp [hwe2])
      omega
  · push_neg at hall
    obtain ⟨t, ht⟩ := hall
    obtain ⟨A, hAV, -, hcov⟩ := part1 G M hM
    refine ⟨A, hAV, ?_⟩
    have h2 := two_card_le G A (Finset.univ.filter fun v => ∃ e ∈ M, v ∈ e) M hAV.1 hM.prop
      (fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _, hcov a ha⟩) hcov
      (fun e he u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, e, he, hu⟩)
    have h3 : (Finset.univ.filter fun v => ∃ e ∈ M, v ∈ e).card < Fintype.card V :=
      Finset.card_lt_univ_of_notMem (x := t) (by simpa using ht)
    omega

end OMA.Proof_arxiv_2603_04876

open OMA.S_arxiv_2603_04876 OMA.Proof_arxiv_2603_04876 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_04876.main := by
  classical
  intro V _ G
  refine ⟨fun hG hn => ?_, ?_⟩
  · obtain ⟨M0, -, hM0⟩ := Finite.exists_le_maximal (p := IsMatching G) (a := ∅)
      ⟨by simp, by simp⟩
    have hne : {k | ∃ M : Finset (Sym2 V), Maximal (IsMatching G) M ∧ M.card = k}.Nonempty :=
      ⟨_, M0, hM0, rfl⟩
    obtain ⟨M, hM, hMc⟩ := Nat.sInf_mem hne
    obtain ⟨A, hA, hAc, -⟩ := part1 G M hM
    obtain ⟨B, hB, hBc⟩ := part2 G hG hn M0 hM0
    have h1 : vNumber G ≤ A.card := Nat.sInf_le ⟨A, hA, rfl⟩
    have h2 : vNumber G ≤ B.card := Nat.sInf_le ⟨B, hB, rfl⟩
    refine le_min ?_ ?_
    · unfold edgeDominationNumber; omega
    · omega
  · intro x y z hxy hyz hy hz A hA
    rcases hA.2 y z hyz with ⟨a, ha, hay⟩ | ⟨a, ha, haz⟩
    · rcases hy a hay.symm with h | h
      · exact Or.inl (h ▸ ha)
      · exact Or.inr (Or.inr (h ▸ ha))
    · exact Or.inr (Or.inl (hz a haz.symm ▸ ha))

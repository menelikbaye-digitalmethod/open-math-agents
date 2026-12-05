import FormalConjectures.Wikipedia.LovaszPlummerConjecture

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R2 of Sheehan's conjecture (1977).
-- Credit: @Goidelg
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
A structural reduction of Sheehan's conjecture via Thomason's Hamiltonian-pair rerouting (1978,
Theorem 2.1) for edge-disjoint Hamiltonian paths.

Inside `main`, we prove from `H1` alone that any 4-regular Hamiltonian graph `(G, c)` without a
second Hamiltonian cycle must satisfy:
1. Its chord complement `F = G \ c.toSubgraph.spanningCoe` is disconnected.
2. No two cycle edges admit a parallel 2-chord switch along `c`.
3. Every nontrivial cut `S` (`2 ≤ S.card`, `2 ≤ Sᶜ.card`) of size at most 4 contains a whole
   connected component of `F` on both shores `S` and `Sᶜ`.
-/

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2
open SimpleGraph Finset LovaszPlummerConjecture

private lemma rim_degree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : IsHamiltonianCycle G c)
    [DecidableRel c.toSubgraph.spanningCoe.Adj] (x : V) :
    c.toSubgraph.spanningCoe.degree x = 2 := by
  let R := c.toSubgraph.spanningCoe
  have hcard : (R.neighborSet x).ncard = R.degree x := by
    rw [Set.ncard_eq_toFinset_card']
    exact R.card_neighborFinset_eq_degree x
  exact hcard.symm.trans (hc.1.ncard_neighborSet_toSubgraph_eq_two (hc.2 x))

private lemma comp_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfour : ∀ u, G.degree u = 4)
    {v : V} (c : G.Walk v v) (hc : IsHamiltonianCycle G c)
    [DecidableRel (G \ c.toSubgraph.spanningCoe).Adj] (x : V) :
    (G \ c.toSubgraph.spanningCoe).degree x = 2 := by
  classical
  let R := c.toSubgraph.spanningCoe
  have hsub : R.neighborFinset x ⊆ G.neighborFinset x := fun y hy =>
    (G.mem_neighborFinset ..).mpr (c.toSubgraph.spanningCoe_le ((R.mem_neighborFinset ..).mp hy))
  have hR : R.degree x = 2 := rim_degree hc x
  have hnf : (G \ c.toSubgraph.spanningCoe).neighborFinset x =
      G.neighborFinset x \ R.neighborFinset x := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_sdiff, sdiff_adj, R]
  rw [← card_neighborFinset_eq_degree, hnf, card_sdiff_of_subset hsub,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hfour x, hR]

private lemma five_le_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfour : ∀ u, G.degree u = 4) (v : V) :
    5 ≤ Fintype.card V := by
  have hlt := G.degree_lt_card_verts v
  rw [hfour v] at hlt
  omega

private lemma walkOfChain_exists {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl),
      p.support = l ∧ p.length + 1 = l.length ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : ℕ, ∃ (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, by simp, by simp, ?_⟩
      intro e; simp
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hadj_t : ∀ i : ℕ, (hi : i + 1 < (b :: t').length) →
          G.Adj (b :: t')[i] (b :: t')[i + 1] := by
        intro i hi
        have h1 := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := ih ht_ne hadj_t
      have hab : G.Adj a ((b :: t').head ht_ne) := hadj 0 (by simp)
      refine ⟨(Walk.cons hab q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
          (List.getLast_cons ht_ne).symm, ?_, ?_, ?_⟩
      · simp only [Walk.support_copy, Walk.support_cons, hq_sup]
      · rw [Walk.length_copy, Walk.length_cons, hq_len]; rfl
      · intro e
        simp only [Walk.edges_copy, Walk.edges_cons, List.mem_cons, hq_edges]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; rfl
          | succ i' =>
            right
            exact ⟨i', by simp only [List.length_cons] at hi ⊢; omega, by simp⟩

private lemma fin_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 = n then 0 else i.val + 1 := by
  rw [Fin.val_add, fin_one_val hn]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma list_nodup_of_toFinset_card_ge {α : Type*} [DecidableEq α] {l : List α}
    (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  have hsub : l.dedup.Sublist l := List.dedup_sublist l
  have htf : l.dedup.toFinset = l.toFinset := by ext a; simp
  have hlen : l.dedup.length = l.length := by
    have h1 : l.dedup.length = l.toFinset.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup l), htf]
    have h2 : l.dedup.length ≤ l.length := hsub.length_le
    omega
  rw [← hsub.eq_of_length hlen]
  exact List.nodup_dedup l

private lemma sym2_cycle_edge_inj {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Type}
    (f : Fin n ≃ V) {i j : Fin n} (h : s(f i, f (i + 1)) = s(f j, f (j + 1))) :
    i = j := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact f.injective h1
  · have hi : i = j + 1 := f.injective h1
    have hj : i + 1 = j := f.injective h2
    have h2eq : (j + 1) + 1 = j := by rw [← hi, hj]
    have hval := congrArg Fin.val h2eq
    have hval' : (j.val + 2) % n = j.val := by
      simpa [Fin.val_add, fin_one_val (by omega : 2 ≤ n), Nat.add_assoc, Nat.mod_add_mod] using hval
    have hmod : (j.val + 2) % n = if j.val + 2 < n then j.val + 2 else j.val + 2 - n := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hlt2 : j.val + 2 - n < n := by omega
        have heq : j.val + 2 = (j.val + 2 - n) + n := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod] at hval'
    split_ifs at hval' <;> omega

private lemma hamCycle_of_fin_ordering {V : Type} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (G : SimpleGraph V)
    (f : Fin n ≃ V) (hadj : ∀ i : Fin n, G.Adj (f i) (f (i + 1))) :
    ∃ (d : G.Walk (f 0) (f 0)), IsHamiltonianCycle G d ∧
      ∀ x y : V, s(x, y) ∈ d.edges ↔ ∃ i : Fin n, s(x, y) = s(f i, f (i + 1)) := by
  let l : List V := (List.finRange n).map f ++ [f 0]
  have hl_len : l.length = n + 1 := by simp [l]
  have hl_ne : l ≠ [] := by intro h; rw [h] at hl_len; simp at hl_len
  have hl_get : ∀ i : ℕ, (hi : i < l.length) →
      l[i] = if h : i < n then f ⟨i, h⟩ else f 0 := by
    intro i hi
    dsimp only [l]
    by_cases h : i < n
    · rw [List.getElem_append_left (by simp [h]), List.getElem_map, List.getElem_finRange]
      simp [h]
    · have hi_eq : i = n := by omega
      subst hi_eq
      rw [List.getElem_append_right (by simp)]
      simp
  have hl_head : l.head hl_ne = f 0 := by
    rw [List.head_eq_getElem_zero, hl_get 0 (by omega)]
    have h0 : 0 < n := by omega
    simp only [h0, ↓reduceDIte]
    rfl
  have hl_last : l.getLast hl_ne = f 0 := by
    simp [l]
  have hl_adj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1] := by
    intro i hi
    have hi_lt : i < n := by omega
    rw [hl_get i (by omega), hl_get (i + 1) hi]
    simp only [hi_lt, ↓reduceDIte]
    by_cases h1 : i + 1 < n
    · simp only [h1, ↓reduceDIte]
      have hsucc : (⟨i, hi_lt⟩ : Fin n) + 1 = ⟨i + 1, h1⟩ := by
        ext; rw [fin_add_one_val (by omega)]; simp [show i + 1 ≠ n by omega]
      rw [← hsucc]
      exact hadj ⟨i, hi_lt⟩
    · simp only [h1, ↓reduceDIte]
      have hsucc : (⟨i, hi_lt⟩ : Fin n) + 1 = 0 := by
        ext; rw [fin_add_one_val (by omega)]; simp [show i + 1 = n by omega]
      rw [← hsucc]
      exact hadj ⟨i, hi_lt⟩
  obtain ⟨p, hp_sup, hp_len, hp_edges⟩ := walkOfChain_exists G l hl_ne hl_adj
  let d : G.Walk (f 0) (f 0) := p.copy hl_head hl_last
  have hd_sup : d.support = l := by simp [d, hp_sup]
  have hd_len : d.length = n := by
    have : d.length + 1 = n + 1 := by simp [d, hp_len, hl_len]
    omega
  have hd_edges : ∀ x y : V, s(x, y) ∈ d.edges ↔ ∃ i : Fin n, s(x, y) = s(f i, f (i + 1)) := by
    intro x y
    rw [show d.edges = p.edges from Walk.edges_copy p hl_head hl_last, hp_edges]
    constructor
    · rintro ⟨i, hi, heq⟩
      have hi_lt : i < n := by omega
      refine ⟨⟨i, hi_lt⟩, ?_⟩
      rw [hl_get i (by omega), hl_get (i + 1) hi] at heq
      simp only [hi_lt, ↓reduceDIte] at heq
      by_cases h1 : i + 1 < n
      · simp only [h1, ↓reduceDIte] at heq
        have hsucc : (⟨i, hi_lt⟩ : Fin n) + 1 = ⟨i + 1, h1⟩ := by
          ext; rw [fin_add_one_val (by omega)]; simp [show i + 1 ≠ n by omega]
        rwa [hsucc]
      · simp only [h1, ↓reduceDIte] at heq
        have hsucc : (⟨i, hi_lt⟩ : Fin n) + 1 = 0 := by
          ext; rw [fin_add_one_val (by omega)]; simp [show i + 1 = n by omega]
        rwa [hsucc]
    · rintro ⟨i, heq⟩
      refine ⟨i.val, by omega, ?_⟩
      rw [hl_get i.val (by omega), hl_get (i.val + 1) (by omega)]
      simp only [i.isLt, ↓reduceDIte]
      by_cases h1 : i.val + 1 < n
      · simp only [h1, ↓reduceDIte]
        have hsucc : i + 1 = ⟨i.val + 1, h1⟩ := by
          ext; rw [fin_add_one_val (by omega)]; simp [show i.val + 1 ≠ n by omega]
        rwa [← hsucc]
      · simp only [h1, ↓reduceDIte]
        have hsucc : i + 1 = 0 := by
          ext; rw [fin_add_one_val (by omega)]; simp [show i.val + 1 = n by omega]
        rwa [← hsucc]
  have hd_ham : ∀ w : V, w ∈ d.support := by
    intro w
    rw [hd_sup]
    refine List.mem_append_left _ ?_
    rw [List.mem_map]
    exact ⟨f.symm w, List.mem_finRange _, f.apply_symm_apply w⟩
  have hd_tail_nodup : d.support.tail.Nodup := by
    rw [hd_sup]
    have htail : l.tail = ((List.finRange n).map f).tail ++ [f 0] := by
      have hne : ((List.finRange n).map f) ≠ [] := by simp [show n ≠ 0 by omega]
      exact List.tail_append_of_ne_nil hne
    rw [htail, List.nodup_append]
    refine ⟨((List.nodup_finRange n).map f.injective).tail, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    intro hxeq
    subst hxeq
    have hnd : ((List.finRange n).map f).Nodup := (List.nodup_finRange n).map f.injective
    have hhead : ((List.finRange n).map f) = f 0 :: ((List.finRange n).map f).tail := by
      have hne : (List.finRange n).map f ≠ [] := by simp [show n ≠ 0 by omega]
      have h0 : ((List.finRange n).map f).head hne = f 0 := by
        rw [List.head_eq_getElem_zero, List.getElem_map, List.getElem_finRange]
        rfl
      conv_lhs => rw [← List.cons_head_tail hne, h0]
    rw [hhead, List.nodup_cons] at hnd
    exact hnd.1 hx
  have hd_edges_nodup : d.edges.Nodup := by
    have hcard_le : n ≤ d.edges.toFinset.card := by
      have hsub : (Finset.univ.image (fun i : Fin n => s(f i, f (i + 1)))) ⊆ d.edges.toFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        rw [List.mem_toFinset]
        exact (hd_edges _ _).mpr ⟨i, rfl⟩
      have hinj : Set.InjOn (fun i : Fin n => s(f i, f (i + 1))) (Finset.univ : Finset (Fin n)) :=
        fun i _ j _ h => sym2_cycle_edge_inj hn f h
      have hcard_img : (Finset.univ.image (fun i : Fin n => s(f i, f (i + 1)))).card = n := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
      linarith [Finset.card_le_card hsub]
    have hlen_e : d.edges.length = n := by rw [Walk.length_edges, hd_len]
    exact list_nodup_of_toFinset_card_ge (by omega)
  have hd_ne : d ≠ Walk.nil := by
    intro h; rw [h] at hd_len; simp at hd_len; omega
  have hd_cyc : d.IsCycle := ⟨⟨⟨hd_edges_nodup⟩, hd_ne⟩, hd_tail_nodup⟩
  exact ⟨d, ⟨hd_cyc, hd_ham⟩, hd_edges⟩

private lemma cycle_indexing {V : Type} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (v : V) (c : G.Walk v v)
    (hc : IsHamiltonianCycle G c) :
    3 ≤ Fintype.card V ∧
    ∃ (e : Fin (Fintype.card V) ≃ V),
      (∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1))) ∧
      (∀ x y : V, s(x, y) ∈ c.edges ↔
        ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1))) := by
  have hcyc : c.IsCycle := hc.1
  have hham : ∀ w, w ∈ c.support := hc.2
  have h3 : 3 ≤ c.length := hcyc.three_le_length
  have hnodup : c.support.dropLast.Nodup := hcyc.nodup_dropLast_support
  have hlen_sup : c.support.length = c.length + 1 := Walk.length_support c
  have hlen_dl : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, hlen_sup]; omega
  have hmem_dl : ∀ w : V, w ∈ c.support.dropLast := by
    intro w
    have hw := hham w
    have hne : c.support ≠ [] := Walk.support_ne_nil c
    have hsplit : c.support = c.support.dropLast ++ [c.support.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hw
    · have hlast : c.support.getLast hne = v := Walk.getLast_support c
      have hpos : 0 < c.support.dropLast.length := by rw [hlen_dl]; omega
      have h0 : c.support.dropLast[0] = v := by
        rw [List.getElem_dropLast (by omega), ← List.head_eq_getElem_zero hne, Walk.head_support c]
      have hmem : v ∈ c.support.dropLast :=
        Eq.subst (motive := fun x => x ∈ c.support.dropLast) h0 (List.getElem_mem hpos)
      rwa [hlast]
  have hcard : c.length = Fintype.card V := by
    have h1 : c.support.dropLast.toFinset = Finset.univ := by
      ext w; simp [hmem_dl w]
    have h2 := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, hlen_dl] at h2
    exact h2
  have hn3 : 3 ≤ Fintype.card V := hcard ▸ h3
  have hbij : Function.Bijective (fun i : Fin (Fintype.card V) =>
      c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => ?_, by simp⟩
    exact Fin.ext (hnodup.getElem_inj_iff.mp hij)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective _ hbij
  have he_def : ∀ i : Fin (Fintype.card V),
      e i = c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt) :=
    fun _ => rfl
  have hgetVert_eq : ∀ i : ℕ, (hi : i < Fintype.card V) →
      c.getVert i = e ⟨i, hi⟩ := by
    intro i hi
    rw [he_def, Walk.getVert_eq_support_getElem c (by rw [hcard]; omega),
      List.getElem_dropLast]
  have hlast_eq : c.getVert (Fintype.card V) = e ⟨0, by omega⟩ := by
    calc
      c.getVert (Fintype.card V) = c.getVert c.length := by rw [hcard]
      _ = v := Walk.getVert_length c
      _ = c.support.head (Walk.support_ne_nil c) := (Walk.head_support c).symm
      _ = c.support[0]'(by rw [hlen_sup]; omega) := List.head_eq_getElem_zero _
      _ = c.support.dropLast[0]'(by rw [hlen_dl]; omega) := (List.getElem_dropLast _).symm
      _ = e ⟨0, by omega⟩ := (he_def ⟨0, by omega⟩).symm
  have hfin_last : ∀ i : Fin (Fintype.card V), i.val + 1 = Fintype.card V →
      i + 1 = ⟨0, by omega⟩ := fun i h => by
    ext; rw [fin_add_one_val (by omega)]; simp [h]
  have hfin_lt : ∀ (i : Fin (Fintype.card V)) (hlt : i.val + 1 < Fintype.card V),
      i + 1 = ⟨i.val + 1, hlt⟩ := fun i hlt => by
    ext; rw [fin_add_one_val (by omega)]; simp [show i.val + 1 ≠ Fintype.card V by omega]
  have hadj : ∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1)) := by
    intro i
    have hi_len : i.val < c.length := by rw [hcard]; exact i.isLt
    have hadj_i := c.adj_getVert_succ hi_len
    rw [hgetVert_eq i.val i.isLt] at hadj_i
    by_cases hlast : i.val + 1 = Fintype.card V
    · have hi1 := hfin_last i hlast
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by rw [hlast, hi1]; exact hlast_eq
      rwa [hgv] at hadj_i
    · have hi_lt : i.val + 1 < Fintype.card V := by omega
      have hi1 := hfin_lt i hi_lt
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by
        rw [hi1]; exact hgetVert_eq (i.val + 1) hi_lt
      rwa [hgv] at hadj_i
  have hedges : ∀ x y : V, s(x, y) ∈ c.edges ↔
      ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1)) := by
    intro x y
    rw [Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i, hi, hs⟩
      have hiV : i < Fintype.card V := hcard ▸ hi
      refine ⟨⟨i, hiV⟩, ?_⟩
      rw [← hs, hgetVert_eq i hiV]
      by_cases hlast : i + 1 = Fintype.card V
      · have hi1 := hfin_last ⟨i, hiV⟩ hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt ⟨i, hiV⟩ hi_lt
        rw [hi1, hgetVert_eq (i + 1) hi_lt]
    · rintro ⟨i, hs⟩
      refine ⟨i.val, by rw [hcard]; exact i.isLt, ?_⟩
      rw [hs, hgetVert_eq i.val i.isLt]
      by_cases hlast : i.val + 1 = Fintype.card V
      · have hi1 := hfin_last i hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i.val + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt i hi_lt
        rw [hi1, hgetVert_eq (i.val + 1) hi_lt]
  exact ⟨hn3, e, hadj, hedges⟩

private lemma second_cycle_of_two_switch {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfour : ∀ u, G.degree u = 4)
    {v : V} (c : G.Walk v v)
    {n : ℕ} [NeZero n] (e : Fin n ≃ V)
    (hrim : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1)))
    (i j : Fin n)
    (hij : G.Adj (e i) (e j)) (hi1j1 : G.Adj (e (i + 1)) (e (j + 1)))
    (hni : s(e i, e j) ∉ c.edges) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset := by
  have hn5 : 5 ≤ n := by
    have hcard : n = Fintype.card V := by
      simpa [Fintype.card_fin] using Fintype.card_congr e
    rw [hcard]
    exact five_le_card G hfour v
  let e' : Fin n ≃ V := (Equiv.addRight i).trans e
  have he'_def : ∀ k : Fin n, e' k = e (k + i) := fun _ => rfl
  have he'_rim : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ k : Fin n, s(x, y) = s(e' k, e' (k + 1)) := by
    intro x y
    rw [hrim]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - i, ?_⟩
      simpa only [he'_def, sub_add_cancel, add_right_comm] using hk
    · rintro ⟨k, hk⟩
      refine ⟨k + i, ?_⟩
      simpa only [he'_def, add_right_comm] using hk
  have he'_adj : ∀ k : Fin n, G.Adj (e' k) (e' (k + 1)) := by
    intro k
    have hmem : s(e' k, e' (k + 1)) ∈ c.edges := (he'_rim _ _).mpr ⟨k, rfl⟩
    exact c.adj_of_mem_edges hmem
  let j0 : Fin n := j - i
  let m : ℕ := j0.val
  have hm_lt : m < n := j0.isLt
  have h0m : G.Adj (e' 0) (e' j0) := by
    simpa only [he'_def, zero_add, j0, sub_add_cancel] using hij
  have h1m1 : G.Adj (e' 1) (e' (j0 + 1)) := by
    have : e' 1 = e (i + 1) := by simp [he'_def, add_comm]
    have : e' (j0 + 1) = e (j + 1) := by
      simp [he'_def, j0, add_right_comm, sub_add_cancel]
    rwa [‹e' 1 = e (i + 1)›, ‹e' (j0 + 1) = e (j + 1)›]
  have hni' : s(e' 0, e' j0) ∉ c.edges := by
    simpa only [he'_def, zero_add, j0, sub_add_cancel] using hni
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have hj0 : j0 = 0 := Fin.ext hm0
    rw [hj0] at h0m
    exact G.loopless.irrefl _ h0m
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have hj0 : j0 = 1 := Fin.ext (by rw [fin_one_val (by omega)]; exact hm1)
    rw [hj0] at hni'
    exact hni' ((he'_rim _ _).mpr ⟨0, by simp⟩)
  have hm_nen1 : m ≠ n - 1 := by
    intro hmn
    have hj01 : j0 + 1 = 0 := by
      ext; rw [fin_add_one_val (by omega)]; dsimp [m] at hmn; simp [show j0.val + 1 = n by omega]
    apply hni'
    refine (he'_rim _ _).mpr ⟨j0, ?_⟩
    rw [hj01, Sym2.eq_swap]
  have hm_lo : 2 ≤ m := by omega
  have hm_hi : m ≤ n - 2 := by omega
  let σfun : Fin n → Fin n := fun k =>
    if k.val = 0 then ⟨0, by omega⟩
    else if h : k.val ≤ m then ⟨m + 1 - k.val, by omega⟩
    else k
  have hσ_invol : Function.Involutive σfun := by
    intro k
    by_cases h1 : k.val = 0
    · dsimp only [σfun]; simp [h1]; exact Fin.ext h1.symm
    · by_cases h2 : k.val ≤ m
      · dsimp only [σfun]
        simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
        have h3 : m + 1 - k.val ≠ 0 := by omega
        have h4 : m + 1 - k.val ≤ m := by omega
        simp only [h3, ↓reduceIte, h4, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      · dsimp only [σfun]
        simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
  let f : Fin n ≃ V := (Equiv.ofBijective σfun hσ_invol.bijective).trans e'
  have hf_val : ∀ (k : ℕ) (hk : k < n), f ⟨k, hk⟩ =
      if k = 0 then e' ⟨0, by omega⟩
      else if k ≤ m then e' ⟨m + 1 - k, by omega⟩
      else e' ⟨k, hk⟩ := by
    intro k hk
    change e' (σfun ⟨k, hk⟩) = _
    dsimp only [σfun]
    split_ifs <;> rfl
  have hf_adj : ∀ k : Fin n, G.Adj (f k) (f (k + 1)) := by
    intro k
    have hk_lt := k.isLt
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      have hk1_eq : k + 1 = ⟨1, by omega⟩ := by
        ext; rw [fin_add_one_val (by omega)]; simp [hk0, show 1 ≠ n by omega]
      rw [hk1_eq, hk_eq, hf_val 0 (by omega), hf_val 1 (by omega)]
      simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show 1 ≤ m by omega]
      have hm1 : m + 1 - 1 = m := by omega
      have h0eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      have hjeq : (⟨m + 1 - 1, by omega⟩ : Fin n) = j0 := Fin.ext hm1
      rw [h0eq, hjeq]
      exact h0m
    · have hf_k : f k = if k.val = 0 then e' ⟨0, by omega⟩
          else if k.val ≤ m then e' ⟨m + 1 - k.val, by omega⟩
          else e' ⟨k.val, hk_lt⟩ := hf_val k.val hk_lt
      by_cases hkm : k.val < m
      · have hk1_eq : k + 1 = ⟨k.val + 1, by omega⟩ := by
          ext; rw [fin_add_one_val (by omega)]; simp [show k.val + 1 ≠ n by omega]
        rw [hk1_eq, hf_k, hf_val (k.val + 1) (by omega)]
        simp only [hk0, ↓reduceIte, show k.val ≤ m by omega,
          show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ m by omega]
        let t : Fin n := ⟨m - k.val, by omega⟩
        have ht1 : t + 1 = ⟨m + 1 - k.val, by omega⟩ := by
          ext; rw [fin_add_one_val (by omega)]; dsimp [t]
          simp [show m - k.val + 1 ≠ n by omega]; omega
        have ht0 : (⟨m + 1 - (k.val + 1), by omega⟩ : Fin n) = t := by
          ext; dsimp [t]; omega
        rw [ht0, ← ht1]
        exact (he'_adj t).symm
      · by_cases hkeq : k.val = m
        · have hk1_eq : k + 1 = ⟨m + 1, by omega⟩ := by
            ext; rw [fin_add_one_val (by omega)]; simp [hkeq, show m + 1 ≠ n by omega]
          rw [hk1_eq, hf_k, hf_val (m + 1) (by omega)]
          simp only [hk0, ↓reduceIte, show k.val ≤ m by omega,
            show m + 1 ≠ 0 by omega, show ¬ (m + 1 ≤ m) by omega]
          have h1eq : (⟨m + 1 - k.val, by omega⟩ : Fin n) = 1 := by
            ext; rw [fin_one_val (by omega)]; dsimp; omega
          have hm1eq : (⟨m + 1, by omega⟩ : Fin n) = j0 + 1 := by
            ext; rw [fin_add_one_val (by omega)]; simp [show j0.val + 1 ≠ n by omega]; rfl
          rw [h1eq, hm1eq]
          exact h1m1
        · by_cases hklast : k.val + 1 = n
          · have hk1_eq : k + 1 = ⟨0, by omega⟩ := by
              ext; rw [fin_add_one_val (by omega)]; simp [hklast]
            rw [hk1_eq, hf_k, hf_val 0 (by omega)]
            simp only [hk0, ↓reduceIte, show ¬ (k.val ≤ m) by omega]
            rw [← hk1_eq]
            exact he'_adj k
          · have hk1_eq : k + 1 = ⟨k.val + 1, by omega⟩ := by
              ext; rw [fin_add_one_val (by omega)]; simp [hklast]
            rw [hk1_eq, hf_k, hf_val (k.val + 1) (by omega)]
            simp only [hk0, ↓reduceIte, show ¬ (k.val ≤ m) by omega,
              show k.val + 1 ≠ 0 by omega, show ¬ (k.val + 1 ≤ m) by omega]
            rw [← hk1_eq]
            exact he'_adj k
  obtain ⟨d, hd_ham, hd_edges⟩ := hamCycle_of_fin_ordering (by omega : 3 ≤ n) G f hf_adj
  refine ⟨f 0, d, hd_ham, ?_⟩
  intro heq
  have hmem_d : s(e' 0, e' j0) ∈ d.edges.toFinset := by
    rw [List.mem_toFinset, hd_edges]
    refine ⟨0, ?_⟩
    have hf0 : f 0 = e' 0 := by
      change f ⟨0, by omega⟩ = _; rw [hf_val 0 (by omega)]; simp
    have hf1 : f (0 + 1) = e' j0 := by
      have h01 : (0 : Fin n) + 1 = ⟨1, by omega⟩ := by
        ext; rw [fin_add_one_val (by omega)]; simp [show 1 ≠ n by omega]
      rw [h01, hf_val 1 (by omega)]
      simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show 1 ≤ m by omega]
      have hjeq : (⟨m + 1 - 1, by omega⟩ : Fin n) = j0 := Fin.ext (Nat.add_sub_cancel m 1)
      rw [hjeq]
    rw [hf0, hf1]
  rw [heq, List.mem_toFinset] at hmem_d
  exact hni' hmem_d

private lemma not_unique_odd_degree_in_component {W : Type} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (q : K.ConnectedComponent) (x : W) (hx : x ∈ q.supp)
    (hx1 : K.degree x = 1) (hother : ∀ u ∈ q.supp, u ≠ x → K.degree u = 2) : False := by
  classical
  let T : Finset W := Finset.univ.filter (fun u => u ∈ q.supp)
  have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  let Kq := K.induce q.supp
  have hdeg_eq : ∀ u : q.supp, Kq.degree u = K.degree u.1 := by
    intro u
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact hw
    · intro w1 _ w2 _ h
      exact Subtype.ext h
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwq : w ∈ q.supp := q.mem_supp_of_adj_mem_supp u.2 hw
      exact ⟨⟨w, hwq⟩, (Kq.mem_neighborFinset _ _).mpr hw, rfl⟩
  have heven : Even (∑ u : q.supp, Kq.degree u) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hsum : ∑ u : q.supp, Kq.degree u = ∑ u ∈ T, K.degree u := by
    refine Finset.sum_bij (fun (u : q.supp) _ => u.1) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro u hu
      exact ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
    · intro u _; exact hdeg_eq u
  rw [hsum] at heven
  have hsum_er : ∑ u ∈ T.erase x, K.degree u = 2 * (T.erase x).card := by
    have hcongr : ∑ u ∈ T.erase x, K.degree u = ∑ _u ∈ T.erase x, 2 :=
      Finset.sum_congr rfl (fun u hu => hother u
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2 (Finset.ne_of_mem_erase hu))
    rw [hcongr]
    simp [mul_comm]
  have hcalc : ∑ u ∈ T, K.degree u = 1 + 2 * (T.erase x).card := by
    rw [← Finset.add_sum_erase _ _ hxT, hx1, hsum_er]
  rw [hcalc] at heven
  rcases heven with ⟨k, hk⟩
  omega

private lemma path_interior_two_neighbors {W : Type} [DecidableEq W]
    {H : SimpleGraph W} {x z : W} (p : H.Walk x z) (hp : p.IsPath)
    {w : W} (hw : w ∈ p.support) (hwx : w ≠ x) (hwz : w ≠ z) :
    ∃ u₁ u₂ : W, u₁ ≠ u₂ ∧ H.Adj w u₁ ∧ H.Adj w u₂ ∧ u₁ ∈ p.support ∧ u₂ ∈ p.support := by
  have hnd : p.support.Nodup := hp.support_nodup
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hw
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  have hi0 : 0 < i := by
    by_contra h0
    have hi_eq : i = 0 := by omega
    subst hi_eq
    rw [← List.head_eq_getElem_zero (Walk.support_ne_nil p), Walk.head_support] at hget
    exact hwx hget.symm
  have hilast : i + 1 < p.support.length := by
    by_contra hlast
    have hi_eq : i = p.length := by omega
    subst hi_eq
    have : p.support[p.length] = p.getVert p.length :=
      (Walk.getVert_eq_support_getElem p (by omega)).symm
    rw [this, Walk.getVert_length] at hget
    exact hwz hget.symm
  let u₁ := p.support[i - 1]'(by omega)
  let u₂ := p.support[i + 1]'hilast
  have hne : u₁ ≠ u₂ := by
    intro heq
    have := hnd.getElem_inj_iff.mp heq
    omega
  have hadj1 : H.Adj u₁ w := by
    have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
    have hg1 : p.getVert (i - 1) = u₁ := Walk.getVert_eq_support_getElem p (by omega)
    have hg2 : p.getVert (i - 1 + 1) = w := by
      rw [show i - 1 + 1 = i by omega, Walk.getVert_eq_support_getElem p (by omega), hget]
    rwa [hg1, hg2] at h1
  have hadj2 : H.Adj w u₂ := by
    have h2 := p.adj_getVert_succ (i := i) (by omega)
    have hg1 : p.getVert i = w := by
      rw [Walk.getVert_eq_support_getElem p (by omega), hget]
    have hg2 : p.getVert (i + 1) = u₂ := Walk.getVert_eq_support_getElem p (by omega)
    rwa [hg1, hg2] at h2
  exact ⟨u₁, u₂, hne, hadj1.symm, hadj2, List.getElem_mem _, List.getElem_mem _⟩

private lemma path_end_neighbor {W : Type} [DecidableEq W]
    {H : SimpleGraph W} {x z : W} (p : H.Walk x z) (hpos : 0 < p.length) :
    ∃ u : W, H.Adj z u ∧ u ∈ p.support ∧ u = p.getVert (p.length - 1) := by
  have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
  have hlast : p.getVert (p.length - 1 + 1) = z := by
    rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length]
  rw [hlast] at h
  exact ⟨p.getVert (p.length - 1), h.symm, Walk.getVert_mem_support p _, rfl⟩

private lemma path_start_neighbor {W : Type} [DecidableEq W]
    {H : SimpleGraph W} {x z : W} (p : H.Walk x z) (hpos : 0 < p.length) :
    ∃ u : W, H.Adj x u ∧ u ∈ p.support ∧ u = p.getVert 1 := by
  have h := p.adj_getVert_succ (i := 0) hpos
  rw [Walk.getVert_zero] at h
  exact ⟨p.getVert 1, h, Walk.getVert_mem_support p _, rfl⟩

private lemma not_three_neighbors_of_deg_le_two {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {w a b c : W}
    (hdeg : H.degree w ≤ 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : H.Adj w a) (hb : H.Adj w b) (hc : H.Adj w c) : False := by
  have hsub : ({a, b, c} : Finset W) ⊆ H.neighborFinset w := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> exact (H.mem_neighborFinset ..).mpr ‹_›
  have hcard := Finset.card_le_card hsub
  have h3 : ({a, b, c} : Finset W).card = 3 := by simp [hab, hac, hbc]
  rw [h3, card_neighborFinset_eq_degree] at hcard
  omega

private lemma not_two_neighbors_of_deg_one {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {w a b : W}
    (hdeg : H.degree w = 1) (hab : a ≠ b) (ha : H.Adj w a) (hb : H.Adj w b) : False := by
  have hsub : ({a, b} : Finset W) ⊆ H.neighborFinset w := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact (H.mem_neighborFinset ..).mpr ‹_›
  have hcard := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset W).card = 2 := by simp [hab]
  rw [h2, card_neighborFinset_eq_degree, hdeg] at hcard
  omega

private lemma exists_ham_path_of_connected_deg_one_two {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (x y : W) (_hxy : x ≠ y)
    (hx : H.degree x = 1) (hy : H.degree y = 1)
    (hother : ∀ u : W, u ≠ x → u ≠ y → H.degree u = 2) :
    ∃ p : H.Walk x y, p.IsPath ∧ ∀ w : W, w ∈ p.support := by
  classical
  let P : ℕ → Prop := fun k => ∃ (z : W) (p : H.Walk x z), p.IsPath ∧ p.length = k
  have hP0 : P 0 := ⟨x, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hP_bound : ∀ k, P k → k < Fintype.card W := by
    rintro k ⟨z, p, hp, rfl⟩
    have hle : p.support.length ≤ Fintype.card W := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup]
      exact Finset.card_le_univ _
    rw [Walk.length_support] at hle
    omega
  let L : ℕ := Nat.findGreatest P (Fintype.card W)
  have hPL : P L := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  have hL_lt : L < Fintype.card W := hP_bound L hPL
  have hmax : ∀ k, L < k → ¬ P k := by
    intro k hk hPk
    have hk_le : k ≤ Fintype.card W := le_of_lt (hP_bound k hPk)
    exact Nat.findGreatest_is_greatest hk hk_le hPk
  obtain ⟨z, p, hp, hlen⟩ := hPL
  have hno_ext : ∀ w : W, H.Adj z w → w ∈ p.support := by
    intro w hzw
    by_contra hnot
    have hp' : (p.concat hzw).IsPath := hp.concat hnot hzw
    have hlen' : (p.concat hzw).length = L + 1 := by rw [Walk.length_concat, hlen]
    exact hmax (L + 1) (by omega) ⟨w, p.concat hzw, hp', hlen'⟩
  have hz_ne_x : z ≠ x := by
    intro hzx
    subst z
    have hlen0 : p.length = 0 := by
      cases p with
      | nil => rfl
      | cons h q =>
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact absurd (Walk.end_mem_support q) hnd.1
    have hne : (H.neighborFinset x).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree, hx]; omega
    obtain ⟨w, hw⟩ := hne
    have hxw : H.Adj x w := (H.mem_neighborFinset ..).mp hw
    have hw_mem := hno_ext w hxw
    have hsup : p.support = [x] := by
      cases p with
      | nil => rfl
      | cons _ _ => simp at hlen0
    rw [hsup, List.mem_singleton] at hw_mem
    exact H.loopless.irrefl x (hw_mem ▸ hxw)
  have hpos : 0 < p.length := by
    by_contra h0
    have hl0 : p.length = 0 := by omega
    cases p with
    | nil => exact hz_ne_x rfl
    | cons _ _ => simp at hl0
  obtain ⟨zp, hzp_adj, hzp_mem, hzp_eq⟩ := path_end_neighbor p hpos
  have hz_eq_y : z = y := by
    by_contra hzy
    have hdegz : H.degree z = 2 := hother z hz_ne_x hzy
    have hcard_er : ((H.neighborFinset z).erase zp).card = 1 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset ..).mpr hzp_adj),
        card_neighborFinset_eq_degree, hdegz]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((H.neighborFinset z).erase zp).card)
    have hw_ne_zp : w ≠ zp := Finset.ne_of_mem_erase hw
    have hzw : H.Adj z w := (H.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase hw)
    have hw_mem : w ∈ p.support := hno_ext w hzw
    have hw_ne_z : w ≠ z := (H.ne_of_adj hzw).symm
    by_cases hwx : w = x
    · subst w
      obtain ⟨x1, hx1_adj, _, hx1_eq⟩ := path_start_neighbor p hpos
      have hz_ne_x1 : z ≠ x1 := by
        intro hzx1
        have hlen1 : p.length = 1 := by
          have hget : p.support[p.length]'(by rw [Walk.length_support]; omega) =
              p.support[1]'(by rw [Walk.length_support]; omega) := by
            rw [← Walk.getVert_eq_support_getElem p (by omega),
              ← Walk.getVert_eq_support_getElem p (by omega), Walk.getVert_length, ← hx1_eq, hzx1]
          exact hp.support_nodup.getElem_inj_iff.mp hget
        have hzp_x : zp = x := by
          rw [hzp_eq, hlen1]; simp
        exact hw_ne_zp hzp_x.symm
      exact not_two_neighbors_of_deg_one H hx hz_ne_x1 hzw.symm hx1_adj
    · have hdegw : H.degree w ≤ 2 := by
        by_cases hwy : w = y
        · rw [hwy, hy]; omega
        · rw [hother w hwx hwy]
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hw_mem
      have hlen_s : p.support.length = p.length + 1 := Walk.length_support p
      have hi0 : 0 < i := by
        by_contra h0
        have hi_eq : i = 0 := by omega
        subst hi_eq
        rw [← List.head_eq_getElem_zero (Walk.support_ne_nil p), Walk.head_support] at hget
        exact hwx hget.symm
      have hilast : i + 1 < p.support.length := by
        by_contra hl
        have hi_eq : i = p.length := by omega
        subst hi_eq
        have h1 : p.support[p.length]'(by omega) = p.getVert p.length :=
          (Walk.getVert_eq_support_getElem p (by omega)).symm
        rw [h1, Walk.getVert_length] at hget
        exact hw_ne_z hget.symm
      let v1 := p.getVert (i - 1)
      let v2 := p.getVert (i + 1)
      have hv12 : v1 ≠ v2 := by
        intro heq
        have hg : p.support[i - 1]'(by omega) = p.support[i + 1]'(by omega) := by
          rw [← Walk.getVert_eq_support_getElem p (by omega),
            ← Walk.getVert_eq_support_getElem p (by omega)]; exact heq
        have := hp.support_nodup.getElem_inj_iff.mp hg; omega
      have hv1z : v1 ≠ z := by
        intro heq
        have hg : p.support[i - 1]'(by omega) = p.support[p.length]'(by omega) := by
          rw [← Walk.getVert_eq_support_getElem p (by omega),
            ← Walk.getVert_eq_support_getElem p (by omega), Walk.getVert_length]; exact heq
        have := hp.support_nodup.getElem_inj_iff.mp hg; omega
      have hv2z : v2 ≠ z := by
        intro heq
        have hg : p.support[i + 1]'(by omega) = p.support[p.length]'(by omega) := by
          rw [← Walk.getVert_eq_support_getElem p (by omega),
            ← Walk.getVert_eq_support_getElem p (by omega), Walk.getVert_length]; exact heq
        have hi1 : i + 1 = p.length := hp.support_nodup.getElem_inj_iff.mp hg
        have hw_zp : w = zp := by
          rw [hzp_eq, show p.length - 1 = i by omega, Walk.getVert_eq_support_getElem p (by omega), hget]
        exact hw_ne_zp hw_zp
      have hgi : p.getVert i = w := by
        rw [Walk.getVert_eq_support_getElem p (by omega), hget]
      have hwv1 : H.Adj w v1 := by
        have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega, hgi] at h1
        exact h1.symm
      have hwv2 : H.Adj w v2 := by
        have h2 := p.adj_getVert_succ (i := i) (by omega)
        rw [hgi] at h2
        exact h2
      exact not_three_neighbors_of_deg_le_two H hdegw hv12 hv1z hv2z hwv1 hwv2 hzw.symm
  subst z
  refine ⟨p, hp, ?_⟩
  intro u
  by_contra hu
  obtain ⟨q⟩ := hconn x u
  have hcross : ∀ {s t : W} (r : H.Walk s t), s ∈ p.support → t ∉ p.support →
      ∃ a b : W, a ∈ p.support ∧ b ∉ p.support ∧ H.Adj a b := by
    intro s t r
    induction r with
    | nil => intro hs ht; exact absurd hs ht
    | @cons a b c hab r' ih =>
      intro ha hc
      by_cases hb : b ∈ p.support
      · exact ih hb hc
      · exact ⟨a, b, ha, hb, hab⟩
  obtain ⟨a, b, ha_mem, hb_not, hab⟩ := hcross q (Walk.start_mem_support p) hu
  by_cases hax : a = x
  · subst a
    obtain ⟨x1, hx1_adj, hx1_mem, _⟩ := path_start_neighbor p hpos
    have hne : x1 ≠ b := fun h => hb_not (h ▸ hx1_mem)
    exact not_two_neighbors_of_deg_one H hx hne hx1_adj hab
  · by_cases hay : a = y
    · subst a
      have hne : zp ≠ b := fun h => hb_not (h ▸ hzp_mem)
      exact not_two_neighbors_of_deg_one H hy hne hzp_adj hab
    · obtain ⟨u₁, u₂, hu12, hau1, hau2, hu1_mem, hu2_mem⟩ :=
        path_interior_two_neighbors p hp ha_mem hax hay
      have hne1 : u₁ ≠ b := fun h => hb_not (h ▸ hu1_mem)
      have hne2 : u₂ ≠ b := fun h => hb_not (h ▸ hu2_mem)
      exact not_three_neighbors_of_deg_le_two H (le_of_eq (hother a hax hay)) hu12 hne1 hne2 hau1 hau2 hab

private lemma exists_ham_path_of_connected_two_regular {W : Type} [Fintype W] [DecidableEq W]
    [Nonempty W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hconn : F.Connected) (htwo : ∀ u : W, F.degree u = 2) :
    ∃ (x y : W) (q : F.Walk x y), q.IsPath ∧ ∀ w : W, w ∈ q.support := by
  classical
  obtain ⟨x⟩ := ‹Nonempty W›
  have hne : (F.neighborFinset x).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree, htwo x]; omega
  obtain ⟨y, hy⟩ := hne
  have hxy_adj : F.Adj x y := (F.mem_neighborFinset ..).mp hy
  have hxy : x ≠ y := F.ne_of_adj hxy_adj
  let H : SimpleGraph W := F.deleteEdges {s(x, y)}
  have hH_le : H ≤ F := SimpleGraph.deleteEdges_le _
  have hH_deg_x : H.degree x = 1 := by
    have hnf : H.neighborFinset x = (F.neighborFinset x).erase y := by
      ext w
      simp only [H, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hw, hne'⟩
        refine ⟨fun h => hne' (Or.inl ⟨trivial, h⟩), hw⟩
      · rintro ⟨hwy, hw⟩
        refine ⟨hw, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
        · exact hwy rfl
        · exact hxy rfl
    rw [← card_neighborFinset_eq_degree, hnf,
      Finset.card_erase_of_mem ((F.mem_neighborFinset ..).mpr hxy_adj),
      card_neighborFinset_eq_degree, htwo x]
  have hH_deg_y : H.degree y = 1 := by
    have hnf : H.neighborFinset y = (F.neighborFinset y).erase x := by
      ext w
      simp only [H, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hw, hne'⟩
        refine ⟨fun h => hne' (Or.inr ⟨trivial, h⟩), hw⟩
      · rintro ⟨hwx, hw⟩
        refine ⟨hw, ?_⟩
        rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
        · exact hxy rfl
        · exact hwx rfl
    rw [← card_neighborFinset_eq_degree, hnf,
      Finset.card_erase_of_mem ((F.mem_neighborFinset ..).mpr hxy_adj.symm),
      card_neighborFinset_eq_degree, htwo y]
  have hH_deg_other : ∀ u : W, u ≠ x → u ≠ y → H.degree u = 2 := by
    intro u hux huy
    have hnf : H.neighborFinset u = F.neighborFinset u := by
      ext w
      simp only [H, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨And.left, fun hw => ⟨hw, ?_⟩⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hux rfl
      · exact huy rfl
    rw [← card_neighborFinset_eq_degree, hnf, card_neighborFinset_eq_degree, htwo u]
  have hH_reach_xy : H.Reachable x y := by
    by_contra hnot
    have hother_q : ∀ u ∈ (H.connectedComponentMk x).supp, u ≠ x → H.degree u = 2 := by
      intro u hu hux
      have huy : u ≠ y := by
        intro huy; subst huy
        exact hnot (ConnectedComponent.exact hu.symm)
      exact hH_deg_other u hux huy
    exact not_unique_odd_degree_in_component H (H.connectedComponentMk x) x
      rfl hH_deg_x hother_q
  have hH_conn : H.Connected := by
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hconn u v
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hab w' ih =>
      have hab_H : H.Reachable a b := by
        by_cases he : s(a, b) = s(x, y)
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hH_reach_xy
          · exact hH_reach_xy.symm
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨hab, fun h => he (Set.mem_singleton_iff.mp h)⟩)
      exact hab_H.trans ih
  obtain ⟨q, hq_path, hq_sup⟩ :=
    exists_ham_path_of_connected_deg_one_two H hH_conn x y hxy hH_deg_x hH_deg_y hH_deg_other
  let qF : F.Walk x y := q.map (Hom.ofLE hH_le)
  refine ⟨x, y, qF, ?_, ?_⟩
  · exact Walk.IsPath.mk' (by simpa [qF, Walk.support_map] using hq_path.support_nodup)
  · intro w; simpa [qF, Walk.support_map] using hq_sup w

private lemma walk_map_edges_toFinset_inj {V W : Type} [DecidableEq V] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ →g G₂) (hf : Function.Injective f)
    {a b : V} (p₁ p₂ : G₁.Walk a b)
    (hne : p₁.edges.toFinset ≠ p₂.edges.toFinset) :
    (p₁.map f).edges.toFinset ≠ (p₂.map f).edges.toFinset := by
  intro heq
  apply hne
  ext e
  have hmem : ∀ (p : G₁.Walk a b), e ∈ p.edges.toFinset ↔ Sym2.map f e ∈ (p.map f).edges.toFinset := by
    intro p
    rw [List.mem_toFinset, List.mem_toFinset, Walk.edges_map, List.mem_map]
    constructor
    · intro h; exact ⟨e, h, rfl⟩
    · rintro ⟨e', he', hm⟩
      have : e' = e := Sym2.map.injective hf hm
      rwa [← this]
  rw [hmem p₁, hmem p₂, heq]

private lemma cutCount_add {V : Type} [Fintype V] [DecidableEq V]
    (G R : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel R.Adj]
    [DecidableRel (G \ R).Adj] (hR : R ≤ G) (S : Finset V) :
    ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card =
      ((S ×ˢ Sᶜ).filter (fun p => R.Adj p.1 p.2)).card +
      ((S ×ˢ Sᶜ).filter (fun p => (G \ R).Adj p.1 p.2)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_union, sdiff_adj]
    constructor
    · rintro ⟨hmem, hadj⟩
      by_cases h : R.Adj u w
      · exact Or.inl ⟨hmem, h⟩
      · exact Or.inr ⟨hmem, hadj, h⟩
    · rintro (⟨hmem, h⟩ | ⟨hmem, h, _⟩)
      · exact ⟨hmem, hR h⟩
      · exact ⟨hmem, h⟩
  · rw [Finset.disjoint_left]
    intro ⟨u, w⟩ h1 h2
    exact ((Finset.mem_filter.mp h2).2.2) (Finset.mem_filter.mp h1).2

private lemma cutCount_symm {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ((Sᶜ ×ˢ Sᶜᶜ).filter (fun p => G.Adj p.1 p.2)).card =
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card := by
  rw [compl_compl]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · rintro ⟨u₁, w₁⟩ _ ⟨u₂, w₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(w, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩

private lemma cutCount_eq_sum_out {V : Type} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (S : Finset V) :
    ((S ×ˢ Sᶜ).filter (fun p => K.Adj p.1 p.2)).card =
      ∑ u ∈ S, (K.neighborFinset u \ S).card := by
  have h1 : ((S ×ˢ Sᶜ).filter (fun p => K.Adj p.1 p.2)) =
      S.biUnion (fun u => (K.neighborFinset u \ S).map ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_sdiff, mem_neighborFinset]
    constructor
    · rintro ⟨⟨hu, hw⟩, hadj⟩
      exact ⟨u, hu, w, ⟨hadj, hw⟩, rfl⟩
    · rintro ⟨u', hu', w', ⟨hadj, hw'⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨hu', hw'⟩, hadj⟩
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun u _ => Finset.card_map _)
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ ha hb
    simp only [Finset.mem_map] at ha hb
    rcases ha with ⟨_, _, ha_eq⟩
    rcases hb with ⟨_, _, hb_eq⟩
    have h1 : u₁ = a := (Prod.mk.inj ha_eq).1
    have h2 : u₂ = a := (Prod.mk.inj hb_eq).1
    exact hne (h1.trans h2.symm)

private lemma deg_induce_add_out {V : Type} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (S : Finset V)
    [DecidableRel (K.induce {x : V | x ∈ S}).Adj] (u : {x : V // x ∈ S}) :
    (K.induce {x : V | x ∈ S}).degree u + (K.neighborFinset u.1 \ S).card = K.degree u.1 := by
  have hin : (K.induce {x : V | x ∈ S}).degree u = (K.neighborFinset u.1 ∩ S).card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr ⟨(K.mem_neighborFinset ..).mpr hw, w.2⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwS⟩
      exact ⟨⟨w, hwS⟩, ((K.induce _).mem_neighborFinset ..).mpr ((K.mem_neighborFinset ..).mp hadj), rfl⟩
  rw [hin, ← card_neighborFinset_eq_degree]
  exact Finset.card_inter_add_card_sdiff (K.neighborFinset u.1) S

private lemma cutCount_even_of_two_regular {V : Type} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (htwo : ∀ u, K.degree u = 2) (S : Finset V) :
    Even ((S ×ˢ Sᶜ).filter (fun p => K.Adj p.1 p.2)).card := by
  classical
  let KS := K.induce {x : V | x ∈ S}
  have hsum : ∑ u : {x : V // x ∈ S}, KS.degree u +
      ((S ×ˢ Sᶜ).filter (fun p => K.Adj p.1 p.2)).card = 2 * S.card := by
    rw [cutCount_eq_sum_out]
    have hbij : ∑ u ∈ S, (K.neighborFinset u \ S).card =
        ∑ u : {x : V // x ∈ S}, (K.neighborFinset u.1 \ S).card := by
      exact (Finset.sum_coe_sort S (fun u => (K.neighborFinset u \ S).card)).symm
    rw [hbij, ← Finset.sum_add_distrib]
    have hpt : ∀ u : {x : V // x ∈ S}, KS.degree u + (K.neighborFinset u.1 \ S).card = 2 := by
      intro u
      exact (deg_induce_add_out K S u).trans (htwo u.1)
    simp [hpt, mul_comm]
  have hev : Even (∑ u : {x : V // x ∈ S}, KS.degree u) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  rcases hev with ⟨m, hm⟩
  refine ⟨S.card - m, ?_⟩
  omega

private lemma three_le_card_of_cutCount_le_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfour : ∀ u, G.degree u = 4)
    (S : Finset V) (h2 : 2 ≤ S.card)
    (hcut : ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4) : 3 ≤ S.card := by
  by_contra hlt
  have hS2 : S.card = 2 := by omega
  have hge : ∀ u ∈ S, 3 ≤ (G.neighborFinset u \ S).card := by
    intro u hu
    have hsub : G.neighborFinset u ∩ S ⊆ S.erase u := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwS⟩
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset ..).mp hadj)).symm, hwS⟩
    have hin : (G.neighborFinset u ∩ S).card ≤ 1 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu, hS2] at this
      exact this
    have htot := Finset.card_inter_add_card_sdiff (G.neighborFinset u) S
    rw [card_neighborFinset_eq_degree, hfour u] at htot
    omega
  rw [cutCount_eq_sum_out] at hcut
  have hsum : ∑ u ∈ S, 3 ≤ ∑ u ∈ S, (G.neighborFinset u \ S).card := Finset.sum_le_sum hge
  simp [hS2] at hsum
  omega

private lemma cutCount_rim_ge_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (c : G.Walk v v)
    (hc : IsHamiltonianCycle G c) [DecidableRel c.toSubgraph.spanningCoe.Adj]
    (S : Finset V) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    2 ≤ ((S ×ˢ Sᶜ).filter (fun p => c.toSubgraph.spanningCoe.Adj p.1 p.2)).card := by
  let R := c.toSubgraph.spanningCoe
  have hpos : 1 ≤ ((S ×ˢ Sᶜ).filter (fun p => R.Adj p.1 p.2)).card := by
    obtain ⟨a, ha⟩ := hS
    obtain ⟨b, hb⟩ := hSc
    have hlift : ∀ {s t : V} (w : G.Walk s t), (∀ e ∈ w.edges, e ∈ c.edges) → R.Reachable s t := by
      intro s t w
      induction w with
      | nil => intro _; exact Reachable.refl _
      | @cons x y z hxy w' ih =>
        intro hw
        have h1 : R.Adj x y := Walk.adj_toSubgraph_iff_mem_edges.mpr (hw _ (by simp))
        exact h1.reachable.trans (ih (fun e he => hw e (by simp [he])))
    have hreach : R.Reachable a b := by
      have ha_v : R.Reachable a v :=
        (hlift (c.takeUntil a (hc.2 a)) (fun e he => Walk.edges_takeUntil_subset_edges c (hc.2 a) he)).symm
      have hv_b : R.Reachable v b :=
        hlift (c.takeUntil b (hc.2 b)) (fun e he => Walk.edges_takeUntil_subset_edges c (hc.2 b) he)
      exact ha_v.trans hv_b
    obtain ⟨w⟩ := hreach
    have hcross : ∀ {s t : V} (r : R.Walk s t), s ∈ S → t ∈ Sᶜ →
        ∃ x y : V, x ∈ S ∧ y ∈ Sᶜ ∧ R.Adj x y := by
      intro s t r
      induction r with
      | nil => intro hs ht; exact absurd hs (Finset.mem_compl.mp ht)
      | @cons x y z hxy r' ih =>
        intro hx hz
        by_cases hy : y ∈ S
        · exact ih hy hz
        · exact ⟨x, y, hx, Finset.mem_compl.mpr hy, hxy⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hcross w ha hb
    exact Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩
  obtain ⟨k, hk⟩ := cutCount_even_of_two_regular R (rim_degree hc) S
  change 2 ≤ ((S ×ˢ Sᶜ).filter (fun p => R.Adj p.1 p.2)).card
  omega

private lemma arc_of_cutCount_rim_eq_two {V : Type} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (G : SimpleGraph V) {v : V} (c : G.Walk v v)
    [DecidableRel c.toSubgraph.spanningCoe.Adj]
    (e : Fin n ≃ V)
    (hrim : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1)))
    (S : Finset V) (hS3 : 3 ≤ S.card) (hSc3 : 3 ≤ Sᶜ.card)
    (hcut : ((S ×ˢ Sᶜ).filter (fun p => c.toSubgraph.spanningCoe.Adj p.1 p.2)).card = 2) :
    ∃ (e' : Fin n ≃ V),
      (∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e' i, e' (i + 1))) ∧
      (∀ i : Fin n, e' i ∈ S ↔ i.val < S.card) := by
  let R := c.toSubgraph.spanningCoe
  have hn : n = Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_congr e
  have hn6 : 6 ≤ n := by
    have := Finset.card_add_card_compl S
    omega
  let cutR := (S ×ˢ Sᶜ).filter (fun p => R.Adj p.1 p.2)
  let exits := Finset.univ.filter (fun i : Fin n => e i ∈ S ∧ e (i + 1) ∉ S)
  let entries := Finset.univ.filter (fun i : Fin n => e i ∉ S ∧ e (i + 1) ∈ S)
  have hImg_ex : exits.image (fun i => (e i, e (i + 1))) ⊆ cutR := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_compl.mpr h2⟩, ?_⟩
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr ((hrim _ _).mpr ⟨i, rfl⟩)
  have hImg_en : entries.image (fun i => (e (i + 1), e i)) ⊆ cutR := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, Finset.mem_compl.mpr h1⟩, ?_⟩
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr ((hrim _ _).mpr ⟨i, Sym2.eq_swap⟩)
  have hdisj : Disjoint (exits.image (fun i => (e i, e (i + 1))))
      (entries.image (fun i => (e (i + 1), e i))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    have h1 : j + 1 = i := e.injective heq.1
    have h2 : j = i + 1 := e.injective heq.2
    have h3 : (j + 1) + 1 = j := by rw [h1, ← h2]
    have h4 := congrArg Fin.val h3
    have h5 : (j.val + 2) % n = j.val := by
      simpa [Fin.val_add, fin_one_val (by omega : 2 ≤ n), Nat.add_assoc, Nat.mod_add_mod] using h4
    have h6 : (j.val + 2) % n = if j.val + 2 < n then j.val + 2 else j.val + 2 - n := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have he : j.val + 2 = (j.val + 2 - n) + n := by omega
        conv_lhs => rw [he]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h6] at h5
    split_ifs at h5 <;> omega
  have hinj1 : Function.Injective (fun i : Fin n => (e i, e (i + 1))) :=
    fun i j h => e.injective (Prod.mk.inj h).1
  have hinj2 : Function.Injective (fun i : Fin n => (e (i + 1), e i)) :=
    fun i j h => e.injective (Prod.mk.inj h).2
  have hsum_le : exits.card + entries.card ≤ 2 := by
    have h1 := Finset.card_le_card (Finset.union_subset hImg_ex hImg_en)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2] at h1
    exact h1.trans (le_of_eq hcut)
  have hofNat_succ : ∀ k : ℕ, Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
    intro k
    ext
    simp [Fin.val_add]
  have hofNat_val : ∀ x : Fin n, Fin.ofNat n x.val = x := by
    intro x
    ext
    simp
  have hex_pos : 1 ≤ exits.card := by
    by_contra h0
    have hnone : ∀ i : Fin n, e i ∈ S → e (i + 1) ∈ S := by
      intro i hi
      by_contra hni
      have : i ∈ exits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hni⟩
      have := Finset.card_pos.mpr ⟨i, this⟩
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
    have hall : ∀ k : ℕ, e (e.symm u + Fin.ofNat n k) ∈ S := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ih =>
        have hstep := hnone (e.symm u + Fin.ofNat n k) ih
        rwa [hofNat_succ, ← add_assoc]
    have hreach : e (e.symm u + Fin.ofNat n (e.symm w - e.symm u).val) ∈ S := hall _
    rw [hofNat_val, add_sub_cancel, e.apply_symm_apply] at hreach
    exact Finset.mem_compl.mp hw hreach
  have hen_pos : 1 ≤ entries.card := by
    by_contra h0
    have hnone : ∀ i : Fin n, e i ∉ S → e (i + 1) ∉ S := by
      intro i hi hni
      have : i ∈ entries := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hni⟩
      have := Finset.card_pos.mpr ⟨i, this⟩
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
    have hall : ∀ k : ℕ, e (e.symm w + Fin.ofNat n k) ∉ S := by
      intro k
      induction k with
      | zero => simpa using Finset.mem_compl.mp hw
      | succ k ih =>
        have hstep := hnone (e.symm w + Fin.ofNat n k) ih
        rwa [hofNat_succ, ← add_assoc]
    have hreach : e (e.symm w + Fin.ofNat n (e.symm u - e.symm w).val) ∉ S := hall _
    rw [hofNat_val, add_sub_cancel, e.apply_symm_apply] at hreach
    exact hreach hu
  have hex_one : exits.card = 1 := by omega
  have hen_one : entries.card = 1 := by omega
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hen_one
  obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp hex_one
  have hj0_mem : j0 ∈ entries := by rw [hj0]; simp
  have hk0_mem : k0 ∈ exits := by rw [hk0]; simp
  let e' : Fin n ≃ V := (Equiv.addRight (j0 + 1)).trans e
  have he'_def : ∀ i : Fin n, e' i = e (i + (j0 + 1)) := fun _ => rfl
  have he'_rim : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e' i, e' (i + 1)) := by
    intro x y
    rw [hrim]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i - (j0 + 1), ?_⟩
      have h1 : i - (j0 + 1) + (j0 + 1) = i := sub_add_cancel _ _
      have h2 : i - (j0 + 1) + 1 + (j0 + 1) = i + 1 := by abel
      rw [he'_def, he'_def, h1, h2]
      exact hi
    · rintro ⟨i, hi⟩
      refine ⟨i + (j0 + 1), ?_⟩
      have h2 : i + 1 + (j0 + 1) = i + (j0 + 1) + 1 := by abel
      rw [he'_def, he'_def, h2] at hi
      exact hi
  let m0 : Fin n := k0 - (j0 + 1)
  have huniq_en : ∀ i : Fin n, e' i ∉ S → e' (i + 1) ∈ S → i + (j0 + 1) = j0 := by
    intro i h1 h2
    have hmem : i + (j0 + 1) ∈ entries := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
      have h2' : i + 1 + (j0 + 1) = i + (j0 + 1) + 1 := by abel
      rw [he'_def, h2'] at h2
      exact h2
    rw [hj0, Finset.mem_singleton] at hmem
    exact hmem
  have huniq_ex : ∀ i : Fin n, e' i ∈ S → e' (i + 1) ∉ S → i = m0 := by
    intro i h1 h2
    have hmem : i + (j0 + 1) ∈ exits := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
      have h2' : i + 1 + (j0 + 1) = i + (j0 + 1) + 1 := by abel
      rw [he'_def, h2'] at h2
      exact h2
    rw [hk0, Finset.mem_singleton] at hmem
    exact eq_sub_of_add_eq hmem
  have h0_in : e' 0 ∈ S := by
    simpa only [he'_def, zero_add] using (Finset.mem_filter.mp hj0_mem).2.2
  have hm0_out : e' (m0 + 1) ∉ S := by
    have : m0 + 1 + (j0 + 1) = k0 + 1 := by dsimp [m0]; abel
    rw [he'_def, this]
    exact (Finset.mem_filter.mp hk0_mem).2.2
  have hle_in : ∀ t : ℕ, (ht : t < n) → t ≤ m0.val → e' ⟨t, ht⟩ ∈ S := by
    intro t
    induction t with
    | zero => intro _ _; exact h0_in
    | succ t ih =>
      intro ht htm
      have hprev := ih (by omega) (by omega)
      by_contra hnot
      have hsucc : (⟨t, by omega⟩ : Fin n) + 1 = ⟨t + 1, ht⟩ := by
        ext; rw [fin_add_one_val (by omega)]; simp [show t + 1 ≠ n by omega]
      have heq := huniq_ex ⟨t, by omega⟩ hprev (hsucc.symm ▸ hnot)
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
  have hgt_out : ∀ t : ℕ, (ht : t < n) → m0.val < t → e' ⟨t, ht⟩ ∉ S := by
    intro t
    induction t with
    | zero => intro _ h; omega
    | succ t ih =>
      intro ht htm
      by_cases hbase : t = m0.val
      · have hsucc : m0 + 1 = ⟨t + 1, ht⟩ := by
          ext; rw [fin_add_one_val (by omega)]; simp [← hbase, show t + 1 ≠ n by omega]
        rwa [← hsucc]
      · have hprev := ih (by omega) (by omega)
        intro hin
        have hsucc : (⟨t, by omega⟩ : Fin n) + 1 = ⟨t + 1, ht⟩ := by
          ext; rw [fin_add_one_val (by omega)]; simp [show t + 1 ≠ n by omega]
        have heq := huniq_en ⟨t, by omega⟩ hprev (hsucc.symm ▸ hin)
        have h1 : (⟨t, by omega⟩ : Fin n) + 1 = 0 := by
          have : (⟨t, by omega⟩ : Fin n) + 1 + j0 = 0 + j0 := by
            calc (⟨t, by omega⟩ : Fin n) + 1 + j0 = (⟨t, by omega⟩ : Fin n) + (j0 + 1) := by abel
              _ = j0 := heq
              _ = 0 + j0 := (zero_add j0).symm
          exact add_right_cancel this
        rw [hsucc] at h1
        have := congrArg Fin.val h1
        simp at this
  have hiff_m0 : ∀ i : Fin n, e' i ∈ S ↔ i.val ≤ m0.val := by
    intro i
    constructor
    · intro hi
      by_contra hgt
      exact hgt_out i.val i.isLt (by omega) hi
    · intro hle
      exact hle_in i.val i.isLt hle
  have hcard_S : S.card = m0.val + 1 := by
    have h1 : S = (Finset.univ.filter (fun i : Fin n => i.val ≤ m0.val)).image e' := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hu
        exact ⟨e'.symm u, (hiff_m0 (e'.symm u)).mp (by simpa using hu), e'.apply_symm_apply u⟩
      · rintro ⟨i, hi, rfl⟩
        exact (hiff_m0 i).mpr hi
    rw [h1, Finset.card_image_of_injective _ e'.injective]
    have h2 : (Finset.univ.filter (fun i : Fin n => i.val ≤ m0.val)).card =
        (Finset.range (m0.val + 1)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range]
        have := (Finset.mem_filter.mp hi).2
        omega
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        have hm0_lt : m0.val < n := m0.isLt
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [h2, Finset.card_range]
  refine ⟨e', he'_rim, fun i => ?_⟩
  rw [hiff_m0 i, hcard_S]
  omega

/-- Thomason's Hamiltonian-pair rerouting (1978, Theorem 2.1) for edge-disjoint Hamiltonian paths:
if a finite simple graph on at least three vertices contains two edge-disjoint Hamiltonian paths
`p` (from `a` to `b`) and `q` (from `x` to `y`), then it contains a second Hamiltonian path from
`a` to `b` with a different edge set. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b x y : V) (p : G.Walk a b) (q : G.Walk x y),
    3 ≤ Fintype.card V →
    p.IsPath → (∀ w, w ∈ p.support) →
    q.IsPath → (∀ w, w ∈ q.support) →
    Disjoint p.edges.toFinset q.edges.toFinset →
    ∃ (p' : G.Walk a b), p'.IsPath ∧ (∀ w, w ∈ p'.support) ∧
      p'.edges.toFinset ≠ p.edges.toFinset

open scoped Classical in
/-- Sheehan's conjecture restricted to 4-regular Hamiltonian graphs whose chord complement
`F = G \ c.toSubgraph.spanningCoe` is disconnected, has no parallel 2-chord switch along `c`,
and places a whole connected component of `F` on both shores of every nontrivial cut of size at
most 4. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    ¬ (G \ c.toSubgraph.spanningCoe).Connected →
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, G.Adj (e i) (e j) → G.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ c.edges ∨ s(e (i + 1), e (j + 1)) ∈ c.edges) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) →
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

lemma second_cycle_of_connected_complement (h1 : H1)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfour : ∀ u, G.degree u = 4) {v : V} (c : G.Walk v v) (hc : IsHamiltonianCycle G c)
    (hconn : (G \ c.toSubgraph.spanningCoe).Connected) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset := by
  classical
  let : Nonempty V := ⟨v⟩
  let : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  have hn5 : 5 ≤ Fintype.card V := five_le_card G hfour v
  obtain ⟨_, e, he_adj, he_rim⟩ := cycle_indexing G v c hc
  let n := Fintype.card V
  let a : V := e ⟨0, by omega⟩
  let b : V := e ⟨n - 1, by omega⟩
  have hba_adj : G.Adj b a := by
    have hsucc : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := by
      ext; rw [fin_add_one_val (by omega)]; simp [show n - 1 + 1 = n by omega]
    simpa [a, b, hsucc] using he_adj ⟨n - 1, by omega⟩
  have hba_rim : s(b, a) ∈ c.edges := by
    have hsucc : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := by
      ext; rw [fin_add_one_val (by omega)]; simp [show n - 1 + 1 = n by omega]
    exact (he_rim b a).mpr ⟨⟨n - 1, by omega⟩, by simp [a, b, hsucc]⟩
  let G' : SimpleGraph V := G.deleteEdges {s(b, a)}
  let l : List V := (List.finRange n).map e
  have hl_len : l.length = n := by simp [l]
  have hl_ne : l ≠ [] := by intro h; rw [h] at hl_len; simp at hl_len; omega
  have hl_head : l.head hl_ne = a := by
    rw [List.head_eq_getElem_zero]; simp [l, a]
  have hl_last : l.getLast hl_ne = b := by
    rw [List.getLast_eq_getElem]; simp [l, b]
  have hl_adj : ∀ i : ℕ, (hi : i + 1 < l.length) → G'.Adj l[i] l[i + 1] := by
    intro i hi
    have hi_lt : i + 1 < n := by omega
    simp only [l, List.getElem_map, List.getElem_finRange]
    have hsucc : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi_lt⟩ := by
      ext; rw [fin_add_one_val (by omega)]; simp [show i + 1 ≠ n by omega]
    refine deleteEdges_adj.mpr ⟨by simpa [hsucc] using he_adj ⟨i, by omega⟩, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    have : (⟨i, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      have hsucc2 : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := by
        ext; rw [fin_add_one_val (by omega)]; simp [show n - 1 + 1 = n by omega]
      apply sym2_cycle_edge_inj (by omega : 3 ≤ n) e
      simpa [a, b, hsucc, hsucc2] using heq
    have hval := congrArg Fin.val this
    dsimp at hval; omega
  obtain ⟨p0, hp0_sup, hp0_len, hp0_edges⟩ := walkOfChain_exists G' l hl_ne hl_adj
  let p : G'.Walk a b := p0.copy hl_head hl_last
  have hp_sup : p.support = l := by simp [p, hp0_sup]
  have hp_edges_eq : p.edges = p0.edges := Walk.edges_copy p0 hl_head hl_last
  have hp_path : p.IsPath :=
    Walk.IsPath.mk' (by rw [hp_sup]; exact (List.nodup_finRange n).map e.injective)
  have hp_ham : ∀ w : V, w ∈ p.support := by
    intro w; rw [hp_sup, List.mem_map]
    exact ⟨e.symm w, List.mem_finRange _, e.apply_symm_apply w⟩
  have hp_in_c : ∀ f ∈ p.edges, f ∈ c.edges := by
    intro f hf
    rw [hp_edges_eq] at hf
    rcases (hp0_edges f).mp hf with ⟨i, hi, rfl⟩
    have hi_lt : i + 1 < n := by omega
    simp only [l, List.getElem_map, List.getElem_finRange]
    have hsucc : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi_lt⟩ := by
      ext; rw [fin_add_one_val (by omega)]; simp [show i + 1 ≠ n by omega]
    exact (he_rim _ _).mpr ⟨⟨i, by omega⟩, by simp [hsucc]⟩
  let F := G \ c.toSubgraph.spanningCoe
  obtain ⟨x, y, qF, hqF_path, hqF_ham⟩ :=
    exists_ham_path_of_connected_two_regular F hconn (comp_degree G hfour c hc)
  have hF_le_G' : F ≤ G' := by
    intro u w huw
    refine deleteEdges_adj.mpr ⟨huw.1, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    exact huw.2 (Walk.adj_toSubgraph_iff_mem_edges.mpr (heq ▸ hba_rim))
  let q : G'.Walk x y := qF.map (Hom.ofLE hF_le_G')
  have hq_path : q.IsPath :=
    Walk.IsPath.mk' (by simpa [q, Walk.support_map] using hqF_path.support_nodup)
  have hq_ham : ∀ w : V, w ∈ q.support := by
    intro w; simpa [q, Walk.support_map] using hqF_ham w
  have hdisj : Disjoint p.edges.toFinset q.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [List.mem_toFinset] at hf1 hf2
    have hfc : f ∈ c.edges := hp_in_c f hf1
    have hfF : f ∈ qF.edges := by
      simpa [q, Walk.edges_map] using hf2
    induction f using Sym2.ind with
    | _ u w =>
      have hadjF : F.Adj u w := qF.adj_of_mem_edges hfF
      exact hadjF.2 (Walk.adj_toSubgraph_iff_mem_edges.mpr hfc)
  obtain ⟨p', hp'_path, hp'_ham, hp'_ne⟩ := h1 G' a b x y p q (by omega) hp_path hp_ham hq_path hq_ham hdisj
  have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
  let p'_G : G.Walk a b := p'.map (Hom.ofLE hG'_le)
  let d : G.Walk a a := p'_G.concat hba_adj
  have hp'_no_ba : s(b, a) ∉ p'_G.edges := by
    intro hmem
    have hmem' : s(b, a) ∈ p'.edges := by
      simpa [p'_G, Walk.edges_map] using hmem
    have hadj' : G'.Adj b a := p'.adj_of_mem_edges hmem'
    exact (deleteEdges_adj.mp hadj').2 (Set.mem_singleton _)
  have hp'_G_path : p'_G.IsPath :=
    Walk.IsPath.mk' (by simpa [p'_G, Walk.support_map] using hp'_path.support_nodup)
  have hp'_G_ham : ∀ w : V, w ∈ p'_G.support := by
    intro w; simpa [p'_G, Walk.support_map] using hp'_ham w
  have hd_cyc : d.IsCycle := by
    have hd_edges : d.edges = p'_G.edges ++ [s(b, a)] := by
      rw [Walk.edges_concat, List.concat_eq_append]
    have hd_trail : d.IsTrail := by
      refine ⟨?_⟩
      rw [hd_edges, List.nodup_append]
      refine ⟨hp'_G_path.edges_nodup, List.nodup_singleton _, ?_⟩
      intro f hf g hg
      rw [List.mem_singleton] at hg; subst hg
      intro h; subst h; exact hp'_no_ba hf
    have hd_ne : d ≠ Walk.nil := by
      intro h
      have := congrArg Walk.length h
      simp [d, Walk.length_concat] at this
    have hd_tail : d.support.tail.Nodup := by
      rw [show d.support = p'_G.support ++ [a] from Walk.support_concat p'_G hba_adj]
      have hne : p'_G.support ≠ [] := Walk.support_ne_nil p'_G
      rw [List.tail_append_of_ne_nil hne, List.nodup_append]
      refine ⟨hp'_G_path.support_nodup.tail, List.nodup_singleton _, ?_⟩
      intro u hu w hw
      rw [List.mem_singleton] at hw; subst hw
      intro h; subst h
      have hnd' : (a :: p'_G.support.tail).Nodup := by
        have hcons : a :: p'_G.support.tail = p'_G.support :=
          (congrArg (· :: p'_G.support.tail) (Walk.head_support p'_G).symm).trans (List.cons_head_tail hne)
        rw [hcons]; exact hp'_G_path.support_nodup
      exact (List.nodup_cons.mp hnd').1 hu
    exact ⟨⟨hd_trail, hd_ne⟩, hd_tail⟩
  have hd_ham : ∀ w : V, w ∈ d.support := by
    intro w
    rw [show d.support = p'_G.support ++ [a] from Walk.support_concat p'_G hba_adj]
    exact List.mem_append_left _ (hp'_G_ham w)
  refine ⟨a, d, ⟨hd_cyc, hd_ham⟩, ?_⟩
  intro heq
  apply hp'_ne
  ext f
  have hc_split : c.edges.toFinset = insert s(b, a) p.edges.toFinset := by
    ext g
    simp only [List.mem_toFinset, Finset.mem_insert]
    induction g using Sym2.ind with
    | _ u w =>
      rw [he_rim]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hlast : i.val = n - 1
        · left
          have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hlast
          have hsucc : i + 1 = ⟨0, by omega⟩ := by
            ext; rw [fin_add_one_val (by omega)]
            have : i.val + 1 = Fintype.card V := by dsimp [n] at hlast; omega
            simp [this]
          have he1 : e i = b := by rw [hi_eq]
          have he2 : e (i + 1) = a := by rw [hsucc]
          rw [hi, he1, he2]
        · right
          rw [hp_edges_eq, hp0_edges]
          refine ⟨i.val, by omega, ?_⟩
          simp only [l, List.getElem_map, List.getElem_finRange]
          have hsucc : i + 1 = ⟨i.val + 1, by omega⟩ := by
            ext; rw [fin_add_one_val (by omega)]
            have : i.val + 1 ≠ Fintype.card V := by dsimp [n] at hlast; omega
            simp [this]
          rw [hi, hsucc]; rfl
      · rintro (hba_eq | hp_mem)
        · rw [hba_eq]; exact (he_rim b a).mp hba_rim
        · exact (he_rim u w).mp (hp_in_c _ hp_mem)
  have hd_split : d.edges.toFinset = insert s(b, a) p'.edges.toFinset := by
    ext g
    have hd_edges : d.edges = p'_G.edges ++ [s(b, a)] := by
      rw [Walk.edges_concat, List.concat_eq_append]
    rw [hd_edges, List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert,
      List.mem_toFinset, or_comm]
    have hmap : g ∈ p'_G.edges ↔ g ∈ p'.edges := by
      simp [p'_G, Walk.edges_map]
    rw [hmap]
  have hp_noba : s(b, a) ∉ p.edges.toFinset := by
    intro hmem
    rw [List.mem_toFinset] at hmem
    exact (deleteEdges_adj.mp (p.adj_of_mem_edges hmem)).2 (Set.mem_singleton _)
  have hp'_noba : s(b, a) ∉ p'.edges.toFinset := by
    intro hmem
    rw [List.mem_toFinset] at hmem
    exact (deleteEdges_adj.mp (p'.adj_of_mem_edges hmem)).2 (Set.mem_singleton _)
  rw [hd_split, hc_split] at heq
  have heq' := congrArg (fun T : Finset (Sym2 V) => T.erase s(b, a)) heq
  rw [Finset.erase_insert hp'_noba, Finset.erase_insert hp_noba] at heq'
  rw [heq']

lemma second_cycle_of_cut_no_component (h1 : H1)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfour : ∀ u, G.degree u = 4) {v : V} (c : G.Walk v v) (hc : IsHamiltonianCycle G c)
    (S : Finset V) (hS2 : 2 ≤ S.card) (hSc2 : 2 ≤ Sᶜ.card)
    (hcut : ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4)
    (hno : ¬ ∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset := by
  classical
  let : Nonempty V := ⟨v⟩
  let : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  let R := c.toSubgraph.spanningCoe
  let F := G \ R
  have hS3 : 3 ≤ S.card := three_le_card_of_cutCount_le_four G hfour S hS2 hcut
  have hSc3 : 3 ≤ Sᶜ.card := by
    have hcut' : ((Sᶜ ×ˢ Sᶜᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 := by
      rw [cutCount_symm]; exact hcut
    exact three_le_card_of_cutCount_le_four G hfour Sᶜ hSc2 hcut'
  have hcut_add := cutCount_add G R c.toSubgraph.spanningCoe_le S
  have hcutR_ge : 2 ≤ ((S ×ˢ Sᶜ).filter (fun p => R.Adj p.1 p.2)).card :=
    cutCount_rim_ge_two G c hc S (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  have hcutF_pos : 1 ≤ ((S ×ˢ Sᶜ).filter (fun p => F.Adj p.1 p.2)).card := by
    by_contra h0
    have hzero : ((S ×ˢ Sᶜ).filter (fun p => F.Adj p.1 p.2)).card = 0 := by omega
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    apply hno
    refine ⟨F.connectedComponentMk u0, fun u hu => ?_⟩
    obtain ⟨w⟩ := ConnectedComponent.exact hu.symm
    have hstay : ∀ {s t : V} (r : F.Walk s t), s ∈ S → t ∈ S := by
      intro s t r
      induction r with
      | nil => exact id
      | @cons a b d hab r' ih =>
        intro ha
        have hb : b ∈ S := by
          by_contra hnb
          have hmem : (a, b) ∈ (S ×ˢ Sᶜ).filter (fun p => F.Adj p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_compl.mpr hnb⟩, hab⟩
          have := Finset.card_pos.mpr ⟨(a, b), hmem⟩
          omega
        exact ih hb
    exact hstay w hu0
  have hcutF_even : Even ((S ×ˢ Sᶜ).filter (fun p => F.Adj p.1 p.2)).card :=
    cutCount_even_of_two_regular F (comp_degree G hfour c hc) S
  have hcutF_ge : 2 ≤ ((S ×ˢ Sᶜ).filter (fun p => F.Adj p.1 p.2)).card := by
    rcases hcutF_even with ⟨k, hk⟩; omega
  have hcut_add' : ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card =
      ((S ×ˢ Sᶜ).filter (fun p => R.Adj p.1 p.2)).card +
      ((S ×ˢ Sᶜ).filter (fun p => F.Adj p.1 p.2)).card := hcut_add
  have hcutR_eq : ((S ×ˢ Sᶜ).filter (fun p => R.Adj p.1 p.2)).card = 2 := by omega
  have hcutF_eq : ((S ×ˢ Sᶜ).filter (fun p => F.Adj p.1 p.2)).card = 2 := by omega
  obtain ⟨_, e0, _, he0_rim⟩ := cycle_indexing G v c hc
  obtain ⟨e, he_rim, he_S⟩ := arc_of_cutCount_rim_eq_two G c e0 he0_rim S hS3 hSc3 hcutR_eq
  let n := Fintype.card V
  let m := S.card
  have hn_ge : m + 3 ≤ n := by
    have := Finset.card_add_card_compl S
    omega
  have he_adj : ∀ i : Fin n, G.Adj (e i) (e (i + 1)) := fun i =>
    c.adj_of_mem_edges ((he_rim _ _).mpr ⟨i, rfl⟩)
  let VS := {u : V // u ∈ S}
  let GS : SimpleGraph VS := G.induce {u : V | u ∈ S}
  let FS : SimpleGraph VS := F.induce {u : V | u ∈ S}
  have hcard_VS : Fintype.card VS = m := Fintype.card_coe S
  have hFS_le_GS : FS ≤ GS := fun _ _ h => h.1
  have hF_deg : ∀ u : V, F.degree u = 2 := comp_degree G hfour c hc
  have hFS_deg_le : ∀ u : VS, FS.degree u ≤ 2 := by
    intro u
    have hsum : FS.degree u + (F.neighborFinset u.1 \ S).card = F.degree u.1 :=
      deg_induce_add_out F S u
    rw [hF_deg u.1] at hsum
    omega
  have hFS_def_sum : ∑ u : VS, (2 - FS.degree u) = 2 := by
    have hpt : ∀ u : VS, 2 - FS.degree u = (F.neighborFinset u.1 \ S).card := by
      intro u
      have hsum : FS.degree u + (F.neighborFinset u.1 \ S).card = F.degree u.1 :=
        deg_induce_add_out F S u
      rw [hF_deg u.1] at hsum
      omega
    simp_rw [hpt]
    rw [Finset.sum_coe_sort S (fun u => (F.neighborFinset u \ S).card), ← cutCount_eq_sum_out]
    exact hcutF_eq
  have hFS_deg_pos : ∀ u : VS, 1 ≤ FS.degree u := by
    intro z
    by_contra h0
    have hz0 : FS.degree z = 0 := by omega
    have hother2 : ∀ u : VS, u ≠ z → FS.degree u = 2 := by
      intro u huz
      have hsplit := Finset.add_sum_erase Finset.univ (fun w : VS => 2 - FS.degree w) (Finset.mem_univ z)
      rw [hFS_def_sum, hz0] at hsplit
      have hzero : ∑ w ∈ Finset.univ.erase z, (2 - FS.degree w) = 0 := by omega
      have hmem : u ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨huz, Finset.mem_univ _⟩
      have hu0 := (Finset.sum_eq_zero_iff.mp hzero) u hmem
      have hle := hFS_deg_le u
      omega
    have hex_u : ∃ u : VS, u ≠ z := by
      have hpos_er : 0 < (Finset.univ.erase z).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard_VS]
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos_er
      exact ⟨u, Finset.ne_of_mem_erase hu⟩
    obtain ⟨u0, hu0_ne⟩ := hex_u
    apply hno
    refine ⟨F.connectedComponentMk u0.1, fun w hw => ?_⟩
    obtain ⟨walk⟩ := ConnectedComponent.exact hw.symm
    have hstay : ∀ {s t : V} (r : F.Walk s t), (hs : s ∈ S) → s ≠ z.1 → t ∈ S ∧ t ≠ z.1 := by
      intro s t r
      induction r with
      | nil => intro hs hne; exact ⟨hs, hne⟩
      | @cons a b d hab r' ih =>
        intro ha hane
        have ha_deg : FS.degree ⟨a, ha⟩ = 2 := hother2 ⟨a, ha⟩ (fun h => hane (congrArg Subtype.val h))
        have hout : (F.neighborFinset a \ S).card = 0 := by
          have hsum : FS.degree ⟨a, ha⟩ + (F.neighborFinset a \ S).card = F.degree a :=
            deg_induce_add_out F S ⟨a, ha⟩
          rw [ha_deg, hF_deg a] at hsum
          omega
        have hb : b ∈ S := by
          by_contra hnb
          have hmem : b ∈ F.neighborFinset a \ S :=
            Finset.mem_sdiff.mpr ⟨(F.mem_neighborFinset ..).mpr hab, hnb⟩
          have := Finset.card_pos.mpr ⟨b, hmem⟩
          omega
        have hbne : b ≠ z.1 := by
          intro hbz
          have hadj_z : FS.Adj z ⟨a, ha⟩ := by
            change F.Adj z.1 a
            rw [← hbz]
            exact hab.symm
          have hpos : 0 < FS.degree z := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨⟨a, ha⟩, (FS.mem_neighborFinset ..).mpr hadj_z⟩
          omega
        exact ih hb hbne
    exact (hstay walk u0.2 (fun h => hu0_ne (Subtype.ext h))).1
  let D1 : Finset VS := Finset.univ.filter (fun u : VS => FS.degree u = 1)
  have hD1_card : D1.card = 2 := by
    have hsum_eq : ∑ u : VS, (2 - FS.degree u) = D1.card := by
      have h1 : ∀ u : VS, 2 - FS.degree u = if u ∈ D1 then 1 else 0 := by
        intro u
        have hlo := hFS_deg_pos u
        have hhi := hFS_deg_le u
        simp only [D1, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega
      simp_rw [h1]
      simp
    omega
  obtain ⟨x, y, hxy, hD1_eq⟩ := Finset.card_eq_two.mp hD1_card
  have hxD1 : x ∈ D1 := by rw [hD1_eq]; simp
  have hyD1 : y ∈ D1 := by rw [hD1_eq]; simp
  have hx1 : FS.degree x = 1 := (Finset.mem_filter.mp hxD1).2
  have hy1 : FS.degree y = 1 := (Finset.mem_filter.mp hyD1).2
  have hFS_other : ∀ u : VS, u ≠ x → u ≠ y → FS.degree u = 2 := by
    intro u hux huy
    have hnot : u ∉ D1 := by rw [hD1_eq]; simp [hux, huy]
    have hne1 : FS.degree u ≠ 1 := by simpa [D1] using hnot
    have hlo := hFS_deg_pos u
    have hhi := hFS_deg_le u
    omega
  have hFS_xy_reach : FS.Reachable x y := by
    by_contra hnot
    have hother_q : ∀ u ∈ (FS.connectedComponentMk x).supp, u ≠ x → FS.degree u = 2 := by
      intro u hu hux
      have huy : u ≠ y := fun h => hnot (ConnectedComponent.exact (h ▸ hu).symm)
      exact hFS_other u hux huy
    exact not_unique_odd_degree_in_component FS (FS.connectedComponentMk x) x
      rfl hx1 hother_q
  have hFS_conn : FS.Connected := by
    let : Nonempty VS := ⟨x⟩
    refine ⟨fun u w => ?_⟩
    have hall_x : ∀ z : VS, FS.Reachable z x := by
      intro z
      by_contra hnot
      have hnot_y : ¬ FS.Reachable z y := fun hzy => hnot (hzy.trans hFS_xy_reach.symm)
      apply hno
      refine ⟨F.connectedComponentMk z.1, fun t ht => ?_⟩
      obtain ⟨walk⟩ := ConnectedComponent.exact ht.symm
      have hstay : ∀ {s t : V} (r : F.Walk s t), (hs : s ∈ S) → FS.Reachable z ⟨s, hs⟩ →
          ∃ ht : t ∈ S, FS.Reachable z ⟨t, ht⟩ := by
        intro s t r
        induction r with
        | nil => intro hs hr; exact ⟨hs, hr⟩
        | @cons a b d hab r' ih =>
          intro ha hza
          have ha_nex : (⟨a, ha⟩ : VS) ≠ x := fun h => hnot (h ▸ hza)
          have ha_ney : (⟨a, ha⟩ : VS) ≠ y := fun h => hnot_y (h ▸ hza)
          have ha2 : FS.degree ⟨a, ha⟩ = 2 := hFS_other ⟨a, ha⟩ ha_nex ha_ney
          have hout : (F.neighborFinset a \ S).card = 0 := by
            have hsum : FS.degree ⟨a, ha⟩ + (F.neighborFinset a \ S).card = F.degree a :=
              deg_induce_add_out F S ⟨a, ha⟩
            rw [ha2, hF_deg a] at hsum
            omega
          have hb : b ∈ S := by
            by_contra hnb
            have hmem : b ∈ F.neighborFinset a \ S :=
              Finset.mem_sdiff.mpr ⟨(F.mem_neighborFinset ..).mpr hab, hnb⟩
            have := Finset.card_pos.mpr ⟨b, hmem⟩
            omega
          have hab_FS : FS.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
          exact ih hb (hza.trans hab_FS.reachable)
      exact (hstay walk z.2 (Reachable.refl z)).1
    exact (hall_x u).trans (hall_x w).symm
  obtain ⟨qFS, hqFS_path, hqFS_ham⟩ :=
    exists_ham_path_of_connected_deg_one_two FS hFS_conn x y hxy hx1 hy1 hFS_other
  let qGS : GS.Walk x y := qFS.map (Hom.ofLE hFS_le_GS)
  have hqGS_path : qGS.IsPath :=
    Walk.IsPath.mk' (by simpa [qGS, Walk.support_map] using hqFS_path.support_nodup)
  have hqGS_ham : ∀ w : VS, w ∈ qGS.support := by
    intro w; simpa [qGS, Walk.support_map] using hqFS_ham w
  let embS : Fin m → VS := fun i => ⟨e ⟨i.val, by omega⟩, (he_S ⟨i.val, by omega⟩).mpr i.isLt⟩
  have hembS_inj : Function.Injective embS := by
    intro i j hij
    have h1 := e.injective (congrArg Subtype.val hij)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  let aS : VS := embS ⟨0, by omega⟩
  let bS : VS := embS ⟨m - 1, by omega⟩
  let lS : List VS := (List.finRange m).map embS
  have hlS_len : lS.length = m := by simp [lS]
  have hlS_ne : lS ≠ [] := by intro h; rw [h] at hlS_len; simp at hlS_len; omega
  have hlS_head : lS.head hlS_ne = aS := by
    rw [List.head_eq_getElem_zero]; simp [lS, aS]
  have hlS_last : lS.getLast hlS_ne = bS := by
    rw [List.getLast_eq_getElem]; simp [lS, bS]
  have hlS_adj : ∀ i : ℕ, (hi : i + 1 < lS.length) → GS.Adj lS[i] lS[i + 1] := by
    intro i hi
    have hi_lt : i + 1 < m := by omega
    simp only [lS, List.getElem_map, List.getElem_finRange]
    change G.Adj (e ⟨i, by omega⟩) (e ⟨i + 1, by omega⟩)
    have hsucc : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, by omega⟩ := by
      ext; rw [fin_add_one_val (by omega)]; simp [show i + 1 ≠ n by omega]
    simpa [hsucc] using he_adj ⟨i, by omega⟩
  obtain ⟨p0S, hp0S_sup, _, hp0S_edges⟩ := walkOfChain_exists GS lS hlS_ne hlS_adj
  let pGS : GS.Walk aS bS := p0S.copy hlS_head hlS_last
  have hpGS_sup : pGS.support = lS := by simp [pGS, hp0S_sup]
  have hpGS_edges_eq : pGS.edges = p0S.edges := Walk.edges_copy p0S hlS_head hlS_last
  have hpGS_path : pGS.IsPath :=
    Walk.IsPath.mk' (by rw [hpGS_sup]; exact (List.nodup_finRange m).map hembS_inj)
  have hpGS_ham : ∀ w : VS, w ∈ pGS.support := by
    intro w
    rw [hpGS_sup, List.mem_map]
    let idx := e.symm w.1
    have hidx : idx.val < m := (he_S idx).mp (by simp [idx, w.2])
    refine ⟨⟨idx.val, hidx⟩, List.mem_finRange _, ?_⟩
    apply Subtype.ext
    simp [embS, idx]
  have hdisj_GS : Disjoint pGS.edges.toFinset qGS.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [List.mem_toFinset] at hf1 hf2
    rw [hpGS_edges_eq] at hf1
    rcases (hp0S_edges f).mp hf1 with ⟨i, hi, rfl⟩
    have hi_lt : i + 1 < m := by omega
    simp only [lS, List.getElem_map, List.getElem_finRange] at hf2
    have hsucc : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, by omega⟩ := by
      ext; rw [fin_add_one_val (by omega)]; simp [show i + 1 ≠ n by omega]
    have hmem_c : s((embS ⟨i, by omega⟩).1, (embS ⟨i + 1, hi_lt⟩).1) ∈ c.edges := by
      exact (he_rim _ _).mpr ⟨⟨i, by omega⟩, by simp [embS, hsucc]⟩
    have hfFS : s(embS ⟨i, by omega⟩, embS ⟨i + 1, hi_lt⟩) ∈ qFS.edges := by
      simpa [qGS, Walk.edges_map] using hf2
    have hadjF : F.Adj (embS ⟨i, by omega⟩).1 (embS ⟨i + 1, hi_lt⟩).1 := qFS.adj_of_mem_edges hfFS
    exact hadjF.2 (Walk.adj_toSubgraph_iff_mem_edges.mpr hmem_c)
  obtain ⟨p'GS, hp'GS_path, hp'GS_ham, hp'GS_ne⟩ :=
    h1 GS aS bS x y pGS qGS (by rw [hcard_VS]; exact hS3) hpGS_path hpGS_ham hqGS_path hqGS_ham hdisj_GS
  let liftGS : GS →g G := ⟨Subtype.val, fun h => h⟩
  let p'_G : G.Walk aS.1 bS.1 := p'GS.map liftGS
  have hp'_G_path : p'_G.IsPath :=
    Walk.IsPath.mk' (by
      rw [Walk.support_map]
      exact hp'GS_path.support_nodup.map Subtype.val_injective)
  have hp'_G_mem_S : ∀ u : V, u ∈ p'_G.support ↔ u ∈ S := by
    intro u
    rw [Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨w, _, rfl⟩; exact w.2
    · intro hu; exact ⟨⟨u, hu⟩, hp'GS_ham ⟨u, hu⟩, rfl⟩
  let k_ext := n - m + 2
  let lExt : List V := (List.finRange k_ext).map (fun t =>
    if h : m - 1 + t.val < n then e ⟨m - 1 + t.val, h⟩ else e ⟨0, by omega⟩)
  have hlExt_len : lExt.length = k_ext := by simp [lExt]
  have hlExt_ne : lExt ≠ [] := by intro h; rw [h] at hlExt_len; simp [k_ext] at hlExt_len
  have hlExt_get : ∀ i : ℕ, (hi : i < k_ext) →
      lExt[i]'(by rw [hlExt_len]; exact hi) =
        if h : m - 1 + i < n then e ⟨m - 1 + i, h⟩ else e ⟨0, by omega⟩ := by
    intro i hi
    simp [lExt]
  have hlExt_head : lExt.head hlExt_ne = bS.1 := by
    rw [List.head_eq_getElem_zero, hlExt_get 0 (by dsimp [k_ext]; omega)]
    simp [bS, embS, show m - 1 < n by omega]
  have hlExt_last : lExt.getLast hlExt_ne = aS.1 := by
    rw [List.getLast_eq_getElem]
    have hidx : lExt.length - 1 = n - m + 1 := by rw [hlExt_len]; dsimp [k_ext]
    simp_rw [hidx]
    rw [hlExt_get (n - m + 1) (by dsimp [k_ext]; omega)]
    simp [aS, embS, show ¬ (m - 1 + (n - m + 1) < n) by omega]
  have hlExt_adj : ∀ i : ℕ, (hi : i + 1 < lExt.length) → G.Adj lExt[i] lExt[i + 1] := by
    intro i hi
    have hi_k : i + 1 < k_ext := by rw [hlExt_len] at hi; exact hi
    rw [hlExt_get i (by omega), hlExt_get (i + 1) hi_k]
    have h1 : m - 1 + i < n := by dsimp [k_ext] at hi_k; omega
    simp only [h1, ↓reduceDIte]
    by_cases h2 : m - 1 + (i + 1) < n
    · simp only [h2, ↓reduceDIte]
      have hsucc : (⟨m - 1 + i, h1⟩ : Fin n) + 1 = ⟨m - 1 + (i + 1), h2⟩ := by
        ext; rw [fin_add_one_val (by omega)]; simp [show m - 1 + i + 1 ≠ n by omega]; omega
      simpa [hsucc] using he_adj ⟨m - 1 + i, h1⟩
    · simp only [h2, ↓reduceDIte]
      have hsucc : (⟨m - 1 + i, h1⟩ : Fin n) + 1 = ⟨0, by omega⟩ := by
        ext; rw [fin_add_one_val (by omega)]; simp [show m - 1 + i + 1 = n by omega]
      simpa [hsucc] using he_adj ⟨m - 1 + i, h1⟩
  obtain ⟨ext0, hext0_sup, _, hext0_edges⟩ := walkOfChain_exists G lExt hlExt_ne hlExt_adj
  let extW : G.Walk bS.1 aS.1 := ext0.copy hlExt_head hlExt_last
  have hextW_sup : extW.support = lExt := by simp [extW, hext0_sup]
  have hextW_edges_eq : extW.edges = ext0.edges := Walk.edges_copy ext0 hlExt_head hlExt_last
  let d : G.Walk aS.1 aS.1 := p'_G.append extW
  have hd_sup : d.support = p'_G.support ++ lExt.tail := by
    rw [Walk.support_append, hextW_sup]
  have hlExt_tail_len : lExt.tail.length = n - m + 1 := by
    rw [List.length_tail, hlExt_len]; dsimp [k_ext]
  have hlExt_tail_get : ∀ i : ℕ, (hi : i < lExt.tail.length) →
      lExt.tail[i] = if h : m + i < n then e ⟨m + i, h⟩ else aS.1 := by
    intro i hi
    rw [List.getElem_tail, hlExt_get (i + 1) (by dsimp [k_ext]; omega)]
    have hmeq : m - 1 + (i + 1) = m + i := by omega
    by_cases h : m + i < n
    · have h' : m - 1 + (i + 1) < n := by omega
      simp only [h', h, ↓reduceDIte]
      congr 1; exact Fin.ext hmeq
    · have h' : ¬ (m - 1 + (i + 1) < n) := by omega
      simp only [h', h, ↓reduceDIte]; rfl
  have hlExt_tail_nodup : lExt.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    rw [hlExt_tail_get i hi, hlExt_tail_get j hj] at heq
    split_ifs at heq with h1 h2 h3
    · have := congrArg Fin.val (e.injective heq); dsimp at this; exact Fin.ext (by dsimp; omega)
    · have := congrArg Fin.val (e.injective heq); dsimp [aS, embS] at this; omega
    · have := congrArg Fin.val (e.injective heq); dsimp [aS, embS] at this; omega
    · exact Fin.ext (by dsimp; omega)
  have hlExt_mid_notS : ∀ i : ℕ, (hi : i < n - m) → lExt.tail[i]'(by
      rw [hlExt_tail_len]; omega) ∉ S := by
    intro i hi
    rw [hlExt_tail_get i (by rw [hlExt_tail_len]; omega)]
    simp only [show m + i < n by omega, ↓reduceDIte]
    intro hin
    have := (he_S ⟨m + i, by omega⟩).mp hin
    dsimp [m] at this; omega
  have hd_ham : ∀ w : V, w ∈ d.support := by
    intro w
    rw [hd_sup, List.mem_append]
    by_cases hw : w ∈ S
    · exact Or.inl ((hp'_G_mem_S w).mpr hw)
    · right
      let idx := e.symm w
      have hidx_lt : idx.val < n := idx.isLt
      have hge : m ≤ idx.val := by
        by_contra hlt
        have hmem : e idx ∈ S := (he_S idx).mpr (by omega)
        exact hw (by simpa [idx] using hmem)
      have hi : idx.val - m < lExt.tail.length := by
        rw [hlExt_tail_len]; omega
      have hget : lExt.tail[idx.val - m]'hi = w := by
        rw [hlExt_tail_get (idx.val - m) hi]
        have hlt : m + (idx.val - m) < n := by omega
        simp only [hlt, ↓reduceDIte]
        have : (⟨m + (idx.val - m), hlt⟩ : Fin n) = idx := Fin.ext (by dsimp; omega)
        rw [this]; exact e.apply_symm_apply w
      rw [← hget]
      exact List.getElem_mem hi
  have hd_tail_nodup : d.support.tail.Nodup := by
    rw [hd_sup]
    have hne_p : p'_G.support ≠ [] := Walk.support_ne_nil p'_G
    rw [List.tail_append_of_ne_nil hne_p, List.nodup_append]
    refine ⟨hp'_G_path.support_nodup.tail, hlExt_tail_nodup, ?_⟩
    intro u hu w hw
    have hu_in_S : u ∈ S := (hp'_G_mem_S u).mp (List.mem_of_mem_tail hu)
    have hu_nea : u ≠ aS.1 := by
      intro h; subst h
      have hnd' : (aS.1 :: p'_G.support.tail).Nodup := by
        have hcons : aS.1 :: p'_G.support.tail = p'_G.support :=
          (congrArg (· :: p'_G.support.tail) (Walk.head_support p'_G).symm).trans (List.cons_head_tail hne_p)
        rw [hcons]; exact hp'_G_path.support_nodup
      exact (List.nodup_cons.mp hnd').1 hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    by_cases hlast : i < n - m
    · exact fun h => hlExt_mid_notS i hlast (h ▸ hu_in_S)
    · rw [hlExt_tail_get i hi]
      simp only [show ¬ (m + i < n) by omega, ↓reduceDIte]
      exact hu_nea
  have hextW_edge_not_both_S : ∀ f ∈ extW.edges, ∃ u : V, u ∈ f ∧ u ∉ S := by
    intro f hf
    rw [hextW_edges_eq] at hf
    rcases (hext0_edges f).mp hf with ⟨i, hi, rfl⟩
    have hi_k : i + 1 < k_ext := by rw [hlExt_len] at hi; exact hi
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨lExt[1], Sym2.mem_mk_right _ _, ?_⟩
      rw [hlExt_get 1 hi_k]
      have hm_lt : m - 1 + 1 < n := by omega
      simp only [hm_lt, ↓reduceDIte]
      intro hin
      have := (he_S ⟨m - 1 + 1, hm_lt⟩).mp hin
      dsimp [m] at this; omega
    · refine ⟨lExt[i], Sym2.mem_mk_left _ _, ?_⟩
      rw [hlExt_get i (by omega)]
      have hlt : m - 1 + i < n := by dsimp [k_ext] at hi_k; omega
      simp only [hlt, ↓reduceDIte]
      intro hin
      have := (he_S ⟨m - 1 + i, hlt⟩).mp hin
      dsimp [m] at this; omega
  have hp'_edge_both_S : ∀ f ∈ p'_G.edges, ∀ u : V, u ∈ f → u ∈ S := by
    intro f hf u hu
    rw [Walk.edges_map, List.mem_map] at hf
    rcases hf with ⟨g, _, rfl⟩
    induction g using Sym2.ind with
    | _ w1 w2 =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact w1.2
      · exact w2.2
  have hextW_edges_nodup : extW.edges.Nodup := by
    have hlExt_nd : lExt.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      dsimp only at heq
      have hi_k : i < k_ext := by rw [hlExt_len] at hi; exact hi
      have hj_k : j < k_ext := by rw [hlExt_len] at hj; exact hj
      rw [hlExt_get i hi_k, hlExt_get j hj_k] at heq
      split_ifs at heq with h1 h2 h3
      · have := congrArg Fin.val (e.injective heq); dsimp at this; exact Fin.ext (by dsimp; omega)
      · have := congrArg Fin.val (e.injective heq); dsimp at this; omega
      · have := congrArg Fin.val (e.injective heq); dsimp at this; omega
      · dsimp [k_ext] at hi_k hj_k; exact Fin.ext (by dsimp; omega)
    exact (Walk.IsPath.mk' (by rw [hextW_sup]; exact hlExt_nd)).edges_nodup
  have hd_trail : d.IsTrail := by
    refine ⟨?_⟩
    rw [Walk.edges_append, List.nodup_append]
    refine ⟨hp'_G_path.edges_nodup, hextW_edges_nodup, ?_⟩
    intro f hf g hg heq
    subst heq
    obtain ⟨u, huf, hu_not⟩ := hextW_edge_not_both_S f hg
    exact hu_not (hp'_edge_both_S f hf u huf)
  have hd_ne : d ≠ Walk.nil := by
    intro h
    have hlen_d : p'_G.length + extW.length = 0 := by
      have := congrArg Walk.length h
      simpa [d, Walk.length_append] using this
    have h1 : extW.support.length = extW.length + 1 := Walk.length_support extW
    rw [hextW_sup, hlExt_len] at h1
    dsimp [k_ext] at h1
    omega
  have hd_cyc : d.IsCycle := ⟨⟨hd_trail, hd_ne⟩, hd_tail_nodup⟩
  refine ⟨aS.1, d, ⟨hd_cyc, hd_ham⟩, ?_⟩
  intro heq
  apply walk_map_edges_toFinset_inj liftGS Subtype.val_injective p'GS pGS hp'GS_ne
  ext f
  have hiff_d : f ∈ (p'GS.map liftGS).edges.toFinset ↔
      f ∈ d.edges.toFinset ∧ ∀ u : V, u ∈ f → u ∈ S := by
    simp only [d, Walk.edges_append, List.toFinset_append, Finset.mem_union, List.mem_toFinset]
    constructor
    · intro hf
      exact ⟨Or.inl hf, hp'_edge_both_S f hf⟩
    · rintro ⟨hf | hf, hall⟩
      · exact hf
      · obtain ⟨u, huf, hu_not⟩ := hextW_edge_not_both_S f hf
        exact absurd (hall u huf) hu_not
  have hiff_c : f ∈ (pGS.map liftGS).edges.toFinset ↔
      f ∈ c.edges.toFinset ∧ ∀ u : V, u ∈ f → u ∈ S := by
    rw [List.mem_toFinset, List.mem_toFinset]
    induction f using Sym2.ind with
    | _ u w =>
      rw [he_rim]
      constructor
      · intro hf
        rw [Walk.edges_map, List.mem_map] at hf
        rcases hf with ⟨g, hg, hgf⟩
        rw [hpGS_edges_eq] at hg
        rcases (hp0S_edges g).mp hg with ⟨i, hi, rfl⟩
        have hi_lt : i + 1 < m := by omega
        simp only [lS, List.getElem_map, List.getElem_finRange, Sym2.map_mk] at hgf
        have hsucc : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, by omega⟩ := by
          ext; rw [fin_add_one_val (by omega)]; simp [show i + 1 ≠ n by omega]
        refine ⟨⟨⟨i, by omega⟩, by rw [← hgf, hsucc]; rfl⟩, fun z hz => ?_⟩
        rw [← hgf, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact (embS ⟨i, by omega⟩).2
        · exact (embS ⟨i + 1, hi_lt⟩).2
      · rintro ⟨⟨i, hi⟩, hall⟩
        have huS : e i ∈ S := hall (e i) (by rw [hi]; exact Sym2.mem_mk_left _ _)
        have hwS : e (i + 1) ∈ S := hall (e (i + 1)) (by rw [hi]; exact Sym2.mem_mk_right _ _)
        have hi_lt : i.val < m := (he_S i).mp huS
        have hi1_lt : (i + 1).val < m := (he_S (i + 1)).mp hwS
        have hnext : i.val + 1 < m := by
          rw [fin_add_one_val (by omega)] at hi1_lt
          split_ifs at hi1_lt with hlast
          · omega
          · exact hi1_lt
        rw [Walk.edges_map, List.mem_map]
        refine ⟨s(embS ⟨i.val, hi_lt⟩, embS ⟨i.val + 1, hnext⟩), ?_, ?_⟩
        · rw [hpGS_edges_eq, hp0S_edges]
          exact ⟨i.val, by omega, by simp [lS]⟩
        · simp only [Sym2.map_mk]
          have hsucc : i + 1 = ⟨i.val + 1, by omega⟩ := by
            ext; rw [fin_add_one_val (by omega)]
            have hne_card : i.val + 1 ≠ Fintype.card V := by dsimp [n] at hn_ge; omega
            simp [hne_card]
          rw [hi, hsucc]; rfl
  rw [hiff_d, hiff_c, heq]

theorem main : H1 → H2 → type_of% @LovaszPlummerConjecture.sheehan_conjecture := by
  classical
  intro h1 h2 V _ _ G _ hfour v c hc
  by_cases hconn : (G \ c.toSubgraph.spanningCoe).Connected
  · exact second_cycle_of_connected_complement h1 G hfour c hc hconn
  · by_cases hsw : ∃ (n : ℕ) (_ : NeZero n) (e : Fin n ≃ V),
        (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) ∧
        ∃ i j : Fin n, G.Adj (e i) (e j) ∧ G.Adj (e (i + 1)) (e (j + 1)) ∧
          s(e i, e j) ∉ c.edges ∧ s(e (i + 1), e (j + 1)) ∉ c.edges
    · rcases hsw with ⟨n, _, e, hrim, i, j, hij, hi1j1, hni, _⟩
      exact second_cycle_of_two_switch G hfour c e hrim i j hij hi1j1 hni
    · by_cases hcut : ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧
          ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 ∧
          ((¬ ∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∨
           (¬ ∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ))
      · rcases hcut with ⟨S, hS2, hSc2, hle, hno | hno⟩
        · exact second_cycle_of_cut_no_component h1 G hfour c hc S hS2 hSc2 hle hno
        · have hle' : ((Sᶜ ×ˢ Sᶜᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 := by
            rw [cutCount_symm]; exact hle
          exact second_cycle_of_cut_no_component h1 G hfour c hc Sᶜ hSc2 (by simpa using hS2) hle' hno
      · apply h2 G hfour v c hc hconn
        · intro n _ e hrim i j hij hi1j1
          by_contra hboth
          push Not at hboth
          exact hsw ⟨n, inferInstance, e, hrim, i, j, hij, hi1j1, hboth.1, hboth.2⟩
        · intro S hS2 hSc2 hle
          by_contra hmiss
          have hdisj : (¬ ∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∨
              (¬ ∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ) := by
            tauto
          exact hcut ⟨S, hS2, hSc2, hle, hdisj⟩

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2

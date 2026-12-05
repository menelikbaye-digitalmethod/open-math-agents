import OMAStatements.S_mo_417308
import Mathlib

namespace OMA.P417308

open OMA.S_mo_417308 MvPolynomial
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

theorem mem_matchings {G : SimpleGraph V} {S : Finset V} {m : Finset (Sym2 V)} :
    m ∈ matchings G S ↔ IsMatchingIn G S m := by
  simp [matchings]

theorem mem_unmatched {S : Finset V} {m : Finset (Sym2 V)} {v : V} :
    v ∈ unmatched S m ↔ v ∈ S ∧ ∀ e ∈ m, v ∉ e := by
  simp [unmatched]

theorem matchings_erase (G : SimpleGraph V) (S : Finset V) (i : V) :
    matchings G (S.erase i) = (matchings G S).filter (fun m => ∀ e ∈ m, i ∉ e) := by
  ext m
  simp only [mem_matchings, Finset.mem_filter, IsMatchingIn, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun e he v hv => (h2 e he v hv).2, h3⟩, fun e he hi => (h2 e he i hi).1 rfl⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, fun e he v hv => ⟨fun h => h4 e he (h ▸ hv), h2 e he v hv⟩, h3⟩

theorem mterm_uncov {S : Finset V} {m : Finset (Sym2 V)} {i : V} (hi : i ∈ S)
    (hu : ∀ e ∈ m, i ∉ e) : mterm S m = X (Sum.inl i) * mterm (S.erase i) m := by
  unfold mterm
  have h : unmatched S m = insert i (unmatched (S.erase i) m) := by
    ext v
    simp only [mem_unmatched, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hu'⟩
      by_cases h : v = i
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, hv⟩, hu'⟩
    · rintro (rfl | ⟨⟨_, hv⟩, hu'⟩)
      · exact ⟨hi, hu⟩
      · exact ⟨hv, hu'⟩
  rw [h, Finset.prod_insert (by simp [mem_unmatched])]
  ring

theorem pd_prod {ι : Type} (b : V ⊕ Sym2 V) (s : Finset ι)
    (f : ι → MvPolynomial (V ⊕ Sym2 V) ℤ) (h : ∀ a ∈ s, pderiv b (f a) = 0) :
    pderiv b (∏ a ∈ s, f a) = 0 := by
  apply Finset.prod_induction f (fun p => pderiv b p = 0)
  · intro p q hp hq
    rw [Derivation.leibniz, hp, hq]
    simp
  · simp
  · exact h

theorem pd_zero {S : Finset V} {m : Finset (Sym2 V)} {i : V} (h : i ∉ unmatched S m) :
    pderiv (Sum.inl i) (mterm S m) = 0 := by
  unfold mterm
  have h1 : pderiv (Sum.inl i) ((-1 : MvPolynomial (V ⊕ Sym2 V) ℤ) ^ m.card) = 0 := by
    simp [Derivation.leibniz_pow]
  have h2 : pderiv (Sum.inl i)
      (∏ v ∈ unmatched S m, (X (Sum.inl v) : MvPolynomial (V ⊕ Sym2 V) ℤ)) = 0 := by
    apply pd_prod
    intro v hv
    rw [pderiv_X, Pi.single_apply, if_neg]
    rintro h'
    have : v = i := Sum.inl.inj h'
    exact h (this ▸ hv)
  have h3 : pderiv (Sum.inl i)
      (∏ e ∈ m, (X (Sum.inr e) : MvPolynomial (V ⊕ Sym2 V) ℤ) ^ 2) = 0 := by
    apply pd_prod
    intro e _
    simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  rw [Derivation.leibniz, Derivation.leibniz, h1, h2, h3]
  simp

theorem pd_matchPoly (G : SimpleGraph V) {S : Finset V} {i : V} (hi : i ∈ S) :
    pderiv (Sum.inl i) (matchPoly G S) = matchPoly G (S.erase i) := by
  unfold matchPoly
  rw [map_sum, matchings_erase, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs with hu
  · rw [mterm_uncov hi hu, Derivation.leibniz, pd_zero (by simp [mem_unmatched]), pderiv_X]
    simp
  · exact pd_zero (fun h => hu (mem_unmatched.1 h).2)

theorem split_term {G : SimpleGraph V} {S : Finset V} {m : Finset (Sym2 V)} (i : V)
    (hm : m ∈ matchings G S) :
    mterm S m = (if ∀ e ∈ m, i ∉ e then mterm S m else 0)
      + ∑ k : V, if s(i, k) ∈ m then mterm S m else 0 := by
  by_cases hu : ∀ e ∈ m, i ∉ e
  · rw [if_pos hu, Finset.sum_eq_zero, add_zero]
    intro k _
    rw [if_neg]
    intro hk
    exact hu _ hk (Sym2.mem_mk_left i k)
  · rw [if_neg hu, zero_add]
    push_neg at hu
    obtain ⟨e, he, hie⟩ := hu
    obtain ⟨k0, rfl⟩ := hie
    have key : ∀ k, s(i, k) ∈ m ↔ k = k0 := by
      intro k
      constructor
      · intro hk
        by_contra hne
        have hd := (mem_matchings.1 hm).2.2 _ hk _ he
          (fun h => hne (Sym2.congr_right.1 h))
        exact hd i (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · rintro rfl
        exact he
    simp [key]

theorem edge_sum (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {i : V} (hi : i ∈ S) (k : V) :
    ∑ m ∈ (matchings G S).filter (fun m => s(i, k) ∈ m), mterm S m
      = if k ∈ S.erase i ∧ G.Adj i k then
          -(X (Sum.inr s(i, k)) ^ 2 * matchPoly G ((S.erase i).erase k)) else 0 := by
  split_ifs with hc
  · obtain ⟨hk, hadj⟩ := hc
    rw [Finset.mem_erase] at hk
    have hnot : ∀ m' ∈ matchings G ((S.erase i).erase k), s(i, k) ∉ m' := by
      intro m' hm' h
      have := (mem_matchings.1 hm').2.1 _ h i (Sym2.mem_mk_left _ _)
      simp at this
    unfold matchPoly
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij' (fun m' _ => insert s(i, k) m') (fun m _ => m.erase s(i, k))
      ?_ ?_ ?_ ?_ ?_
    · intro m' hm'
      obtain ⟨h1, h2, h3⟩ := mem_matchings.1 hm'
      have hout : ∀ g ∈ m', ∀ v ∈ g, v ≠ i ∧ v ≠ k := by
        intro g hg v hv
        have := h2 g hg v hv
        simp only [Finset.mem_erase] at this
        exact ⟨this.2.1, this.1⟩
      rw [Finset.mem_filter, mem_matchings]
      refine ⟨⟨?_, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact (SimpleGraph.mem_edgeSet G).2 hadj
        · exact h1 f hf
      · intro f hf v hv
        rcases Finset.mem_insert.1 hf with rfl | hf
        · rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact hi
          · exact hk.2
        · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (h2 f hf v hv)).2).2
      · intro f hf g hg hne v hvf hvg
        rcases Finset.mem_insert.1 hf with rfl | hf' <;>
          rcases Finset.mem_insert.1 hg with rfl | hg'
        · exact hne rfl
        · rcases Sym2.mem_iff.1 hvf with rfl | rfl
          · exact (hout g hg' _ hvg).1 rfl
          · exact (hout g hg' _ hvg).2 rfl
        · rcases Sym2.mem_iff.1 hvg with rfl | rfl
          · exact (hout f hf' _ hvf).1 rfl
          · exact (hout f hf' _ hvf).2 rfl
        · exact h3 f hf' g hg' hne v hvf hvg
    · intro m hm
      obtain ⟨hm, hem⟩ := Finset.mem_filter.1 hm
      obtain ⟨h1, h2, h3⟩ := mem_matchings.1 hm
      rw [mem_matchings]
      refine ⟨fun f hf => h1 f (Finset.mem_of_mem_erase hf), ?_,
        fun f hf g hg => h3 f (Finset.mem_of_mem_erase hf) g (Finset.mem_of_mem_erase hg)⟩
      intro f hf v hv
      obtain ⟨hfe, hfm⟩ := Finset.mem_erase.1 hf
      have hd := h3 f hfm _ hem hfe v hv
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => hd (h ▸ Sym2.mem_mk_right i k), fun h => hd (h ▸ Sym2.mem_mk_left i k),
        h2 f hfm v hv⟩
    · intro m' hm'
      exact Finset.erase_insert (hnot m' hm')
    · intro m hm
      exact Finset.insert_erase (Finset.mem_filter.1 hm).2
    · intro m' hm'
      unfold mterm
      have hun : unmatched S (insert s(i, k) m') = unmatched ((S.erase i).erase k) m' := by
        ext v
        simp only [mem_unmatched, Finset.mem_erase, Finset.forall_mem_insert, Sym2.mem_iff]
        tauto
      rw [Finset.card_insert_of_notMem (hnot m' hm'), Finset.prod_insert (hnot m' hm'), hun]
      ring
  · apply Finset.sum_eq_zero
    intro m hm
    exfalso
    apply hc
    obtain ⟨hm, hem⟩ := Finset.mem_filter.1 hm
    obtain ⟨h1, h2, _⟩ := mem_matchings.1 hm
    have hadj : G.Adj i k := (SimpleGraph.mem_edgeSet G).1 (h1 _ hem)
    exact ⟨Finset.mem_erase.2 ⟨hadj.ne', h2 _ hem k (Sym2.mem_mk_right _ _)⟩, hadj⟩

/-- Deletion recurrence at a vertex. -/
theorem rec_matchPoly (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {i : V} (hi : i ∈ S) :
    matchPoly G S = X (Sum.inl i) * matchPoly G (S.erase i)
      - ∑ k : V, if k ∈ S.erase i ∧ G.Adj i k then
          X (Sum.inr s(i, k)) ^ 2 * matchPoly G ((S.erase i).erase k) else 0 := by
  have h0 : matchPoly G S = ∑ m ∈ matchings G S,
      ((if ∀ e ∈ m, i ∉ e then mterm S m else 0)
        + ∑ k : V, if s(i, k) ∈ m then mterm S m else 0) :=
    Finset.sum_congr rfl (fun m hm => split_term i hm)
  have h1 : (∑ m ∈ matchings G S, if ∀ e ∈ m, i ∉ e then mterm S m else 0)
      = X (Sum.inl i) * matchPoly G (S.erase i) := by
    rw [← Finset.sum_filter, ← matchings_erase]
    unfold matchPoly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [matchings_erase] at hm
    exact mterm_uncov hi (Finset.mem_filter.1 hm).2
  have h2 : (∑ k : V, ∑ m ∈ matchings G S, if s(i, k) ∈ m then mterm S m else 0)
      = ∑ k : V, if k ∈ S.erase i ∧ G.Adj i k then
          -(X (Sum.inr s(i, k)) ^ 2 * matchPoly G ((S.erase i).erase k)) else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter]
    exact edge_sum G hi k
  rw [h0, Finset.sum_add_distrib, Finset.sum_comm, h1, h2, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

/-- The summand of a walk: zero unless it is a path inside `S`. -/
noncomputable def pterm (G : SimpleGraph V) (S : Finset V) {i j : V} (p : G.Walk i j) :
    MvPolynomial (V ⊕ Sym2 V) ℤ :=
  if p.IsPath ∧ ∀ v ∈ p.support, v ∈ S then
    matchPoly G (S \ p.support.toFinset) ^ 2 *
      (p.edges.map (fun e => (X (Sum.inr e) : MvPolynomial (V ⊕ Sym2 V) ℤ) ^ 2)).prod
  else 0

noncomputable def F (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (i j : V) (n : ℕ) :
    MvPolynomial (V ⊕ Sym2 V) ℤ :=
  ∑ p ∈ G.finsetWalkLength n i j, pterm G S p

theorem pterm_cons (G : SimpleGraph V) (S : Finset V) {i k j : V} (h : G.Adj i k)
    (p : G.Walk k j) :
    pterm G S (SimpleGraph.Walk.cons h p)
      = if i ∈ S then X (Sum.inr s(i, k)) ^ 2 * pterm G (S.erase i) p else 0 := by
  unfold pterm
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    by_cases hc : p.IsPath ∧ ∀ v ∈ p.support, v ∈ S.erase i
    · have hc' : (SimpleGraph.Walk.cons h p).IsPath ∧
          ∀ v ∈ (SimpleGraph.Walk.cons h p).support, v ∈ S := by
        rw [SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨⟨hc.1, fun hip => by simpa using hc.2 i hip⟩, ?_⟩
        intro v hv
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hi
        · exact Finset.mem_of_mem_erase (hc.2 v hv)
      rw [if_pos hc, if_pos hc']
      have hs : S \ (SimpleGraph.Walk.cons h p).support.toFinset
          = S.erase i \ p.support.toFinset := by
        ext v
        simp
        tauto
      rw [hs, SimpleGraph.Walk.edges_cons, List.map_cons, List.prod_cons]
      ring
    · rw [if_neg hc, mul_zero, if_neg]
      rintro ⟨hp, hs⟩
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      apply hc
      refine ⟨hp.1, fun v hv => Finset.mem_erase.2 ⟨?_, hs v (by simp [hv])⟩⟩
      rintro rfl
      exact hp.2 hv
  · rw [if_neg hi, if_neg]
    rintro ⟨_, hs⟩
    exact hi (hs i (by simp))

theorem F_succ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (i j : V) (n : ℕ) :
    F G S i j (n + 1) = if i ∈ S then
      ∑ k : V, if G.Adj i k then X (Sum.inr s(i, k)) ^ 2 * F G (S.erase i) k j n else 0
      else 0 := by
  simp only [F, SimpleGraph.finsetWalkLength]
  have step : ∀ (w : G.neighborSet i) (T : Finset (G.Walk w j)),
      ∑ p ∈ T.map ⟨fun p => SimpleGraph.Walk.cons w.property p, fun _ _ h => by cases h; rfl⟩,
        pterm G S p
      = if i ∈ S then X (Sum.inr s(i, (w : V))) ^ 2 * ∑ p ∈ T, pterm G (S.erase i) p
        else 0 := by
    intro w T
    rw [Finset.sum_map]
    refine (Finset.sum_congr rfl (fun x _ => pterm_cons G S w.2 x)).trans ?_
    by_cases hi : i ∈ S
    · simp [hi, Finset.mul_sum]
    · simp [hi]
  rw [Finset.sum_biUnion]
  · rw [Finset.sum_congr rfl (fun w _ => step w _)]
    by_cases hi : i ∈ S
    · simp only [if_pos hi]
      rw [← Finset.sum_filter,
        Finset.sum_subtype (p := fun k => k ∈ G.neighborSet i) (Finset.univ.filter (G.Adj i))
          (by simp)]
    · simp [hi]
  · intro w _ w' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp hp'
    obtain ⟨q, _, rfl⟩ := hp
    obtain ⟨q', _, hq'⟩ := hp'
    apply hne
    have h1 : q'.getVert 0 = q.getVert 0 := congrArg (fun p => p.getVert 1) hq'
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_zero] at h1
    exact Subtype.ext h1.symm

theorem F_zero_ne (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {i j : V}
    (h : i ≠ j) : F G S i j 0 = 0 := by
  simp [F, SimpleGraph.finsetWalkLength, h]

theorem F_zero_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (j : V) :
    F G S j j 0 = if j ∈ S then matchPoly G (S.erase j) ^ 2 else 0 := by
  simp [F, SimpleGraph.finsetWalkLength, pterm, Finset.sdiff_singleton_eq_erase]

theorem F_loop (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (j : V) (n : ℕ) :
    F G S j j (n + 1) = 0 := by
  unfold F
  apply Finset.sum_eq_zero
  intro p hp
  unfold pterm
  rw [if_neg]
  rintro ⟨hpath, -⟩
  have := SimpleGraph.Walk.isPath_iff_eq_nil.1 hpath
  subst this
  rw [SimpleGraph.mem_finsetWalkLength_iff] at hp
  simp at hp

theorem F_notMem (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {i : V} (j : V)
    (n : ℕ) (hi : i ∉ S) : F G S i j n = 0 := by
  unfold F
  apply Finset.sum_eq_zero
  intro p _
  unfold pterm
  rw [if_neg]
  rintro ⟨_, hs⟩
  exact hi (hs i (SimpleGraph.Walk.start_mem_support p))

theorem loop_sum (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {j : V} (hj : j ∈ S)
    (N : ℕ) : ∑ n ∈ Finset.range (N + 1), F G S j j n = matchPoly G (S.erase j) ^ 2 := by
  rw [Finset.sum_range_succ', F_zero_eq, if_pos hj]
  simp [F_loop]

theorem key (G : SimpleGraph V) [DecidableRel G.Adj] : ∀ (N : ℕ) (S : Finset V) (i j : V),
    S.card ≤ N → i ∈ S → j ∈ S → i ≠ j →
    matchPoly G (S.erase i) * matchPoly G (S.erase j)
      - matchPoly G S * matchPoly G ((S.erase i).erase j)
    = ∑ n ∈ Finset.range N, F G S i j n := by
  intro N
  induction N with
  | zero =>
    intro S i j hc hi
    rw [Nat.le_zero, Finset.card_eq_zero] at hc
    subst hc
    simp at hi
  | succ N ih =>
    intro S i j hc hi hj hij
    have hjS' : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
    have hcard : (S.erase i).card ≤ N := by
      rw [Finset.card_erase_of_mem hi]
      omega
    have hN : 1 ≤ N := le_trans (Finset.card_pos.2 ⟨j, hjS'⟩) hcard
    rw [Finset.sum_range_succ', F_zero_ne G S hij, add_zero]
    simp only [F_succ, if_pos hi]
    rw [Finset.sum_comm]
    have hR : ∀ k, (∑ n ∈ Finset.range N,
        if G.Adj i k then X (Sum.inr s(i, k)) ^ 2 * F G (S.erase i) k j n else 0)
        = if k ∈ S.erase i ∧ G.Adj i k then X (Sum.inr s(i, k)) ^ 2 *
            (if k = j then matchPoly G ((S.erase i).erase j) ^ 2 else
              matchPoly G ((S.erase i).erase k) * matchPoly G ((S.erase i).erase j)
                - matchPoly G (S.erase i) * matchPoly G (((S.erase i).erase k).erase j))
          else 0 := by
      intro k
      by_cases hadj : G.Adj i k
      · simp only [hadj, if_true, and_true]
        rw [← Finset.mul_sum]
        by_cases hk : k ∈ S.erase i
        · rw [if_pos hk]
          by_cases hkj : k = j
          · subst hkj
            rw [if_pos rfl]
            obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
            rw [loop_sum G hk]
          · rw [if_neg hkj, ih _ k j hcard hk hjS' hkj]
        · rw [if_neg hk, Finset.sum_eq_zero (fun n _ => F_notMem G j n hk), mul_zero]
      · simp [hadj]
    rw [Finset.sum_congr rfl (fun k _ => hR k)]
    have e1 : (S.erase j).erase i = (S.erase i).erase j := Finset.erase_right_comm
    rw [rec_matchPoly G hi, rec_matchPoly G (S := S.erase j) (i := i)
      (Finset.mem_erase.2 ⟨hij, hi⟩), e1]
    have hL : matchPoly G (S.erase i) *
        (X (Sum.inl i) * matchPoly G ((S.erase i).erase j)
          - ∑ k : V, if k ∈ (S.erase i).erase j ∧ G.Adj i k then
              X (Sum.inr s(i, k)) ^ 2 * matchPoly G (((S.erase i).erase j).erase k) else 0)
        - (X (Sum.inl i) * matchPoly G (S.erase i)
          - ∑ k : V, if k ∈ S.erase i ∧ G.Adj i k then
              X (Sum.inr s(i, k)) ^ 2 * matchPoly G ((S.erase i).erase k) else 0)
          * matchPoly G ((S.erase i).erase j)
        = ∑ k : V, ((if k ∈ S.erase i ∧ G.Adj i k then
              X (Sum.inr s(i, k)) ^ 2 * matchPoly G ((S.erase i).erase k) else 0)
              * matchPoly G ((S.erase i).erase j)
            - matchPoly G (S.erase i) * (if k ∈ (S.erase i).erase j ∧ G.Adj i k then
              X (Sum.inr s(i, k)) ^ 2 * matchPoly G (((S.erase i).erase j).erase k) else 0)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hL]
    apply Finset.sum_congr rfl
    intro k _
    have e2 : ((S.erase i).erase j).erase k = ((S.erase i).erase k).erase j :=
      Finset.erase_right_comm
    by_cases hc : k ∈ S.erase i ∧ G.Adj i k
    · simp only [if_pos hc]
      by_cases hkj : k = j
      · rw [if_pos hkj, if_neg (by rintro ⟨h, -⟩; exact (Finset.mem_erase.1 h).1 hkj)]
        subst hkj
        ring
      · rw [if_neg hkj, if_pos ⟨Finset.mem_erase.2 ⟨hkj, hc.1⟩, hc.2⟩, e2]
        ring
    · simp only [if_neg hc]
      rw [if_neg (fun h => hc ⟨Finset.mem_of_mem_erase h.1, h.2⟩)]
      ring

end OMA.P417308

open OMA.S_mo_417308 OMA.P417308 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_417308.main := by
  intro V _ _ G _ i j hij
  rw [pd_matchPoly G (Finset.mem_univ j), pd_matchPoly G (Finset.mem_univ i),
    pd_matchPoly G (S := Finset.univ.erase j) (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩),
    Finset.erase_right_comm,
    key G (Fintype.card V) Finset.univ i j (by simp) (Finset.mem_univ _) (Finset.mem_univ _) hij]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : G.Path i j => (p : G.Walk i j).length) (t := Finset.range (Fintype.card V))
    (fun p _ => Finset.mem_range.2 p.2.length_lt)]
  apply Finset.sum_congr rfl
  intro n _
  unfold F pterm
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun (p : G.Path i j) _ => (p : G.Walk i j))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff, Finset.mem_univ,
      implies_true, and_true]
    exact ⟨hp, p.2⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro w hw
    simp only [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff, Finset.mem_univ,
      implies_true, and_true] at hw
    exact ⟨⟨w, hw.2⟩, by simp [hw.1], rfl⟩
  · intro p _
    rfl

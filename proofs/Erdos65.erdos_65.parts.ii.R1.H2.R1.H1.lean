import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1
import Mathlib

/-!
# Even cycles in the dense bipartite case

Count the missing pairs between the two color classes, then trim the classes to equal size.
-/

open SimpleGraph Finset
open scoped Classical

private noncomputable def missingPairs {V : Type*} (G : SimpleGraph V)
    (s t : Finset V) : Finset (V × V) :=
  (s ×ˢ t).filter fun z => ¬ G.Adj z.1 z.2

private lemma mem_missingPairs {V : Type*} {G : SimpleGraph V}
    {s t : Finset V} {z : V × V} :
    z ∈ missingPairs G s t ↔ z.1 ∈ s ∧ z.2 ∈ t ∧ ¬ G.Adj z.1 z.2 := by
  simp [missingPairs, and_assoc]

private lemma missingPairs_mono {V : Type*} (G : SimpleGraph V)
    {s s' t t' : Finset V} (hs : s' ⊆ s) (ht : t' ⊆ t) :
    missingPairs G s' t' ⊆ missingPairs G s t := by
  intro z hz
  obtain ⟨h₁, h₂, h₃⟩ := mem_missingPairs.mp hz
  exact mem_missingPairs.mpr ⟨hs h₁, ht h₂, h₃⟩

private lemma card_missingPairs_comm {V : Type*} (G : SimpleGraph V)
    (s t : Finset V) : (missingPairs G s t).card = (missingPairs G t s).card := by
  apply Finset.card_equiv (Equiv.prodComm V V)
  intro z
  simp only [mem_missingPairs, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [G.adj_comm z.1 z.2]
  tauto

private lemma card_edgeFinset_add_missingPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s t : Finset V} (hb : G.IsBipartiteWith (s : Set V) (t : Set V)) :
    G.edgeFinset.card + (missingPairs G s t).card = s.card * t.card := by
  let present := (s ×ˢ t).filter fun z : V × V => G.Adj z.1 z.2
  have hmem {z : V × V} : z ∈ present ↔ z.1 ∈ s ∧ z.2 ∈ t ∧ G.Adj z.1 z.2 := by
    simp [present, and_assoc]
  have hcard : present.card = G.edgeFinset.card := by
    apply Finset.card_nbij (fun z : V × V => s(z.1, z.2))
    · intro z hz
      exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hmem.mp hz).2.2)
    · intro z hz w hw heq
      rcases Sym2.eq_iff.mp heq with h | h
      · exact Prod.ext h.1 h.2
      · exact (Set.disjoint_left.mp hb.disjoint (hmem.mp hz).1
          (h.1.symm ▸ (hmem.mp hw).2.1)).elim
    · intro e he
      induction e using Sym2.inductionOn with
      | hf x y =>
        have hadj := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
        rcases hb.mem_of_adj hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨(x, y), hmem.mpr ⟨hx, hy, hadj⟩, rfl⟩
        · exact ⟨(y, x), hmem.mpr ⟨hy, hx, hadj.symm⟩, Sym2.eq_swap⟩
  rw [← hcard, ← Finset.card_product]
  exact Finset.card_filter_add_card_filter_not (fun z : V × V => G.Adj z.1 z.2)

/-- In a nonempty class, a vertex can be removed along with a missing pair whenever one exists. -/
private lemma exists_erase_missing_left {V : Type*} (G : SimpleGraph V)
    {s t : Finset V} (hs : s.Nonempty) :
    ∃ x ∈ s, (missingPairs G (s.erase x) t).card ≤ (missingPairs G s t).card - 1 := by
  by_cases hm : (missingPairs G s t).Nonempty
  · obtain ⟨z, hz⟩ := hm
    refine ⟨z.1, (mem_missingPairs.mp hz).1, ?_⟩
    have hsub := missingPairs_mono G (Finset.erase_subset z.1 s) (Subset.rfl (s := t))
    have hlt : missingPairs G (s.erase z.1) t ⊂ missingPairs G s t :=
      (Finset.ssubset_iff_of_subset hsub).mpr ⟨z, hz, by simp [mem_missingPairs]⟩
    have := Finset.card_lt_card hlt
    omega
  · obtain ⟨x, hx⟩ := hs
    refine ⟨x, hx, ?_⟩
    have hle := Finset.card_le_card
      (missingPairs_mono G (Finset.erase_subset x s) (Subset.rfl (s := t)))
    rw [Finset.not_nonempty_iff_eq_empty.mp hm, Finset.card_empty] at hle ⊢
    omega

private lemma trim_left {V : Type*} (G : SimpleGraph V) (t : Finset V) (j d : ℕ)
    (s : Finset V) (hs : s.card = j + d) :
    ∃ s' ⊆ s, s'.card = j ∧ (missingPairs G s' t).card ≤ (missingPairs G s t).card - d := by
  induction d generalizing s with
  | zero => exact ⟨s, Subset.rfl, by simpa using hs, by simp⟩
  | succ d ih =>
    obtain ⟨x, hx, hmissing⟩ := exists_erase_missing_left G (t := t)
      (Finset.card_pos.mp (by omega : 0 < s.card))
    have hcard : (s.erase x).card = j + d := by
      rw [Finset.card_erase_of_mem hx]
      omega
    obtain ⟨s', hsub, hs', hbound⟩ := ih (s.erase x) hcard
    exact ⟨s', hsub.trans (Finset.erase_subset x s), hs', by omega⟩

private lemma le_part {n a p q : ℕ} (horder : 2 * a ≤ n)
    (hsum : p + q = n) (hedges : a * (n - a) ≤ p * q) : a ≤ p := by
  by_contra! h
  have hp : 0 < (a - p) * (n - a - p) := Nat.mul_pos (by omega) (by omega)
  have h₁ : a - p + p = a := by omega
  have h₂ : n - a - p + p = n - a := by omega
  have h₃ : q = a + (n - a - p) := by omega
  rw [← h₂, h₃] at hedges
  nlinarith only [hedges, hp, congrArg (· * (n - a - p)) h₁]

private lemma dense_missing_bound {n a p q m : ℕ} (horder : 2 * a ≤ n)
    (hsum : p + q = n) (hedges : a * (n - a) + m ≤ p * q)
    (hband : (n - 2 * a)^2 + 5 < 2 * n) :
    a ≤ p ∧ a ≤ q ∧ m + a + 2 ≤ n := by
  have hcount : a * (n - a) ≤ p * q := by omega
  have hp := le_part horder hsum hcount
  have hq := le_part horder (by omega : q + p = n) (by simpa [Nat.mul_comm] using hcount)
  refine ⟨hp, hq, ?_⟩
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hsub : n - a = a + (x + y) := by omega
  rw [hsub] at hedges
  have hm : m ≤ x * y := by nlinarith only [hedges]
  have hsquare : 4 * (x * y) ≤ (x + y)^2 := by
    zify
    nlinarith only [sq_nonneg ((x : ℤ) - y)]
  have hsub' : n - 2 * a = x + y := by omega
  rw [hsub'] at hband
  have hmul := Nat.mul_le_mul_left 4 hm
  omega

private lemma exists_complete_right {V : Type*} (G : SimpleGraph V) {s t : Finset V}
    (hm : (missingPairs G s t).card < t.card) :
    ∃ y ∈ t, ∀ x ∈ s, G.Adj x y := by
  have hlt : ((missingPairs G s t).image Prod.snd).card < t.card :=
    Finset.card_image_le.trans_lt hm
  obtain ⟨y, hyt, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨y, hyt, fun x hx => ?_⟩
  by_contra hn
  exact hy (Finset.mem_image.mpr ⟨(x, y), mem_missingPairs.mpr ⟨hx, hyt, hn⟩, rfl⟩)

/-- With at most `j - 2` missing pairs, a cycle visits every vertex of the two parts.
Remove one left vertex and one universal right vertex, then splice them into the smaller cycle
at a second universal right vertex. -/
private lemma balanced_cycle {V : Type*} (G : SimpleGraph V) {s t : Finset V} {j : ℕ}
    (hj : 2 ≤ j) (hs : s.card = j) (ht : t.card = j)
    (hd : Disjoint s t) (hind : ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y)
    (hm : (missingPairs G s t).card ≤ j - 2) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * j ∧
      ∀ x, x ∈ w.support ↔ x ∈ s ∨ x ∈ t := by
  induction j using Nat.strong_induction_on generalizing s t with
  | h j ih =>
    have hne (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ t) : x ≠ y := by
      intro he
      subst y
      exact Finset.disjoint_left.mp hd hx hy
    by_cases htwo : j = 2
    · rw [htwo] at hs ht hm ⊢
      have hcomplete (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ t) : G.Adj x y := by
        by_contra hn
        have hmem : (x, y) ∈ missingPairs G s t := mem_missingPairs.mpr ⟨hx, hy, hn⟩
        have := Finset.card_pos.mpr ⟨(x, y), hmem⟩
        omega
      obtain ⟨x₀, x₁, hx, rfl⟩ := Finset.card_eq_two.mp hs
      obtain ⟨y₀, y₁, hy, rfl⟩ := Finset.card_eq_two.mp ht
      let w : G.Walk x₀ x₀ :=
        .cons (hcomplete x₀ (by simp) y₀ (by simp))
          (.cons (hcomplete x₁ (by simp) y₀ (by simp)).symm
            (.cons (hcomplete x₁ (by simp) y₁ (by simp))
              (.cons (hcomplete x₀ (by simp) y₁ (by simp)).symm .nil)))
      have hw : w.IsCycle := by
        apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        refine ⟨Walk.IsPath.mk' ?_, by change 3 ≤ 4; decide⟩
        change (y₀ :: x₁ :: y₁ :: [x₀]).Nodup
        have h₀₀ := hne x₀ (by simp) y₀ (by simp)
        have h₀₁ := hne x₀ (by simp) y₁ (by simp)
        have h₁₀ := hne x₁ (by simp) y₀ (by simp)
        have h₁₁ := hne x₁ (by simp) y₁ (by simp)
        simp [h₀₀.symm, h₀₁.symm, h₁₀.symm, h₁₁, hx.symm, hy]
      refine ⟨x₀, w, hw, rfl, fun z => ?_⟩
      simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        Finset.mem_insert, Finset.mem_singleton, or_false]
      tauto
    · obtain ⟨x, hx, hxmiss⟩ := exists_erase_missing_left G (t := t)
        (Finset.card_pos.mp (by omega : 0 < s.card))
      obtain ⟨y, hy, hyAdj⟩ := exists_complete_right G (s := s) (t := t) (by omega)
      have hsubS := Finset.erase_subset x s
      have hsubT := Finset.erase_subset y t
      have hs' : (s.erase x).card = j - 1 := by rw [Finset.card_erase_of_mem hx, hs]
      have ht' : (t.erase y).card = j - 1 := by rw [Finset.card_erase_of_mem hy, ht]
      obtain ⟨r, hr, hrAdj⟩ := exists_complete_right G (s := s) (t := t.erase y) (by
        have := Finset.card_le_card (missingPairs_mono G (Subset.rfl (s := s)) hsubT)
        omega)
      have hm' : (missingPairs G (s.erase x) (t.erase y)).card ≤ (j - 1) - 2 := by
        have := Finset.card_le_card (missingPairs_mono G (Subset.rfl (s := s.erase x)) hsubT)
        omega
      obtain ⟨v, w, hw, hlen, hsupp⟩ := ih (j - 1) (by omega)
        (s := s.erase x) (t := t.erase y) (by omega) hs' ht' (hd.mono hsubS hsubT)
        (fun u hu v hv => hind u (hsubT hu) v (hsubT hv)) hm'
      have hrmem : r ∈ w.support := (hsupp r).mpr (Or.inr hr)
      let c := w.rotate r hrmem
      have hc : c.IsCycle := hw.rotate hrmem
      have hclen : c.length = 2 * (j - 1) := by simpa [c] using hlen
      have hcs (z : V) : z ∈ c.support ↔ z ∈ s.erase x ∨ z ∈ t.erase y := by
        simpa [c] using hsupp z
      clear_value c
      cases c with
      | nil =>
        simp at hclen
        omega
      | cons hrz p =>
        rename_i z
        have hzmem : z ∈ (Walk.cons hrz p).support :=
          List.mem_cons_of_mem _ p.start_mem_support
        have hz : z ∈ s := by
          rcases (hcs z).mp hzmem with h | h
          · exact hsubS h
          · exact (hind r (hsubT hr) z (hsubT h) hrz).elim
        have hxout : x ∉ p.support := by
          intro h
          rcases (hcs x).mp (List.mem_cons_of_mem _ h) with h | h
          · exact (Finset.mem_erase.mp h).1 rfl
          · exact Finset.disjoint_left.mp hd hx (hsubT h)
        have hyout : y ∉ p.support := by
          intro h
          rcases (hcs y).mp (List.mem_cons_of_mem _ h) with h | h
          · exact Finset.disjoint_left.mp hd (hsubS h) hy
          · exact (Finset.mem_erase.mp h).1 rfl
        let c' : G.Walk r r :=
          .cons (hrAdj x hx).symm (.cons (hyAdj x hx) (.cons (hyAdj z hz).symm p))
        have hc'len : c'.length = 2 * j := by
          simp only [c', Walk.length_cons] at hclen ⊢
          omega
        have hc' : c'.IsCycle := by
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          refine ⟨Walk.IsPath.mk' ?_, by omega⟩
          change (x :: y :: p.support).Nodup
          have hp : p.support.Nodup := hc.support_nodup
          simp [hxout, hyout, hne x hx y hy, hp]
        refine ⟨r, c', hc', hc'len, fun u => ?_⟩
        by_cases hux : u = x
        · subst u
          simp [c', hx]
        by_cases huy : u = y
        · subst u
          simp [c', hy]
        simpa [c', Finset.mem_erase, hux, huy] using hcs u

theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1.H1 := by
  intro n a V _ G hcard ha horder hedges hband hbip j hj
  obtain ⟨hj₂, hja⟩ := Finset.mem_Icc.mp hj
  obtain ⟨S, T, hb⟩ := hbip.exists_isBipartiteWith
  have hT : T ⊆ Sᶜ := hb.disjoint.subset_compl_left
  have hb' : G.IsBipartiteWith S Sᶜ := by
    refine ⟨disjoint_compl_right, ?_⟩
    intro x y he
    rcases hb.mem_of_adj he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hx, hT hy⟩
    · exact Or.inr ⟨hT hx, hy⟩
  let s := S.toFinset
  let t := sᶜ
  have hst : G.IsBipartiteWith (s : Set V) (t : Set V) := by
    simpa [t, s, Finset.coe_compl] using hb'
  have hsum : s.card + t.card = n := (Finset.card_add_card_compl s).trans hcard
  have he : G.edgeFinset.card = G.edgeSet.ncard :=
    G.edgeFinset_card.trans (Set.fintypeCard_eq_ncard _)
  have hm := card_edgeFinset_add_missingPairs G hst
  obtain ⟨hs, ht, hbound⟩ := dense_missing_bound horder hsum
    (by omega : a * (n - a) + (missingPairs G s t).card ≤ s.card * t.card) hband
  obtain ⟨s', hss', hs', hmiss⟩ := trim_left G t j (s.card - j) s (by omega)
  obtain ⟨t', htt', ht', hmiss'⟩ := trim_left G s' j (t.card - j) t (by omega)
  rw [card_missingPairs_comm G t s', card_missingPairs_comm G t' s'] at hmiss'
  have hdisj : Disjoint s' t' := (Finset.disjoint_coe.mp hst.disjoint).mono hss' htt'
  have hind : ∀ x ∈ t', ∀ y ∈ t', ¬ G.Adj x y := by
    intro x hx y hy hadj
    rcases hst.mem_of_adj hadj with ⟨hl, _⟩ | ⟨_, hl⟩
    · exact Set.disjoint_left.mp hst.disjoint hl (htt' hx)
    · exact Set.disjoint_left.mp hst.disjoint hl (htt' hy)
  obtain ⟨v, w, hw, hlen, _⟩ := balanced_cycle G hj₂ hs' ht' hdisj hind (by omega)
  exact ⟨v, w, hw, hlen⟩

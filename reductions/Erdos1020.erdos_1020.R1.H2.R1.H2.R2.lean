import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1

-- Reduction Erdos1020.erdos_1020.R1.H2.R1.H2.R2 of step Erdos1020.erdos_1020.R1.H2.R1.H2
-- Credit: @andrewleber

/-!
# A trace reduction for the middle range of the Erdős matching conjecture

Compress to a shifted uniform family and take traces on the first rk−1 vertices.
Disjoint traces lift to a matching by maximizing the union of representative edges.
A singleton trace allows deletion of its vertex and induction on the matching size.
Without a singleton, counting all possible completions gives the weighted trace bound.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2

open Finset

/-- Only the short interval immediately above Frankl's threshold can be reached
when induction deletes one vertex. This is a restriction of Frankl's large-n theorem. -/
def H1 : Prop := ∀ r n k : ℕ, 3 ≤ r → 3 ≤ k → (2*k-1)*r-k+1 ≤ n →
    n+1 < (2*(k+1)-1)*r-(k+1)+1 →
    Erdos1020.f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)

/-- The remaining weighted extremal problem on rk−1 vertices. Traces have size
between two and r. They are shifted in the ground set and closed under all one-point
extensions up to rank r. The weight counts possible tails outside the ground set. -/
def H2 : Prop := ∀ r n k : ℕ, 3 ≤ r → 3 ≤ k → r*k ≤ n → n < (2*k-1)*r-k+1 →
  ∀ (B : Finset (Fin n)) (G : Finset (Finset (Fin n))), B.card = r*k-1 →
    (∀ t ∈ G, t ⊆ B ∧ 2 ≤ t.card ∧ t.card ≤ r) →
    (∀ t ∈ G, ∀ i j : Fin n, i ∈ B → i < j → j ∈ t → i ∉ t → insert i (t.erase j) ∈ G) →
    (∀ t ∈ G, t.card < r → ∀ i ∈ B, i ∉ t → insert i t ∈ G) →
    ¬G.HasHypergraphMatching k →
    (∑ t ∈ G, (n - B.card).choose (r - t.card)) ≤
      max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)


variable {α : Type*} [DecidableEq α]

private theorem swap_edge {i j : α} (hij : i ≠ j) {e : Finset α}
    (hi : i ∈ e) (hj : j ∉ e) :
    e.map (Equiv.swap i j).toEmbedding = (e ⊔ {j}) \ {i} := by
  ext x
  rw [mem_map_equiv]
  by_cases hxi : x = i
  · subst x; simp [hj]
  by_cases hxj : x = j
  · subst x; simp [hi, hij.symm]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]

private theorem swap_fixes {i j : α} {e : Finset α} (hi : i ∉ e) (hj : j ∉ e) :
    e.map (Equiv.swap i j).toEmbedding = e := by
  ext x
  rw [mem_map_equiv]
  by_cases hxi : x = i
  · subst x; simp [hi, hj]
  by_cases hxj : x = j
  · subst x; simp [hi, hj]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- A matching in the shifted family pulls back by the identity or by a single
transposition of the whole matching. No uniformity hypothesis is required. -/
theorem matching_of_shift {F : Finset (Finset α)} {i j : α} (hij : i ≠ j) {k : ℕ}
    (hm : Finset.HasHypergraphMatching (UV.compression {i} {j} F) k) :
    Finset.HasHypergraphMatching F k := by
  classical
  obtain ⟨M, hM, hcard, hdis⟩ := hm
  by_cases hMF : M ⊆ F
  · exact ⟨M, hMF, hcard, hdis⟩
  obtain ⟨e, he, hef⟩ := Finset.not_subset.1 hMF
  have hie : i ∈ e := singleton_subset_iff.1 (UV.le_of_mem_compression_of_notMem (hM he) hef)
  have hje : j ∉ e := disjoint_singleton_left.1 (UV.disjoint_of_mem_compression_of_notMem (hM he) hef)
  let σ := (Equiv.swap i j).finsetCongr
  have hσ (s : Finset α) (hs : s ∈ M) : σ s ∈ F := by
    change s.map (Equiv.swap i j).toEmbedding ∈ F
    by_cases hse : s = e
    · subst s
      rw [swap_edge hij hie hje]
      exact UV.sup_sdiff_mem_of_mem_compression_of_notMem (hM he) hef
    have his : i ∉ s := fun hit => disjoint_left.1 (hdis hs he hse) hit hie
    by_cases hjs : j ∈ s
    · rw [Equiv.swap_comm i j, swap_edge hij.symm hjs his]
      exact UV.sup_sdiff_mem_of_mem_compression (hM hs)
        (singleton_subset_iff.2 hjs) (disjoint_singleton_left.2 his)
    · rw [swap_fixes his hjs]
      by_contra hsf
      exact his (singleton_subset_iff.1 (UV.le_of_mem_compression_of_notMem (hM hs) hsf))
  refine ⟨M.map σ.toEmbedding, ?_, (card_map _).trans hcard, ?_⟩
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hs
    exact hσ a ha
  · intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hs
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ht
    exact (Finset.disjoint_map _).2 (hdis ha hb fun hab => hst (congrArg σ hab))

private lemma compress_edge {i j : α} {e : Finset α} (hij : i ≠ j)
    (hi : i ∉ e) (hj : j ∈ e) :
    UV.compress {i} {j} e = insert i (e.erase j) := by
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.2 hi) (singleton_subset_iff.2 hj)]
  ext x
  by_cases he : x = i
  · subst x; simp [hij]
  · simp [he, and_comm]

private theorem shift_weight_lt {n : ℕ} {F : Finset (Finset (Fin n))} {i j : Fin n}
    (hij : i < j) (hchange : UV.compression {i} {j} F ≠ F) :
    (∑ e ∈ UV.compression {i} {j} F, ∑ v ∈ e, v.val) < (∑ e ∈ F, ∑ v ∈ e, v.val) := by
  classical
  let c := UV.compress ({i} : Finset _) {j}
  have split : {e ∈ F | c e ∈ F} ∪ {e ∈ F | c e ∉ F} = F := filter_union_filter_not_eq _ _
  have hmoved : {e ∈ F | c e ∉ F}.Nonempty := by
    contrapose! hchange
    unfold UV.compression
    change {e ∈ F | c e ∈ F} ∪ {e ∈ F.image c | e ∉ F} = F
    rw [filter_image, hchange, image_empty, union_empty]
    simpa only [hchange, union_empty] using split
  rw [UV.compression, sum_union UV.compress_disjoint]
  conv_rhs => rw [← split]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  apply sum_lt_sum_of_nonempty hmoved
  intro e he
  have hne : c e ≠ e := by
    intro hh
    apply (mem_filter.1 he).2
    rw [hh]
    exact (mem_filter.1 he).1
  have hh : Disjoint ({i} : Finset _) e ∧ ({j} : Finset _) ≤ e := by
    by_contra hh
    exact hne (if_neg hh)
  have hi := disjoint_singleton_left.1 hh.1
  have hj := singleton_subset_iff.1 hh.2
  rw [compress_edge hij.ne hi hj, sum_insert (fun h => hi (mem_erase.1 h).2)]
  have hsum := Finset.sum_erase_add e Fin.val hj
  have : i.val < j.val := hij
  omega

/-- An arbitrary uniform matching-free family can be replaced by a shifted
one on the same vertices with the same number of edges. -/
theorem shifted_model {n r k : ℕ} (F : Finset (Finset (Fin n)))
    (hs : (F : Set (Finset (Fin n))).Sized r) (hm : ¬F.HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧
      (G : Set (Finset (Fin n))).Sized r ∧ ¬G.HasHypergraphMatching k ∧ (∀ i j : Fin n, i < j → ∀ e ∈ G, j ∈ e → i ∉ e → insert i (e.erase j) ∈ G) := by
  classical
  by_cases hstable : ∀ i j : Fin n, i < j → UV.compression {i} {j} F = F
  · refine ⟨F, rfl, hs, hm, fun i j hij e he hj hi => ?_⟩
    have hx := UV.compress_mem_compression (u := ({i} : Finset _)) (v := {j}) he
    rwa [hstable i j hij, compress_edge hij.ne hi hj] at hx
  · push Not at hstable
    obtain ⟨i,j,hij,hd⟩ := hstable
    obtain ⟨G,hG,hGr,hGm,hGs⟩ := shifted_model (UV.compression {i} {j} F)
      (hs.uvCompression (show ({i} : Finset _).card = ({j} : Finset _).card by simp))
      (fun h => hm (matching_of_shift hij.ne h))
    exact ⟨G, hG.trans (UV.card_compression _ _ _), hGr, hGm, hGs⟩
termination_by (∑ e ∈ F, ∑ v ∈ e, v.val)
decreasing_by exact shift_weight_lt hij hd

private lemma mem_support {n k : ℕ} {a : Fin k → Finset (Fin n)} {v : Fin n} :
    v ∈ (univ.biUnion a) ↔ ∃ i, v ∈ a i := by simp

private lemma collision_bound {n r k : ℕ} {a : Fin k → Finset (Fin n)}
    (hsize : ∀ i, (a i).card = r) {i j : Fin k} (hij : i ≠ j) {v : Fin n}
    (hi : v ∈ a i) (hj : v ∈ a j) : ((univ.biUnion a)).card < r * k := by
  classical
  let b := Function.update a i ((a i).erase v)
  have hsub : (univ.biUnion a) ⊆ (univ.biUnion b) := by
    intro x hx
    obtain ⟨s, hs⟩ := mem_support.1 hx
    apply mem_support.2
    by_cases hsi : s = i
    · subst s
      by_cases hxv : x = v
      · exact ⟨j, by simpa [b, hij.symm, hxv] using hj⟩
      · exact ⟨i, by simpa [b, hxv] using hs⟩
    · exact ⟨s, by simpa [b, hsi] using hs⟩
  have hlt : (∑ s, (b s).card) < ∑ s : Fin k, r := by
    apply sum_lt_sum
    · intro s _
      by_cases hsi : s = i
      · subst s; simp [b, card_erase_of_mem hi, hsize]
      · simp [b, hsi, hsize]
    · exact ⟨i, mem_univ _, by simpa [b, ← hsize i] using card_erase_lt_of_mem hi⟩
  have h := (card_le_card hsub).trans (card_biUnion_le (s := univ) (t := b))
  exact h.trans_lt (by simpa [Nat.mul_comm] using hlt)

private lemma improve {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    {a : Fin k → Finset (Fin n)} (ha : ∀ i, a i ∈ F) (hr : ∀ i, (a i).card = r)
    (hsep : (∀ i j, i ≠ j → ∀ v ∈ a i, v ∈ a j → r*k-1 ≤ v.val)) {i j : Fin k} (hij : i ≠ j) {v : Fin n}
    (hi : v ∈ a i) (hj : v ∈ a j) :
    ∃ b : Fin k → Finset (Fin n), (∀ s, b s ∈ F) ∧ (∀ i j, i ≠ j → ∀ v ∈ b i, v ∈ b j → r*k-1 ≤ v.val) ∧
      ((univ.biUnion a)).card < ((univ.biUnion b)).card := by
  classical
  have hsmall := collision_bound hr hij hi hj
  have hlarge := hsep i j hij v hi hj
  have hnot : ¬Iic v ⊆ (univ.biUnion a) := by
    intro hsub
    have hcount := card_le_card hsub
    rw [Fin.card_Iic] at hcount
    omega
  obtain ⟨u, huv, hu⟩ := Finset.not_subset.1 hnot
  have hv : v ∈ (univ.biUnion a) := mem_support.2 ⟨i, hi⟩
  have huv' : u < v := lt_of_le_of_ne (mem_Iic.1 huv) (fun he => hu (he ▸ hv))
  have hau (s) : u ∉ a s := fun hh => hu (mem_support.2 ⟨s, hh⟩)
  let b := Function.update a i (insert u ((a i).erase v))
  have hback (s x) (hx : x ∈ b s) (hxu : x ≠ u) : x ∈ a s := by
    by_cases he : s = i
    · subst s
      exact (mem_erase.1 (show x ∈ (a i).erase v by simpa [b, hxu] using hx)).2
    · simpa [b, he] using hx
  have only (s) (hx : u ∈ b s) : s = i := by
    by_contra hsi
    exact hau s (by simpa [b, hsi] using hx)
  refine ⟨b, fun s => ?_, ?_, ?_⟩
  · by_cases he : s = i
    · subst s; simpa [b] using hs u v huv' (a i) (ha i) hi (hau i)
    · simpa [b, he] using ha s
  · intro s t hst x hxs hxt
    have hxu : x ≠ u := fun eh => by
      subst x
      exact hst ((only s hxs).trans (only t hxt).symm)
    exact hsep s t hst x (hback s x hxs hxu) (hback t x hxt hxu)
  · have hsub : insert u ((univ.biUnion a)) ⊆ (univ.biUnion b) := by
      intro x hx
      apply mem_support.2
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨i, by simp [b]⟩
      obtain ⟨s, hs'⟩ := mem_support.1 hx
      by_cases hsi : s = i
      · subst s
        by_cases hxv : x = v
        · exact ⟨j, by simpa [b, hij.symm, hxv] using hj⟩
        · exact ⟨i, by simp [b, hxv, hs']⟩
      · exact ⟨s, by simpa [b, hsi] using hs'⟩
    simpa [card_insert_of_notMem hu] using card_le_card hsub

/-- To detect a k-matching in a shifted r-uniform family, it suffices that the
k edges have pairwise disjoint traces on vertices 0 through rk−2. -/
theorem matching_of_separated {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r)
    (a : Fin k → Finset (Fin n)) (ha : ∀ i, a i ∈ F) (hsep : (∀ i j, i ≠ j → ∀ v ∈ a i, v ∈ a j → r*k-1 ≤ v.val)) :
    F.HasHypergraphMatching k := by
  classical
  let U := univ.filter fun b : Fin k → Finset (Fin n) => (∀ i, b i ∈ F) ∧ (∀ i j, i ≠ j → ∀ v ∈ b i, v ∈ b j → r*k-1 ≤ v.val)
  have hau : a ∈ U := mem_filter.2 ⟨mem_univ _, ha, hsep⟩
  obtain ⟨b, hb, hmax⟩ := exists_max_image U (fun b => ((univ.biUnion b)).card) ⟨a, hau⟩
  obtain ⟨hbF,hbSep⟩ := (mem_filter.1 hb).2
  have hdis : Pairwise (fun i j => Disjoint (b i) (b j)) := by
    intro i j hij
    rw [disjoint_left]
    intro x hxi hxj
    obtain ⟨c, hc, hcs, hlt⟩ := improve hs hbF (fun i => hsize (hbF i)) hbSep hij hxi hxj
    exact hlt.not_ge (hmax c (mem_filter.2 ⟨mem_univ _, hc, hcs⟩))
  have hinj : Function.Injective b := by
    intro i j he
    by_contra hij
    have hd : Disjoint (b i) (b j) := hdis hij
    rw [he, disjoint_self] at hd
    have hh := hsize (hbF j)
    simp [show b j = ∅ from hd] at hh
    omega
  refine ⟨univ.image b, ?_, by simp [card_image_of_injective _ hinj], ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    exact hbF i
  · intro s hs' t ht hst
    obtain ⟨i, _, rfl⟩ := mem_image.1 hs'
    obtain ⟨j, _, rfl⟩ := mem_image.1 ht
    exact hdis (fun he => hst (congrArg b he))

private theorem indexed_matching {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hm : F.HasHypergraphMatching k) :
    ∃ a : Fin k → Finset (Fin n), (∀ i, a i ∈ F) ∧ Pairwise (fun i j => Disjoint (a i) (a j)) := by
  obtain ⟨M, hM, hcard, hdis⟩ := hm
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (↑M : Type) = k by simpa using hcard)).symm
  refine ⟨fun i => (e i).val, fun i => hM (e i).prop, fun i j hij => ?_⟩
  exact hdis (e i).prop (e j).prop (fun he => hij (e.injective (Subtype.ext he)))

theorem no_matching_traces {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r) (hm : ¬F.HasHypergraphMatching k)
    (w : Fin n) (hw : w.val = r*k-1) :
    ¬(F.image fun e => e ∩ Iio w).HasHypergraphMatching k := by
  intro ht
  obtain ⟨t, htF, hd⟩ := indexed_matching ht
  have hpre (i) := mem_image.1 (htF i)
  choose a ha hat using hpre
  apply hm (matching_of_separated hs hsize hr a ha ?_)
  intro i j hij v hi hj
  by_contra! hlow
  have hv : v ∈ Iio w := mem_Iio.2 (show v.val < w.val by omega)
  exact disjoint_left.1 (hd hij) (hat i ▸ mem_inter.2 ⟨hi, hv⟩) (hat j ▸ mem_inter.2 ⟨hj, hv⟩)

theorem trace_nonempty {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r) (hm : ¬F.HasHypergraphMatching k)
    (w : Fin n) (hw : w.val = r*k-1) {e : Finset (Fin n)} (he : e ∈ F) :
    (e ∩ Iio w).Nonempty := by
  by_contra h0
  apply hm (matching_of_separated hs hsize hr (fun _ => e) (fun _ => he) ?_)
  intro _ _ _ v hv _
  by_contra! hlow
  exact h0 ⟨v, mem_inter.2 ⟨hv, mem_Iio.2 (show v.val < w.val by omega)⟩⟩

/-- A singleton trace forces the deletion of its vertex to lose a full matching edge. -/
theorem deletion_of_singleton {n r s : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r) (hm : ¬F.HasHypergraphMatching (s+1))
    (w : Fin n) (hw : w.val = r*(s+1)-1) {e : Finset (Fin n)} (he : e ∈ F)
    {u : Fin n} (hu : e ∩ Iio w = {u}) :
    ¬(F.filter fun t => u ∉ t).HasHypergraphMatching s := by
  intro ht
  obtain ⟨a, ha, hd⟩ := indexed_matching ht
  let b : Fin (s+1) → Finset (Fin n) := Fin.cons e a
  have hb : ∀ j, b j ∈ F := Fin.cases he fun j => (mem_filter.1 (ha j)).1
  apply hm (matching_of_separated hs hsize hr b hb ?_)
  have mixed (j : Fin s) {v : Fin n} (hev : v ∈ e) (hjv : v ∈ a j) : r*(s+1)-1 ≤ v.val := by
    by_contra! hlow
    have hv : v ∈ e ∩ Iio w := mem_inter.2 ⟨hev, mem_Iio.2 (show v.val < w.val by omega)⟩
    rw [hu, mem_singleton] at hv
    exact (mem_filter.1 (ha j)).2 (hv ▸ hjv)
  intro i j hij v hi hj
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · exact mixed _ hi hj
  · exact mixed _ hj hi
  · exact (disjoint_left.1 (hd (fun h => hij (congrArg Fin.succ h))) hi hj).elim

/-- Count the possible tails separately for every distinct trace. -/
theorem trace_weight {n r : ℕ} (F : Finset (Finset (Fin n)))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (B : Finset (Fin n)) :
    F.card ≤ ∑ t ∈ F.image (· ∩ B), (n - B.card).choose (r - t.card) := by
  classical
  conv_lhs => rw [card_eq_sum_card_image (· ∩ B) F]
  apply sum_le_sum
  intro t _
  let fiber := F.filter (fun e => e ∩ B = t)
  have hm : ∀ e ∈ fiber, e \ B ∈ Bᶜ.powersetCard (r - t.card) := by
    intro e he
    obtain ⟨heF, het⟩ := mem_filter.1 he
    apply mem_powersetCard.2
    refine ⟨fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, ?_⟩
    have hh := card_sdiff_add_card_inter e B
    rw [het, hsize heF] at hh
    omega
  have hinj : Set.InjOn (fun e => e \ B) (fiber : Set (Finset (Fin n))) := by
    intro e he f hf hef
    have hte := (mem_filter.1 he).2
    have htf := (mem_filter.1 hf).2
    change e \ B = f \ B at hef
    rw [← sdiff_union_inter e B, ← sdiff_union_inter f B, hef, hte, htf]
  calc
    fiber.card = (fiber.image fun e => e \ B).card := (card_image_of_injOn hinj).symm
    _ ≤ (Bᶜ.powersetCard (r - t.card)).card := card_le_card (image_subset_iff.2 hm)
    _ = _ := by simp [card_compl]

theorem link_bound {n r : ℕ} (F : Finset (Finset (Fin n)))
    (hs : (F : Set (Finset (Fin n))).Sized r) (v : Fin n) :
    (F.filter (fun e => v ∈ e)).card ≤ (n-1).choose (r-1) := by
  classical
  let B := (univ : Finset (Fin n)).erase v
  have hu : ∀ e ∈ F.filter (fun e => v ∈ e), e.erase v ∈ B.powersetCard (r-1) := by
    intro e he
    obtain ⟨heF, hv⟩ := mem_filter.1 he
    exact mem_powersetCard.2 ⟨fun x hx => mem_erase.2 ⟨(mem_erase.1 hx).1, mem_univ _⟩,
      (card_erase_of_mem hv).trans (by rw [hs heF])⟩
  have hi : Set.InjOn (fun e : Finset (Fin n) => e.erase v) (↑(F.filter fun e => v ∈ e) : Set _) := by
    intro e he f hf h
    exact (insert_erase (mem_filter.1 he).2).symm.trans
      ((congrArg (insert v) h).trans (insert_erase (mem_filter.1 hf).2))
  have hh := card_le_card_of_injOn (s := F.filter (fun e => v ∈ e))
    (t := B.powersetCard (r-1)) (fun e : Finset (Fin n) => e.erase v) (fun _ he => hu _ he) hi
  simpa [B] using hh

/-- Tracing a shifted family on an initial segment preserves shifts within that segment. -/
private theorem trace_shift {n : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (w : Fin n) {t : Finset (Fin n)} (ht : t ∈ F.image (· ∩ Iio w))
    {i j : Fin n} (hi : i ∈ Iio w) (hij : i < j) (hj : j ∈ t) (hit : i ∉ t) :
    insert i (t.erase j) ∈ F.image (· ∩ Iio w) := by
  obtain ⟨e,he,rfl⟩ := mem_image.1 ht
  have hne : i ∉ e := fun h => hit (mem_inter.2 ⟨h,hi⟩)
  refine mem_image.2 ⟨_, hs i j hij e he (mem_inter.1 hj).1 hne, ?_⟩
  ext x
  by_cases hx : x = i
  · subst x; simp [hi]
  · simp [hx, and_assoc, and_left_comm, and_comm]

/-- Replacing an outside point by an inside point extends any trace of size below r. -/
private theorem trace_extend {n r : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (w : Fin n)
    {t : Finset (Fin n)} (ht : t ∈ F.image (· ∩ Iio w)) (hsmall : t.card < r)
    {i : Fin n} (hi : i ∈ Iio w) (hit : i ∉ t) :
    insert i t ∈ F.image (· ∩ Iio w) := by
  obtain ⟨e,he,rfl⟩ := mem_image.1 ht
  have hne : i ∉ e := fun h => hit (mem_inter.2 ⟨h,hi⟩)
  have hsub : ¬e ⊆ Iio w := fun h => by
    rw [inter_eq_left.2 h, hsize he] at hsmall
    exact hsmall.false
  obtain ⟨j,hj,hjw⟩ := not_subset.1 hsub
  have hij : i < j := (mem_Iio.1 hi).trans_le (le_of_not_gt (fun h => hjw (mem_Iio.2 h)))
  refine mem_image.2 ⟨_, hs i j hij e he hj hne, ?_⟩
  ext x
  by_cases hx : x = i
  · subst x; simp [hi]
  by_cases hxj : x = j
  · subst x; simp [hx, hjw]
  · simp [hx, hxj]




private lemma choose_window_lower (q t d : ℕ) :
    q.choose (d+1) + t * q.choose d ≤ (q+t).choose (d+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ q t, Nat.choose_succ_succ' (q+t) d, Nat.succ_mul t]
    have h := Nat.choose_le_choose d (Nat.le_add_right q t)
    omega

private lemma choose_window_upper (q t d D : ℕ) (h : q+t ≤ D+1) :
    (q+t).choose (d+1) ≤ q.choose (d+1) + t * D.choose d := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : q+t ≤ D := by omega
    have ih' := ih (by omega)
    have hmono := Nat.choose_le_choose d ht
    rw [Nat.add_succ q t, Nat.choose_succ_succ' (q+t) d, Nat.succ_mul t]
    omega

/-- Among subsets of size d, each misses one of d+1 disjoint blocks of t vertices. -/
private lemma choose_cover_blocks (q t e : ℕ) (ht : (e+2)*t ≤ q+t) :
    (q+t).choose (e+1) ≤ (e+2) * q.choose (e+1) := by
  cases hD : q+t with
  | zero => simp
  | succ D =>
    have hw := choose_window_upper q t e D (by omega)
    rw [hD] at hw ht
    have hm := Nat.mul_le_mul_right (D.choose e) ht
    rw [Nat.add_one_mul_choose_eq] at hm
    have hw' := Nat.mul_le_mul_left (e+2) hw
    rw [Nat.mul_add, ← Nat.mul_assoc] at hw'
    have hsplit : (e+2) * (D+1).choose (e+1) =
        (e+1) * (D+1).choose (e+1) + (D+1).choose (e+1) := Nat.succ_mul _ _
    rw [hsplit] at hw'
    rw [Nat.mul_comm ((D+1).choose (e+1)) (e+1)] at hm
    omega

private lemma choose_cone_arithmetic (r n k : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hn : r*k ≤ n) :
    max ((r*(k-1)-1).choose r) ((n-1).choose r - (n-k+1).choose r) +
      (n-1).choose (r-1) ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) := by
  obtain ⟨e,rfl⟩ : ∃ e, r = e+2 := ⟨r-2, by omega⟩
  obtain ⟨s,rfl⟩ : ∃ s, k = s+2 := ⟨k-2, by omega⟩
  have hnpos : 0 < n := by nlinarith
  obtain ⟨D,rfl⟩ : ∃ D, n = D+1 := ⟨n-1, by omega⟩
  let d := e+1
  let q := (e+2)*s + d
  let b := D-s
  have hsD : s+1 ≤ D := by nlinarith
  have hb : b+s = D := by dsimp [b]; omega
  have hrewrite : D+1-(s+2)+1 = b := by dsimp [b]; omega
  have hq : (e+2)*(s+2-1)-1 = q := by
    rw [show s+2-1 = s+1 by omega]
    dsimp [q,d]
    rw [Nat.mul_add]
    omega
  have hbig : (e+2)*(s+2)-1 = q+(e+2) := by
    dsimp [q,d]
    rw [Nat.mul_add]
    omega
  rw [hq, hbig, hrewrite, Nat.add_sub_cancel, show e+2-1 = d from rfl]
  have hbD : b ≤ D := by omega
  have hmon := Nat.choose_le_choose (e+2) hbD
  have hpas := Nat.choose_succ_succ' D d
  change (D+1).choose (e+2) = D.choose d + D.choose (e+2) at hpas
  by_cases hstar : q.choose (e+2) ≤ D.choose (e+2) - b.choose (e+2)
  · rw [max_eq_right hstar]
    apply le_max_of_le_right
    omega
  · rw [max_eq_left (by omega : D.choose (e+2) - b.choose (e+2) ≤ q.choose (e+2))]
    apply le_max_of_le_left
    have hratio : q.choose (e+2) = s * q.choose d := by
      have hx := Nat.choose_succ_right_eq q d
      have hqd : q-d = (e+2)*s := by dsimp [q]; omega
      rw [hqd] at hx
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < e+2)
      calc
        q.choose (e+2) * (e+2) = q.choose d * ((e+2)*s) := hx
        _ = s * q.choose d * (e+2) := by ac_rfl
    have hbq : b ≤ q := by
      by_contra! h
      have hm := Nat.mul_le_mul_left s (Nat.choose_le_choose d h.le)
      have hw := choose_window_lower b s d
      rw [hb] at hw
      change b.choose (e+2) + s * b.choose d ≤ D.choose (e+2) at hw
      omega
    have hlink : D.choose d ≤ (e+2)*q.choose d := by
      by_cases hsmall : D ≤ q
      · have hmono := Nat.choose_le_choose d hsmall
        exact hmono.trans (Nat.le_mul_of_pos_left _ (by omega))
      · have hsub : q+(D-q) = D := by omega
        have hts : D-q ≤ s := by omega
        have hm := Nat.mul_le_mul_left (e+1) hts
        have hqt : (e+2)*(D-q) ≤ q+(D-q) := by
          dsimp [q,d] at hm ⊢
          nlinarith only [hm, Nat.zero_le s, Nat.zero_le e]
        simpa only [hsub] using choose_cover_blocks q (D-q) e hqt
    exact (Nat.add_le_add_left hlink _).trans (choose_window_lower q (e+2) d)


private theorem card_le_extremal {n m r k : ℕ} (B : Finset (Fin n)) (hB : B.card = m)
    (C : Finset (Finset (Fin n))) (hC : C ⊆ B.powersetCard r)
    (hm : ¬ C.HasHypergraphMatching k) : C.card ≤ Erdos1020.f m r k := by
  classical
  let f := (B.orderEmbOfFin hB).toEmbedding
  have hground : univ.map f = B := B.map_orderEmbOfFin_univ hB
  rw [← hground, powersetCard_map] at hC
  obtain ⟨L,hL,rfl⟩ := subset_map_iff.1 hC
  have hLm : ¬ L.HasHypergraphMatching k := by
    rintro ⟨M,hML,hsize,hdis⟩
    apply hm
    refine ⟨M.map (mapEmbedding f).toEmbedding, map_subset_map.mpr hML,
      (card_map _).trans hsize, ?_⟩
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_map.1 ha
    obtain ⟨y,hy,rfl⟩ := mem_map.1 hb
    exact (Finset.disjoint_map _).2 (hdis hx hy fun h => hab (h ▸ rfl))
  rw [card_map]
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply Finset.le_sup (b := L)
  simp only [mem_filter,mem_powerset]
  exact ⟨hL,hLm⟩

private theorem middle_bound (boundary : H1) (trace : H2) (r : ℕ) (hr : 3 ≤ r) :
    ∀ k n : ℕ, 2 ≤ k → r*k ≤ n → n < (2*k-1)*r-k+1 →
    Erdos1020.f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) := by
  classical
  intro k
  induction k with
  | zero => intro n hk; omega
  | succ s ih =>
      intro n hk2 hlow hhigh
      by_cases hs : s = 1
      · subst s
        exact OMA.R_Erdos1020_erdos_1020_R1_H2_R1.case_two r n hr hlow
      have hk : 3 ≤ s+1 := by omega
      unfold Erdos1020.f Hypergraph.extremalNumber
      apply Finset.sup_le
      intro F hF
      simp only [mem_filter, mem_powerset] at hF
      obtain ⟨hFsub, hm⟩ := hF
      have hFs : (F : Set (Finset (Fin n))).Sized r := fun e he =>
        (mem_powersetCard.1 (hFsub he)).2
      obtain ⟨G, hcard, hGs, hGm, hshift⟩ := shifted_model F hFs hm
      rw [← hcard]
      have hr0 : 0 < r := by omega
      have hprod : 0 < r*(s+1) := Nat.mul_pos hr0 (Nat.succ_pos _)
      let w : Fin n := ⟨r*(s+1)-1, by omega⟩
      let B := Iio w
      let T := G.image (· ∩ B)
      by_cases hsing : ∃ e ∈ G, ∃ u : Fin n, e ∩ B = {u}
      · obtain ⟨e, he, u, hu⟩ := hsing
        let C := G.filter fun t => u ∉ t
        have hC : C ⊆ (univ.erase u).powersetCard r := by
          intro t ht
          obtain ⟨htG, htu⟩ := mem_filter.1 ht
          exact mem_powersetCard.2 ⟨fun x hx => mem_erase.2 ⟨fun h => htu (h ▸ hx), mem_univ _⟩, hGs htG⟩
        have hCm := deletion_of_singleton hshift hGs hr0 hGm w rfl he hu
        have hlow' : r*s ≤ n-1 := by rw [Nat.mul_succ] at hlow; omega
        have hs2 : 2 ≤ s := by omega
        have hres : Erdos1020.f (n-1) r s ≤ max ((r*s-1).choose r)
            ((n-1).choose r - ((n-1)-s+1).choose r) := by
          by_cases hm : n-1 < (2*s-1)*r-s+1
          · exact ih _ hs2 hlow' hm
          · by_cases htwo : s = 2
            · subst s
              exact OMA.R_Erdos1020_erdos_1020_R1_H2_R1.case_two r (n-1) hr hlow'
            · exact boundary r (n-1) s hr (by omega) (by omega) (by omega)
        have hcore := (card_le_extremal (univ.erase u) (by simp : (univ.erase u).card = n-1)
          C hC (by simpa [C] using hCm)).trans hres
        have hpass := choose_cone_arithmetic r n (s+1) (by omega) hk hlow
        simp only [Nat.add_sub_cancel] at hpass
        rw [show (n-1)-s+1 = n-(s+1)+1 by omega] at hcore
        have hlink := link_bound G hGs u
        have hsum := G.card_filter_add_card_filter_not (fun t => u ∈ t)
        change _ + C.card = G.card at hsum
        omega
      · have htr (t) (ht : t ∈ T) : t ⊆ B ∧ 2 ≤ t.card ∧ t.card ≤ r := by
          obtain ⟨e, he, rfl⟩ := mem_image.1 ht
          refine ⟨inter_subset_right, ?_, (card_le_card inter_subset_left).trans_eq (hGs he)⟩
          have hnon := (trace_nonempty hshift hGs hr0 hGm w rfl he).card_pos
          have hne : (e ∩ B).card ≠ 1 := fun hh => by
            obtain ⟨u, hu⟩ := card_eq_one.1 hh
            exact hsing ⟨e, he, u, hu⟩
          change 0 < (e ∩ B).card at hnon
          omega
        exact (trace_weight G hGs B).trans (trace r n (s+1) hr hk hlow hhigh B T
          (by simp [B, w]) htr
          (fun _ ht _ _ hi hij hj hit => trace_shift hshift w ht hi hij hj hit)
          (fun _ ht hsmall _ hi hit => trace_extend hshift hGs w ht hsmall hi hit)
          (no_matching_traces hshift hGs hr0 hGm w rfl))

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1.H2 := by
  intro boundary trace r hr n k hk hlow hhigh
  exact middle_bound boundary trace r hr k n (by omega) hlow hhigh


end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2

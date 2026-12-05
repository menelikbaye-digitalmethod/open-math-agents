import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2

open Finset
open scoped Classical

namespace E101Cuts

lemma rank_lt_of_lt {α : Type} (S : Finset α) (h : α → ℝ) {u v : α} (hu : u ∈ S)
    (huv : h u < h v) :
    (S.filter (fun w => h w < h u)).card < (S.filter (fun w => h w < h v)).card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨u, mem_filter.2 ⟨hu, huv⟩, fun hh => lt_irrefl _ (mem_filter.1 hh).2⟩
  · intro w hw; rw [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans huv⟩

lemma rank_surj {α : Type} (S : Finset α) (h : α → ℝ) (hinj : Set.InjOn h ↑S)
    (hS : S.card = 4) (j : ℕ) (hj : j < 4) :
    ∃ a ∈ S, (S.filter (fun w => h w < h a)).card = j := by
  have hmaps : ∀ u ∈ S, (S.filter (fun w => h w < h u)).card ∈ range 4 := by
    intro u hu
    rw [mem_range, ← hS]
    apply card_lt_card
    rw [ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨u, hu, fun hh => lt_irrefl _ (mem_filter.1 hh).2⟩
  have hinjρ : Set.InjOn (fun u => (S.filter (fun w => h w < h u)).card) ↑S := by
    intro u hu v hv huv
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (hinj hu hv e)) with hlt | hlt
    · exact absurd huv (ne_of_lt (rank_lt_of_lt S h hu hlt))
    · exact absurd huv (ne_of_gt (rank_lt_of_lt S h hv hlt))
  have himg : S.image (fun u => (S.filter (fun w => h w < h u)).card) = range 4 := by
    apply eq_of_subset_of_card_le
    · intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.1 hx; exact hmaps u hu
    · rw [card_image_of_injOn hinjρ, hS, card_range]
  have : j ∈ S.image (fun u => (S.filter (fun w => h w < h u)).card) := by
    rw [himg]; exact mem_range.2 hj
  obtain ⟨a, ha, hja⟩ := mem_image.1 this
  exact ⟨a, ha, hja⟩

lemma squeeze {α : Type} (S : Finset α) (h : α → ℝ) {a b : α} (j : ℕ) (ha : a ∈ S)
    (hra : (S.filter (fun w => h w < h a)).card = j)
    (hrb : (S.filter (fun w => h w < h b)).card = j + 1)
    (x : α) (hax : h a < h x) (hxb : h x ≤ h b) :
    (S.filter (fun w => h w < h x)).card = j + 1 := by
  apply le_antisymm
  · rw [← hrb]; apply card_le_card; intro w hw; rw [mem_filter] at hw ⊢
    exact ⟨hw.1, lt_of_lt_of_le hw.2 hxb⟩
  · have hsub : insert a (S.filter (fun w => h w < h a)) ⊆ S.filter (fun w => h w < h x) := by
      intro w hw
      rw [mem_insert] at hw
      rcases hw with rfl | hw
      · exact mem_filter.2 ⟨ha, hax⟩
      · rw [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans hax⟩
    have hnot : a ∉ S.filter (fun w => h w < h a) := fun hh => lt_irrefl _ (mem_filter.1 hh).2
    have := card_le_card hsub
    rw [card_insert_of_notMem hnot, hra] at this
    exact this

lemma pair_bound {α : Type} (U : Finset α) (h : α → ℝ) (k : ℝ) (hk : 0 ≤ k) :
    (((U ×ˢ U).filter (fun p : α × α => h p.1 < h p.2 ∧
      ((U.filter (fun x => h p.1 < h x ∧ h x ≤ h p.2)).card : ℝ) < k)).card : ℝ)
      ≤ U.card * k := by
  have hfib : ∀ a ∈ U, ((U.filter (fun b => h a < h b ∧
      ((U.filter (fun x => h a < h x ∧ h x ≤ h b)).card : ℝ) < k)).card : ℝ) ≤ k := by
    intro a _
    rcases (U.filter (fun b => h a < h b ∧
      ((U.filter (fun x => h a < h x ∧ h x ≤ h b)).card : ℝ) < k)).eq_empty_or_nonempty
      with he | hne
    · rw [he]; simpa using hk
    · obtain ⟨b, hb, hbmax⟩ := exists_max_image _ h hne
      have hbF := (mem_filter.1 hb).2
      have hsub : U.filter (fun b => h a < h b ∧
          ((U.filter (fun x => h a < h x ∧ h x ≤ h b)).card : ℝ) < k)
          ⊆ U.filter (fun x => h a < h x ∧ h x ≤ h b) := by
        intro y hy
        exact mem_filter.2 ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2.1, hbmax y hy⟩
      exact le_trans (by exact_mod_cast card_le_card hsub) hbF.2.le
  have hcard : ((U ×ˢ U).filter (fun p : α × α => h p.1 < h p.2 ∧
      ((U.filter (fun x => h p.1 < h x ∧ h x ≤ h p.2)).card : ℝ) < k)).card
      = ∑ a ∈ U, (U.filter (fun b => h a < h b ∧
      ((U.filter (fun x => h a < h x ∧ h x ≤ h b)).card : ℝ) < k)).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl (fun a _ => ?_)
    rw [card_filter]
  rw [hcard]; push_cast
  calc _ ≤ ∑ a ∈ U, k := sum_le_sum hfib
    _ = U.card * k := by rw [sum_const, nsmul_eq_mul]

lemma bad_bound {α β : Type} (U : Finset α) (C : Finset β) (inc : β → α → Prop) (h : α → ℝ)
    (hinj : Set.InjOn h ↑U) (hC4 : ∀ n ∈ C, (U.filter (inc n)).card = 4)
    (hlin : ∀ n ∈ C, ∀ m ∈ C, ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
        inc n u → inc n v → inc m u → inc m v → n = m)
    (j : ℕ) (hj : j < 3) (k : ℝ) (hk : 0 ≤ k) :
    ((C.filter (fun n => ((U.filter (fun x =>
      (U.filter (fun u => inc n u ∧ h u < h x)).card = j + 1)).card : ℝ) < k)).card : ℝ)
      ≤ U.card * k := by
  refine le_trans ?_ (pair_bound U h k hk)
  have hex : ∀ n ∈ C, ∃ ab : α × α, ab.1 ∈ U.filter (inc n) ∧ ab.2 ∈ U.filter (inc n) ∧
      ((U.filter (inc n)).filter (fun w => h w < h ab.1)).card = j ∧
      ((U.filter (inc n)).filter (fun w => h w < h ab.2)).card = j + 1 := by
    intro n hn
    have hinjS : Set.InjOn h ↑(U.filter (inc n)) :=
      fun x hx y hy e => hinj (mem_filter.1 hx).1 (mem_filter.1 hy).1 e
    obtain ⟨a, ha, hra⟩ := rank_surj _ h hinjS (hC4 n hn) j (by omega)
    obtain ⟨b, hb, hrb⟩ := rank_surj _ h hinjS (hC4 n hn) (j + 1) (by omega)
    exact ⟨(a, b), ha, hb, hra, hrb⟩
  by_cases hα : Nonempty α
  swap
  · have hC : C.filter (fun n => ((U.filter (fun x =>
        (U.filter (fun u => inc n u ∧ h u < h x)).card = j + 1)).card : ℝ) < k) = ∅ := by
      apply eq_empty_of_forall_notMem; intro n hn
      have := hC4 n (mem_filter.1 hn).1
      obtain ⟨x, _⟩ := card_pos.1 (by omega : 0 < (U.filter (inc n)).card)
      exact hα ⟨x⟩
    rw [hC, card_empty, Nat.cast_zero]; positivity
  choose! f hf using hex
  have hlt : ∀ n ∈ C, h (f n).1 < h (f n).2 := by
    intro n hn
    obtain ⟨_, _, hra, hrb⟩ := hf n hn
    by_contra hle
    rw [not_lt] at hle
    have : ((U.filter (inc n)).filter (fun w => h w < h (f n).2)).card ≤
        ((U.filter (inc n)).filter (fun w => h w < h (f n).1)).card := by
      apply card_le_card; intro w hw; rw [mem_filter] at hw ⊢
      exact ⟨hw.1, lt_of_lt_of_le hw.2 hle⟩
    omega
  have := card_le_card_of_injOn (s := C.filter (fun n => ((U.filter (fun x =>
      (U.filter (fun u => inc n u ∧ h u < h x)).card = j + 1)).card : ℝ) < k))
    (t := (U ×ˢ U).filter (fun p : α × α => h p.1 < h p.2 ∧
      ((U.filter (fun x => h p.1 < h x ∧ h x ≤ h p.2)).card : ℝ) < k)) f ?_ ?_
  · exact_mod_cast this
  · intro n hn
    rw [mem_coe, mem_filter] at hn
    obtain ⟨ha, hb, hra, hrb⟩ := hf n hn.1
    rw [mem_coe, mem_filter, mem_product]
    refine ⟨⟨(mem_filter.1 ha).1, (mem_filter.1 hb).1⟩, hlt n hn.1, ?_⟩
    refine lt_of_le_of_lt ?_ hn.2
    have hsub : U.filter (fun x => h (f n).1 < h x ∧ h x ≤ h (f n).2) ⊆
        U.filter (fun x => (U.filter (fun u => inc n u ∧ h u < h x)).card = j + 1) := by
      intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have := squeeze (U.filter (inc n)) h j ha hra hrb x hx.2.1 hx.2.2
      rwa [filter_filter] at this
    exact_mod_cast card_le_card hsub
  · intro n hn m hm hnm
    rw [mem_coe, mem_filter] at hn hm
    obtain ⟨ha, hb, _, _⟩ := hf n hn.1
    obtain ⟨ha', hb', _, _⟩ := hf m hm.1
    rw [hnm] at ha hb
    have hne : (f m).1 ≠ (f m).2 := by
      intro e; have := hlt m hm.1; rw [e] at this; exact lt_irrefl _ this
    exact hlin n hn.1 m hm.1 (f m).1 (mem_filter.1 ha').1 (f m).2 (mem_filter.1 hb').1 hne
      (mem_filter.1 ha).2 (mem_filter.1 hb).2 (mem_filter.1 ha').2 (mem_filter.1 hb').2

lemma lt_of_card {α : Type} (U : Finset α) (p : α → Prop) (h : α → ℝ) (x y : α)
    (hc : (U.filter (fun u => p u ∧ h u < h x)).card < (U.filter (fun u => p u ∧ h u < h y)).card) :
    h x < h y := by
  by_contra hle
  rw [not_lt] at hle
  have : (U.filter (fun u => p u ∧ h u < h y)).card ≤ (U.filter (fun u => p u ∧ h u < h x)).card := by
    apply card_le_card; intro w hw; rw [mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.1, lt_of_lt_of_le hw.2.2 hle⟩
  omega

end E101Cuts

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H3 := by
  intro η hη
  refine ⟨η / 2 * (η / 6) ^ 3, by positivity, 1, ?_⟩
  intro α β U C inc h hM hinj hC4 hlin hCc
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (U.card : ℝ) := ⟨_, rfl⟩
  rw [← hN] at hCc ⊢
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hM
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = η / 6 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨g, hg⟩ : ∃ g : β → ℕ → ℕ, ∀ n j, g n j = (U.filter (fun x =>
      (U.filter (fun u => inc n u ∧ h u < h x)).card = j + 1)).card := ⟨_, fun _ _ => rfl⟩
  have hbad : ∀ j : ℕ, j < 3 → ((C.filter (fun n => (g n j : ℝ) < ε * N)).card : ℝ)
      ≤ N * (ε * N) := by
    intro j hj
    simp only [hg]
    rw [hN]
    exact E101Cuts.bad_bound U C inc h hinj hC4 hlin j hj _ (by rw [← hN]; positivity)
  have hcover : (C.card : ℝ) ≤ ((C.filter (fun n => ε * N ≤ g n 0 ∧ ε * N ≤ g n 1 ∧
      ε * N ≤ g n 2)).card : ℝ) + 3 * (N * (ε * N)) := by
    have hsub : C ⊆ C.filter (fun n => ε * N ≤ g n 0 ∧ ε * N ≤ g n 1 ∧ ε * N ≤ g n 2) ∪
        (C.filter (fun n => (g n 0 : ℝ) < ε * N) ∪ (C.filter (fun n => (g n 1 : ℝ) < ε * N) ∪
          C.filter (fun n => (g n 2 : ℝ) < ε * N))) := by
      intro n hn
      simp only [mem_union, mem_filter]
      by_cases h0 : ε * N ≤ g n 0
      · by_cases h1 : ε * N ≤ g n 1
        · by_cases h2 : ε * N ≤ g n 2
          · exact Or.inl ⟨hn, h0, h1, h2⟩
          · exact Or.inr (Or.inr (Or.inr ⟨hn, lt_of_not_ge h2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hn, lt_of_not_ge h1⟩))
      · exact Or.inr (Or.inl ⟨hn, lt_of_not_ge h0⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (C.filter (fun n => ε * N ≤ g n 0 ∧ ε * N ≤ g n 1 ∧ ε * N ≤ g n 2))
      (C.filter (fun n => (g n 0 : ℝ) < ε * N) ∪ (C.filter (fun n => (g n 1 : ℝ) < ε * N) ∪
          C.filter (fun n => (g n 2 : ℝ) < ε * N)))
    have h3 := card_union_le (C.filter (fun n => (g n 0 : ℝ) < ε * N))
      (C.filter (fun n => (g n 1 : ℝ) < ε * N) ∪ C.filter (fun n => (g n 2 : ℝ) < ε * N))
    have h4 := card_union_le (C.filter (fun n => (g n 1 : ℝ) < ε * N))
      (C.filter (fun n => (g n 2 : ℝ) < ε * N))
    have b0 := hbad 0 (by norm_num)
    have b1 := hbad 1 (by norm_num)
    have b2 := hbad 2 (by norm_num)
    have hsum : (C.card : ℝ) ≤ ((C.filter (fun n => ε * N ≤ g n 0 ∧ ε * N ≤ g n 1 ∧
        ε * N ≤ g n 2)).card : ℝ) + (C.filter (fun n => (g n 0 : ℝ) < ε * N)).card +
        (C.filter (fun n => (g n 1 : ℝ) < ε * N)).card +
        (C.filter (fun n => (g n 2 : ℝ) < ε * N)).card := by
      exact_mod_cast (by omega)
    linarith
  obtain ⟨G, hG⟩ : ∃ G : Finset β,
      G = C.filter (fun n => ε * N ≤ g n 0 ∧ ε * N ≤ g n 1 ∧ ε * N ≤ g n 2) := ⟨_, rfl⟩
  rw [← hG] at hcover
  obtain ⟨good, hgood⟩ : ∃ good : β → (Fin 3 → α) → Prop, ∀ n w, good n w ↔
      ∀ i : Fin 3, (U.filter (fun u => inc n u ∧ h u < h (w i))).card = i.val + 1 :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin 3 → α), W = Fintype.piFinset (fun _ : Fin 3 => U) :=
    ⟨_, rfl⟩
  have hfib : ∀ n, (W.filter (fun w => good n w)).card = g n 0 * g n 1 * g n 2 := by
    intro n
    have : W.filter (fun w => good n w) = Fintype.piFinset (fun i : Fin 3 => U.filter (fun x =>
        (U.filter (fun u => inc n u ∧ h u < h x)).card = i.val + 1)) := by
      ext w
      simp only [hW, mem_filter, Fintype.mem_piFinset, hgood]
      constructor
      · intro hw i; exact ⟨hw.1 i, hw.2 i⟩
      · intro hw; exact ⟨fun i => (hw i).1, fun i => (hw i).2⟩
    rw [this, Fintype.card_piFinset, Fin.prod_univ_three, hg, hg, hg]
    rfl
  have hdc : ∑ w ∈ W, ((C.filter (fun n => good n w)).card : ℝ)
      = ∑ n ∈ C, ((W.filter (fun w => good n w)).card : ℝ) := by
    have : ∑ w ∈ W, (C.filter (fun n => good n w)).card
        = ∑ n ∈ C, (W.filter (fun w => good n w)).card := by
      simp only [card_filter]; exact sum_comm
    exact_mod_cast this
  have hlow : (G.card : ℝ) * (ε * N) ^ 3 ≤ ∑ n ∈ C, ((W.filter (fun w => good n w)).card : ℝ) := by
    calc (G.card : ℝ) * (ε * N) ^ 3 = ∑ n ∈ G, (ε * N) ^ 3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ G, ((W.filter (fun w => good n w)).card : ℝ) := by
          apply sum_le_sum; intro n hn
          rw [hfib n]; push_cast
          rw [hG, mem_filter] at hn
          obtain ⟨_, h0, h1, h2⟩ := hn
          have e0 : 0 ≤ ε * N := by positivity
          calc (ε * N) ^ 3 = (ε * N) * (ε * N) * (ε * N) := by ring
            _ ≤ (g n 0 : ℝ) * g n 1 * g n 2 := by gcongr
      _ ≤ ∑ n ∈ C, ((W.filter (fun w => good n w)).card : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · rw [hG]; exact filter_subset _ _
          · intro _ _ _; positivity
  have hWcard : (W.card : ℝ) = N ^ 3 := by
    rw [hW, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hN]; push_cast; ring
  obtain ⟨u0, hu0⟩ : U.Nonempty := card_pos.1 (by omega)
  have hWne : W.Nonempty := ⟨fun _ => u0, by rw [hW]; exact Fintype.mem_piFinset.2 (fun _ => hu0)⟩
  obtain ⟨w, _, hw⟩ : ∃ w ∈ W, η / 2 * (η / 6) ^ 3 * N ^ 2 ≤
      ((C.filter (fun n => good n w)).card : ℝ) := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hlt := sum_lt_sum_of_nonempty hWne hcon
    rw [sum_const, nsmul_eq_mul, hWcard, hdc] at hlt
    have hGc : η / 2 * N ^ 2 ≤ (G.card : ℝ) := by rw [hε] at hcover; linarith
    have := mul_le_mul_of_nonneg_right hGc (by positivity : 0 ≤ (ε * N) ^ 3)
    rw [hε] at this hlow
    linarith
  have hDpos : 0 < (C.filter (fun n => good n w)).card := by
    have : (0 : ℝ) < ((C.filter (fun n => good n w)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hw
    exact_mod_cast this
  obtain ⟨n0, hn0⟩ := card_pos.1 hDpos
  have hg0 := (hgood n0 w).1 (mem_filter.1 hn0).2
  refine ⟨C.filter (fun n => good n w), fun i => h (w i), filter_subset _ _, hw, ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · show h (w 0) < h (w 1)
      apply E101Cuts.lt_of_card U (inc n0) h
      rw [hg0 0, hg0 1]; decide
    · show h (w 1) < h (w 2)
      apply E101Cuts.lt_of_card U (inc n0) h
      rw [hg0 1, hg0 2]; decide
  · intro n hn i
    exact (hgood n w).1 (mem_filter.1 hn).2 i

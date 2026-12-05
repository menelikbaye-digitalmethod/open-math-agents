import OMAStatements.S_mo_395349
import Mathlib

open OMA.S_mo_395349

open MeasureTheory Set Filter Topology

namespace HV18x

/-- A closed set with empty interior and positive measure inside any open interval. -/
lemma fat {c d : ℝ} (h : c < d) :
    ∃ K : Set ℝ, IsClosed K ∧ interior K = ∅ ∧ K ⊆ Ioo c d ∧ 0 < volume K := by
  obtain ⟨U, hQU, hUo, hUm⟩ := Set.exists_isOpen_lt_of_lt (μ := volume)
    (range ((↑) : ℚ → ℝ)) (ENNReal.ofReal ((d - c) / 2)) (by
      rw [(countable_range _).measure_zero]; exact ENNReal.ofReal_pos.2 (by linarith))
  refine ⟨Icc (c + (d - c) / 4) (d - (d - c) / 4) \ U, isClosed_Icc.sdiff hUo, ?_, ?_, ?_⟩
  · rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨y, hy⟩
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior ⟨y, hy⟩
    exact (interior_subset hq).2 (hQU ⟨q, rfl⟩)
  · intro y hy
    exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  · have h1 := le_measure_sdiff (μ := volume) (s₁ := Icc (c + (d - c) / 4) (d - (d - c) / 4))
      (s₂ := U)
    rw [Real.volume_Icc] at h1
    have e : d - (d - c) / 4 - (c + (d - c) / 4) = (d - c) / 2 := by ring
    rw [e] at h1
    exact lt_of_lt_of_le (tsub_pos_of_lt hUm) h1

lemma step0 {C : Set ℝ} (hC : IsClosed C) (hCi : interior C = ∅) {p q : ℝ} (hpq : p < q) :
    ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ interior A = ∅ ∧ interior B = ∅ ∧
      A ⊆ Ioo p q ∧ B ⊆ Ioo p q ∧ Disjoint A C ∧ Disjoint B C ∧ Disjoint A B ∧
      0 < volume A ∧ 0 < volume B := by
  have hne : (Ioo p q \ C).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hn
    have h2 : Ioo p q ⊆ interior C := interior_maximal hn isOpen_Ioo
    rw [hCi] at h2
    exact (nonempty_Ioo.2 hpq).ne_empty (subset_empty_iff.1 h2)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hC) x hx
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := fat (show x - ε < x by linarith)
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := fat (show x < x + ε by linarith)
  have hsub : ∀ y, x - ε < y → y < x + ε → y ∈ Ioo p q \ C := fun y h1 h2 =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  refine ⟨A, B, hA1, hB1, hA2, hB2,
    fun y hy => (hsub y (hA3 hy).1 (by linarith [(hA3 hy).2])).1,
    fun y hy => (hsub y (by linarith [(hB3 hy).1]) (hB3 hy).2).1, ?_, ?_, ?_, hA4, hB4⟩
  · rw [Set.disjoint_left]; intro y hy; exact (hsub y (hA3 hy).1 (by linarith [(hA3 hy).2])).2
  · rw [Set.disjoint_left]; intro y hy; exact (hsub y (by linarith [(hB3 hy).1]) (hB3 hy).2).2
  · rw [Set.disjoint_left]; intro y hy hy'; linarith [(hA3 hy).2, (hB3 hy').1]

lemma step (C : Set ℝ) (p q : ℝ) :
    ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ interior A = ∅ ∧ interior B = ∅ ∧
      A ⊆ Ioo p q ∧ B ⊆ Ioo p q ∧ Disjoint A C ∧ Disjoint B C ∧ Disjoint A B ∧
      ((IsClosed C ∧ interior C = ∅ ∧ p < q) → 0 < volume A ∧ 0 < volume B) := by
  by_cases h : IsClosed C ∧ interior C = ∅ ∧ p < q
  · obtain ⟨A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := step0 h.1 h.2.1 h.2.2
    exact ⟨A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun _ => ⟨h10, h11⟩⟩
  · refine ⟨∅, ∅, isClosed_empty, isClosed_empty, interior_empty, interior_empty,
      empty_subset _, empty_subset _, Set.empty_disjoint _, Set.empty_disjoint _,
      Set.empty_disjoint _, fun h' => absurd h' h⟩

noncomputable def ivl : ℕ → ℚ × ℚ := (exists_surjective_nat (ℚ × ℚ)).choose

lemma ivl_surj : Function.Surjective ivl := (exists_surjective_nat (ℚ × ℚ)).choose_spec

noncomputable def lo (n : ℕ) : ℝ := max 0 ((ivl n).1 : ℝ)
noncomputable def hi (n : ℕ) : ℝ := min 1 ((ivl n).2 : ℝ)

noncomputable def sA (C : Set ℝ) (n : ℕ) : Set ℝ := (step C (lo n) (hi n)).choose
noncomputable def sB (C : Set ℝ) (n : ℕ) : Set ℝ := (step C (lo n) (hi n)).choose_spec.choose

lemma sspec (C : Set ℝ) (n : ℕ) :
    IsClosed (sA C n) ∧ IsClosed (sB C n) ∧ interior (sA C n) = ∅ ∧ interior (sB C n) = ∅ ∧
      sA C n ⊆ Ioo (lo n) (hi n) ∧ sB C n ⊆ Ioo (lo n) (hi n) ∧ Disjoint (sA C n) C ∧
      Disjoint (sB C n) C ∧ Disjoint (sA C n) (sB C n) ∧
      ((IsClosed C ∧ interior C = ∅ ∧ lo n < hi n) → 0 < volume (sA C n) ∧ 0 < volume (sB C n)) :=
  (step C (lo n) (hi n)).choose_spec.choose_spec

noncomputable def CC : ℕ → Set ℝ
  | 0 => ∅
  | n + 1 => CC n ∪ sA (CC n) n ∪ sB (CC n) n

noncomputable def AA (n : ℕ) : Set ℝ := sA (CC n) n
noncomputable def BB (n : ℕ) : Set ℝ := sB (CC n) n

lemma CC_good : ∀ n, IsClosed (CC n) ∧ interior (CC n) = ∅
  | 0 => ⟨isClosed_empty, interior_empty⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := CC_good n
    obtain ⟨s1, s2, s3, s4, -⟩ := sspec (CC n) n
    refine ⟨(h1.union s1).union s2, ?_⟩
    show interior (CC n ∪ sA (CC n) n ∪ sB (CC n) n) = ∅
    rw [interior_union_isClosed_of_interior_empty (h1.union s1) s4,
      interior_union_isClosed_of_interior_empty h1 s3, h2]

lemma CC_mono : Monotone CC := by
  refine monotone_nat_of_le_succ fun n => ?_
  show CC n ⊆ CC n ∪ sA (CC n) n ∪ sB (CC n) n
  exact subset_union_left.trans subset_union_left

lemma AA_sub (n : ℕ) : AA n ⊆ CC (n + 1) := fun _ hx => Or.inl (Or.inr hx)
lemma BB_sub (n : ℕ) : BB n ⊆ CC (n + 1) := fun _ hx => Or.inr hx

lemma AB_disj (n m : ℕ) : Disjoint (AA n) (BB m) := by
  rcases lt_trichotomy n m with h | h | h
  · exact ((sspec (CC m) m).2.2.2.2.2.2.2.1.symm).mono_left
      ((AA_sub n).trans (CC_mono (by omega)))
  · subst h; exact (sspec (CC n) n).2.2.2.2.2.2.2.2.1
  · exact ((sspec (CC n) n).2.2.2.2.2.2.1).mono_right
      ((BB_sub m).trans (CC_mono (by omega)))

lemma AA_unit (n : ℕ) : AA n ⊆ Ioo 0 1 := fun x hx => by
  have h := (sspec (CC n) n).2.2.2.2.1 hx
  exact ⟨lt_of_le_of_lt (le_max_left _ _) h.1, lt_of_lt_of_le h.2 (min_le_left _ _)⟩

lemma AA_closed (n : ℕ) : IsClosed (AA n) := (sspec (CC n) n).1

lemma pos (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n, AA n ⊆ Ioo a b ∧ BB n ⊆ Ioo a b ∧ 0 < volume (AA n) ∧ 0 < volume (BB n) := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hr2
  obtain ⟨n, hn⟩ := ivl_surj (r, s)
  have hlo : lo n = r := by unfold lo; rw [hn]; exact max_eq_right (by linarith)
  have hhi : hi n = s := by unfold hi; rw [hn]; exact min_eq_right (by linarith)
  obtain ⟨-, -, -, -, h5, h6, -, -, -, h10⟩ := sspec (CC n) n
  have hI : Ioo (lo n) (hi n) ⊆ Ioo a b := by
    rw [hlo, hhi]; exact Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨n, h5.trans hI, h6.trans hI, h10 ⟨(CC_good n).1, (CC_good n).2, ?_⟩⟩
  rw [hlo, hhi]; exact hs1

end HV18x

namespace HV18x

lemma BB_near (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m, ∃ y ∈ BB m, y ∈ Icc (0:ℝ) 1 ∧ dist y x < δ := by
  have hab : max 0 (x - δ) < min 1 (x + δ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]; refine ⟨⟨by norm_num, ?_⟩, ?_, ?_⟩ <;> linarith [hx.1, hx.2]
  obtain ⟨m, -, hB, -, hv⟩ := pos _ _ (le_max_left _ _) hab (min_le_left _ _)
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hv.ne'
  have h := hB hy
  refine ⟨m, y, hy, ⟨le_trans (le_max_left _ _) h.1.le, le_trans h.2.le (min_le_left _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [lt_of_le_of_lt (le_max_right _ _) h.1, lt_of_lt_of_le h.2 (min_le_right _ _)]

lemma sep (n : ℕ) : ∃ t, t ⊆ AA n ∧ t.Countable ∧ AA n ⊆ closure t :=
  (TopologicalSpace.IsSeparable.of_separableSpace (AA n)).exists_countable_dense_subset

noncomputable def DD (n : ℕ) : Set ℝ := (sep n).choose

lemma DD_sub (n : ℕ) : DD n ⊆ AA n := (sep n).choose_spec.1
lemma DD_cnt (n : ℕ) : (DD n).Countable := (sep n).choose_spec.2.1
lemma DD_dense (n : ℕ) : AA n ⊆ closure (DD n) := (sep n).choose_spec.2.2

noncomputable def ff : ℝ → ℝ :=
  (⋃ n, DD n).indicator fun y => 1 / ((sInf {n | y ∈ DD n} : ℕ) + 1 : ℝ)

lemma ff_off {y : ℝ} (h : y ∉ ⋃ n, DD n) : ff y = 0 := indicator_of_notMem h _

lemma ff_nonneg (y : ℝ) : 0 ≤ ff y := by
  unfold ff; apply indicator_nonneg; intro _ _; positivity

lemma ff_ge {y : ℝ} {n : ℕ} (h : y ∈ DD n) : 1 / ((n : ℝ) + 1) ≤ ff y := by
  have hm : y ∈ ⋃ n, DD n := mem_iUnion.2 ⟨n, h⟩
  unfold ff; rw [indicator_of_mem hm]
  have : sInf {n | y ∈ DD n} ≤ n := Nat.sInf_le h
  apply one_div_le_one_div_of_le (by positivity)
  have : ((sInf {n | y ∈ DD n} : ℕ) : ℝ) ≤ n := by exact_mod_cast this
  linarith

lemma ff_small {y : ℝ} {N : ℕ} (h : ∀ k ≤ N, y ∉ AA k) : ff y ≤ 1 / ((N : ℝ) + 2) := by
  by_cases hm : y ∈ ⋃ n, DD n
  · unfold ff; rw [indicator_of_mem hm]
    obtain ⟨n, hn⟩ := mem_iUnion.1 hm
    have hmem : sInf {n | y ∈ DD n} ∈ {n | y ∈ DD n} := Nat.sInf_mem ⟨n, hn⟩
    have hgt : N < sInf {n | y ∈ DD n} := by
      by_contra hc; exact h _ (by omega) (DD_sub _ hmem)
    apply one_div_le_one_div_of_le (by positivity)
    have : ((N : ℕ) : ℝ) + 1 ≤ ((sInf {n | y ∈ DD n} : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith
  · rw [ff_off hm]; positivity

lemma ff_ae : (fun _ => (0:ℝ)) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] ff := by
  have hc : (⋃ n, DD n).Countable := countable_iUnion DD_cnt
  have h0 : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ ⋃ n, DD n :=
    measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero _)
  exact ae_restrict_of_ae (h0.mono fun y hy => (ff_off hy).symm)

lemma ff_cont {x : ℝ} (hx : ∀ k, x ∉ AA k) : ContinuousWithinAt ff (Icc 0 1) x := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hF : IsClosed (⋃ k ∈ Finset.range (N + 1), AA k) :=
    isClosed_biUnion_finset fun k _ => AA_closed k
  have hxF : x ∈ (⋃ k ∈ Finset.range (N + 1), AA k)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]; exact fun k _ => hx k
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl x hxF
  refine ⟨δ, hδ, fun {y} _ hy => ?_⟩
  have hy' : ∀ k ≤ N, y ∉ AA k := by
    intro k hk hyk
    have := hball (Metric.mem_ball.2 hy)
    simp only [mem_compl_iff, mem_iUnion, not_exists] at this
    exact this k (Finset.mem_range.2 (by omega)) hyk
  have hx0 : ff x = 0 := ff_off (by
    simp only [mem_iUnion, not_exists]; exact fun k hk => hx k (DD_sub k hk))
  rw [hx0, Real.dist_eq, sub_zero, abs_of_nonneg (ff_nonneg y)]
  have h1 := ff_small hy'
  have h2 : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

lemma ff_disc {x : ℝ} {n : ℕ} (hx : x ∈ AA n) : ¬ ContinuousWithinAt ff (Icc 0 1) x := by
  intro hc
  rw [Metric.continuousWithinAt_iff] at hc
  have hxI : x ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (AA_unit n hx)
  by_cases hm : x ∈ ⋃ n, DD n
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    have hpos : 0 < ff x := lt_of_lt_of_le (by positivity) (ff_ge hk)
    obtain ⟨δ, hδ, h⟩ := hc (ff x) hpos
    obtain ⟨m, y, hyB, hyI, hyd⟩ := BB_near x hxI δ hδ
    have hy0 : ff y = 0 := ff_off (by
      simp only [mem_iUnion, not_exists]
      exact fun j hj => Set.disjoint_left.1 (AB_disj j m) (DD_sub j hj) hyB)
    have := h hyI hyd
    rw [hy0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at this
    exact lt_irrefl _ this
  · have hx0 : ff x = 0 := ff_off hm
    obtain ⟨δ, hδ, h⟩ := hc (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨y, hyD, hyd⟩ := Metric.mem_closure_iff.1 (DD_dense n hx) δ hδ
    have hyI : y ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (AA_unit n (DD_sub n hyD))
    have := h hyI (by rw [dist_comm]; exact hyd)
    rw [hx0, Real.dist_eq, sub_zero, abs_of_nonneg (ff_nonneg y)] at this
    exact absurd (ff_ge hyD) (not_le.2 this)

end HV18x

open HV18x in
theorem OMA.solution : type_of% @OMA.S_mo_395349.main := by
  refine ⟨ff, (aemeasurable_const (b := (0:ℝ))).congr ff_ae, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      by_cases hc : ContinuousWithinAt ff (Icc 0 1) x
      · exact Or.inr ⟨hx, hc⟩
      · exact Or.inl ⟨hx, hc, fun _ => 0, aemeasurable_const, ff_ae, continuousWithinAt_const⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  · intro a b ha hab hb
    obtain ⟨n, hA, hB, hvA, hvB⟩ := pos a b ha hab hb
    constructor
    · refine lt_of_lt_of_le hvA (measure_mono fun x hx => ⟨hA hx, ?_⟩)
      exact ⟨Ioo_subset_Icc_self (AA_unit n hx), ff_disc hx,
        fun _ => 0, aemeasurable_const, ff_ae, continuousWithinAt_const⟩
    · refine lt_of_lt_of_le hvB (measure_mono fun x hx => ⟨hB hx, ?_⟩)
      have hxn : ∀ k, x ∉ AA k := fun k hk => Set.disjoint_left.1 (AB_disj k n) hk hx
      have h := hB hx
      exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ff_cont hxn⟩

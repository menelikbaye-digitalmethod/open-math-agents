import OMAStatements.S_mo_472443

open OMA.S_mo_472443 Finset

private lemma splitWeight {G : Type*} [DecidableEq G] (R A U : Finset G) (x : G)
    (hx : x ∉ U) (w : ℝ) :
    (if R ⊆ A ∧ A ⊆ R ∪ U then w else 0) +
      (if x ∈ A ∧ R ⊆ A.erase x ∧ A.erase x ⊆ R ∪ U then w else 0) =
    (if R ⊆ A ∧ A ⊆ R ∪ insert x U then w else 0) := by
  split_ifs <;> simp_all only [Finset.subset_iff,mem_union,mem_erase,mem_insert,add_zero,zero_add] <;> grind

private lemma stage {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Finset G}
    {k : ℕ} (w : Sample S k → ℝ) (l : List G) (hl : l.Nodup) (A : Finset G) :
    sweep (histogram w) l A =
      ∑ p, if visited p ⊆ A ∧ A ⊆ visited p ∪ l.toFinset then w p else 0 := by
  induction l generalizing A with
  | nil =>
    simp only [sweep,histogram,List.toFinset_nil,union_empty,← Finset.Subset.antisymm_iff]
  | cons x l ih =>
    obtain ⟨hx,hl'⟩ := List.nodup_cons.mp hl
    rw [sweep, ih hl' A]
    have h2 : (if x ∈ A then sweep (histogram w) l (A.erase x) else 0) =
        ∑ p, if x ∈ A ∧ visited p ⊆ A.erase x ∧ A.erase x ⊆ visited p ∪ l.toFinset
          then w p else 0 := by
      by_cases ha : x ∈ A
      · simp only [ha,if_true,true_and,ih hl']
      · simp only [ha,if_false,false_and,sum_const_zero]
    rw [h2,← sum_add_distrib,List.toFinset_cons]
    exact sum_congr rfl fun p _ => splitWeight _ _ _ _ (by simpa) _

private lemma total {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Finset G}
    {k : ℕ} (w : Sample S k → ℝ) (B : Finset G) :
    hit w B * Fintype.card G + score w B = ∑ p, w p := by
  classical
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hit, div_mul_cancel₀ _ hcard,score,stage _ _ (nodup_toList _)]
  have hu (R : Finset G) : R ∪ univ = univ := by ext; simp
  simp only [toList_toFinset, hu, subset_univ, and_true, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : Disjoint (visited p) B <;> simp [h,Finset.subset_compl_iff_disjoint_right]

theorem OMA.solution : type_of% @OMA.S_mo_472443.main := by
  classical
  intro G instG instF instD S _ k N hN w _ _
  let masks := (univ : Finset G).powersetCard N
  have hm : masks.Nonempty := powersetCard_nonempty.mpr (by simpa using hN)
  have hv := hm.image (score w)
  let v := (masks.image (score w)).min' hv
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have eqbest : best w N = masks.filter (fun B => score w B = v) := by unfold best; change (if h : (masks.image (score w)).Nonempty then _ else _) = _; rw [dif_pos hv]
  obtain ⟨B₀,hB₀,he⟩ := mem_image.mp ((masks.image (score w)).min'_mem hv)
  have low {B : Finset G} (hb : B ∈ masks) : v ≤ score w B :=
    min'_le _ _ (mem_image_of_mem _ hb)
  have cmp (B T : Finset G) : hit w T ≤ hit w B ↔ score w B ≤ score w T := by
    have h1 := total w B
    have h2 := total w T
    constructor
    · intro h; nlinarith [mul_nonneg (sub_nonneg.mpr h) hc.le]
    · intro h; by_contra! hh; nlinarith [mul_pos (sub_pos.mpr hh) hc]
  rw [eqbest]
  refine ⟨⟨B₀,mem_filter.mpr ⟨hB₀,he⟩⟩,?_⟩
  intro B
  constructor
  · intro hb
    obtain ⟨hb,hs⟩ := mem_filter.mp hb
    refine ⟨(mem_powersetCard.mp hb).2, fun T hT => (cmp B T).mpr ?_⟩
    rw [hs]; exact low (mem_powersetCard.mpr ⟨subset_univ _,hT⟩)
  · rintro ⟨hb,opt⟩
    have hbm : B ∈ masks := mem_powersetCard.mpr ⟨subset_univ _,hb⟩
    exact mem_filter.mpr ⟨hbm,le_antisymm ((cmp B B₀).mp (opt _ (mem_powersetCard.mp hB₀).2) |>.trans he.le) (low hbm)⟩

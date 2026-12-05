import OMAStatements.S_mo_134660

namespace MO134660

open OMA.S_mo_134660
open CategoryTheory TopologicalSpace Opposite Limits
open scoped Classical

private def x0 : unitIntervalTop := ⟨0, by norm_num⟩

private noncomputable def seq (n : ℕ) : unitIntervalTop :=
  ⟨1 / ((n : ℝ) + 1), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private lemma seq_pos (n : ℕ) : (0 : ℝ) < (seq n).1 := by
  dsimp [seq]
  positivity

private lemma seq_ne_x0 (n : ℕ) : seq n ≠ x0 := by
  intro h
  have := congrArg Subtype.val h
  dsimp [seq, x0] at this
  exact (div_pos one_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne' this

private lemma seq_strictAnti : StrictAnti (fun n => (seq n).1) := by
  intro a b hab
  dsimp [seq]
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 1)

private lemma seq_ne_of_ne {a b : ℕ} (h : a ≠ b) : (seq a).1 ≠ (seq b).1 := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (seq_strictAnti hlt).ne'
  · exact absurd rfl h
  · exact (seq_strictAnti hgt).ne

private def Y : Set unitIntervalTop := {x0} ∪ Set.range seq

private lemma x0_mem_Y : x0 ∈ Y := Or.inl rfl

private lemma seq_mem_Y (n : ℕ) : seq n ∈ Y := Or.inr ⟨n, rfl⟩

private abbrev YDom (U : Opens unitIntervalTop) : Type :=
  {y : Y // y.1 ∈ (U : Set unitIntervalTop)}

private noncomputable abbrev ℱObj (U : Opens unitIntervalTop) : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (LocallyConstant (YDom U) ℚ)

private noncomputable def restrictHom {U V : Opens unitIntervalTop} (h : V ≤ U) :
    ℱObj U ⟶ ℱObj V :=
  ModuleCat.ofHom
    { toFun := fun f =>
        f.comap ⟨fun y => ⟨y.1, h y.2⟩, continuous_subtype_val.subtype_mk _⟩
      map_add' := fun f g => by ext y; rfl
      map_smul' := fun c f => by ext y; rfl }

private noncomputable abbrev ℱPresheaf :
    TopCat.Presheaf (ModuleCat.{0} ℚ) unitIntervalTop where
  obj U := ℱObj U.unop
  map {U V} i := restrictHom i.unop.le
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun f => by ext y; rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun f => by ext y; rfl)

private lemma ℱPresheaf_isSheaf : ℱPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcpt
  have hcompat : ∀ (i j : ι) (y : Y) (hi : y.1 ∈ (U i : Set unitIntervalTop))
      (hj : y.1 ∈ (U j : Set unitIntervalTop)),
      sf i ⟨y, hi⟩ = sf j ⟨y, hj⟩ := by
    intro i j y hi hj
    exact congrArg (fun (f : LocallyConstant (YDom (U i ⊓ U j)) ℚ) =>
      f ⟨y, ⟨hi, hj⟩⟩) (hcpt i j)
  have hmem : ∀ y : YDom (iSup U), ∃ i : ι, y.1.1 ∈ (U i : Set unitIntervalTop) :=
    fun y => Opens.mem_iSup.mp y.2
  let gFun : YDom (iSup U) → ℚ := fun y => sf (hmem y).choose ⟨y.1, (hmem y).choose_spec⟩
  have hgFun_eq : ∀ (y : YDom (iSup U)) (i : ι) (hi : y.1.1 ∈ (U i : Set unitIntervalTop)),
      gFun y = sf i ⟨y.1, hi⟩ :=
    fun y i hi => hcompat (hmem y).choose i y.1 (hmem y).choose_spec hi
  have hgFun_lc : IsLocallyConstant gFun := by
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    let i := (hmem y).choose
    have hi : y.1.1 ∈ (U i : Set unitIntervalTop) := (hmem y).choose_spec
    obtain ⟨W0, hW0_open, hyW0, hW0_const⟩ :=
      (IsLocallyConstant.iff_exists_open (sf i)).mp (sf i).isLocallyConstant ⟨y.1, hi⟩
    rw [isOpen_induced_iff] at hW0_open
    obtain ⟨V0, hV0_open, hV0_eq⟩ := hW0_open
    refine ⟨{y' : YDom (iSup U) | y'.1.1 ∈ (U i : Set unitIntervalTop) ∧ y'.1 ∈ V0},
      ?_, ?_, ?_⟩
    · refine IsOpen.inter ?_ (hV0_open.preimage continuous_subtype_val)
      exact (U i).isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)
    · refine ⟨hi, ?_⟩
      change ⟨y.1, hi⟩ ∈ (Subtype.val ⁻¹' V0 : Set (YDom (U i)))
      rw [hV0_eq]
      exact hyW0
    · intro y' ⟨hy'i, hy'V0⟩
      rw [hgFun_eq y' i hy'i, hgFun_eq y i hi]
      refine hW0_const ⟨y'.1, hy'i⟩ ?_
      rw [← hV0_eq]
      exact hy'V0
  let g : ℱObj (iSup U) := ⟨gFun, hgFun_lc⟩
  refine ⟨g, fun i => ?_, fun g' hg' => ?_⟩
  · ext y
    exact hgFun_eq ⟨y.1, (Opens.leSupr U i).le y.2⟩ i y.2
  · ext y
    obtain ⟨i, hi⟩ := hmem y
    have h1 := congrArg (fun (f : ℱObj (U i)) => f ⟨y.1, hi⟩) (hg' i)
    dsimp [ℱPresheaf, restrictHom] at h1
    rw [h1]
    exact (hgFun_eq y i hi).symm

private noncomputable abbrev ℱ : TopCat.Sheaf (ModuleCat.{0} ℚ) unitIntervalTop :=
  ⟨ℱPresheaf, ℱPresheaf_isSheaf⟩

private lemma isOpen_singleton_seq (n : ℕ) : IsOpen ({⟨seq n, seq_mem_Y n⟩} : Set Y) := by
  have h1 : IsOpen ({x : unitIntervalTop | 1 / ((n : ℝ) + 2) < x.1 ∧
      (n = 0 ∨ x.1 < 1 / (n : ℝ))} : Set unitIntervalTop) := by
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, zero_add, true_or, and_true]
      exact isOpen_lt continuous_const continuous_subtype_val
    · simp only [hn, false_or]
      exact (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
  rw [isOpen_induced_iff]
  refine ⟨{x : unitIntervalTop | 1 / ((n : ℝ) + 2) < x.1 ∧
      (n = 0 ∨ x.1 < 1 / (n : ℝ))}, h1, ?_⟩
  ext ⟨y, hy⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
  constructor
  · rintro ⟨hlt1, hlt2⟩
    rcases hy with hy0 | ⟨k, rfl⟩
    · exfalso
      have hx : y = x0 := hy0
      subst hx
      dsimp [x0] at hlt1
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    · have hk_le : k ≤ n := by
        by_contra hgt
        have hkn : n + 1 ≤ k := Nat.lt_of_not_ge hgt
        have hle : (seq k).1 ≤ 1 / ((n : ℝ) + 2) := by
          dsimp [seq]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkn 1)
        linarith
      rcases hlt2 with rfl | hlt2'
      · have hk0 : k = 0 := by omega
        subst hk0; rfl
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by
          subst h; dsimp [seq] at hlt2'; simp at hlt2'
          exact absurd hlt2' (not_lt.mpr (by positivity))
        have hlt_k : n ≤ k := by
          by_contra hlt_n
          have hkn : k + 1 ≤ n := Nat.lt_of_not_ge hlt_n
          have hge : 1 / (n : ℝ) ≤ (seq k).1 := by
            dsimp [seq]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hkn)
          linarith
        have hkn : k = n := by omega
        subst hkn; rfl
  · rintro rfl
    refine ⟨?_, ?_⟩
    · dsimp [seq]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    · by_cases hn : n = 0
      · exact Or.inl hn
      · refine Or.inr ?_
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        dsimp [seq]
        exact one_div_lt_one_div_of_lt hn_pos (by linarith)

private lemma isLocallyConstant_ind (n : ℕ) :
    IsLocallyConstant (fun y : Y => if y = ⟨seq n, seq_mem_Y n⟩ then (1 : ℚ) else 0) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  by_cases hy : y = ⟨seq n, seq_mem_Y n⟩
  · refine ⟨{⟨seq n, seq_mem_Y n⟩}, isOpen_singleton_seq n, hy, fun y' hy' => ?_⟩
    rw [Set.mem_singleton_iff.mp hy', hy]
  · refine ⟨({⟨seq n, seq_mem_Y n⟩} : Set Y)ᶜ, isClosed_singleton.isOpen_compl, hy,
      fun y' hy' => ?_⟩
    rw [if_neg hy, if_neg (mt Set.mem_singleton_iff.mpr hy')]

private noncomputable def ind (n : ℕ) : LocallyConstant Y ℚ :=
  ⟨fun y => if y = ⟨seq n, seq_mem_Y n⟩ then 1 else 0, isLocallyConstant_ind n⟩

private noncomputable def constOne : LocallyConstant Y ℚ :=
  LocallyConstant.const Y 1

private noncomputable def toGlobal (g : LocallyConstant Y ℚ) : ℱ.obj.obj (op ⊤) :=
  g.comap ⟨fun y => y.1, continuous_subtype_val⟩

private lemma locallyConstant_sum_apply {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → LocallyConstant α ℚ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => simp [hx, ih]

private lemma exists_nat_one_div_lt_pos {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ 1 / (N : ℝ) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, Nat.le_add_left 1 N, ?_⟩
  simpa using hN

private lemma ℱ_soft : IsSoftSheaf ℱ := by
  intro Z hZ U hZU s
  by_cases hx0 : x0 ∈ Z
  · have hx0U : x0 ∈ (U : Set unitIntervalTop) := hZU hx0
    have hopenU : IsOpen {y : YDom U | s y = s ⟨⟨x0, x0_mem_Y⟩, hx0U⟩} :=
      s.isLocallyConstant.isOpen_fiber _
    rw [isOpen_induced_iff] at hopenU
    obtain ⟨V0, hV0_open, hV0_eq⟩ := hopenU
    rw [isOpen_induced_iff] at hV0_open
    obtain ⟨W0, hW0_open, hW0_eq⟩ := hV0_open
    have hx0W0 : x0 ∈ W0 := by
      have hmem : (⟨⟨x0, x0_mem_Y⟩, hx0U⟩ : YDom U) ∈
          {y : YDom U | s y = s ⟨⟨x0, x0_mem_Y⟩, hx0U⟩} := rfl
      rw [← hV0_eq] at hmem
      change (⟨x0, x0_mem_Y⟩ : Y) ∈ V0 at hmem
      rw [← hW0_eq] at hmem
      exact hmem
    have hWU_open : IsOpen ((U : Set unitIntervalTop) ∩ W0) := U.isOpen.inter hW0_open
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hWU_open x0 ⟨hx0U, hx0W0⟩
    obtain ⟨N, hN1, hNlt⟩ := exists_nat_one_div_lt_pos hδ_pos
    let c : ℚ := s ⟨⟨x0, x0_mem_Y⟩, hx0U⟩
    let finN := (Finset.range N).filter (fun k => seq k ∈ (U : Set unitIntervalTop))
    let g : LocallyConstant Y ℚ :=
      c • constOne +
        ∑ k ∈ finN, (if hk : seq k ∈ (U : Set unitIntervalTop) then
          s ⟨⟨seq k, seq_mem_Y k⟩, hk⟩ - c else 0) • ind k
    refine ⟨toGlobal g, U, hZU, le_rfl, ?_⟩
    ext y
    dsimp [ℱ, ℱPresheaf, restrictHom, toGlobal]
    have hg_eval : ∀ z : Y, g z =
        c + ∑ k ∈ finN, (if hk : seq k ∈ (U : Set unitIntervalTop) then
          s ⟨⟨seq k, seq_mem_Y k⟩, hk⟩ - c else 0) *
            (if z = ⟨seq k, seq_mem_Y k⟩ then 1 else 0) := by
      intro z
      simp only [g, LocallyConstant.coe_add, LocallyConstant.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, constOne, LocallyConstant.coe_const, Function.const_apply,
        mul_one]
      congr 1
      rw [locallyConstant_sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : seq k ∈ (U : Set unitIntervalTop) <;>
        by_cases hzk : z = ⟨seq k, seq_mem_Y k⟩ <;> simp [ind, hk, hzk]
    change g y.1 = s y
    rw [hg_eval y.1]
    rcases y.1.2 with hy0 | ⟨k0, hk0⟩
    · have hyx0 : y.1 = ⟨x0, x0_mem_Y⟩ := Subtype.ext hy0
      have hsum0 : ∑ k ∈ finN, (if hk : seq k ∈ (U : Set unitIntervalTop) then
            s ⟨⟨seq k, seq_mem_Y k⟩, hk⟩ - c else 0) *
            (if y.1 = ⟨seq k, seq_mem_Y k⟩ then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : y.1 ≠ ⟨seq k, seq_mem_Y k⟩ := by
          rw [hyx0]
          intro heq
          exact (seq_ne_x0 k) (congrArg Subtype.val heq).symm
        simp [hne]
      rw [hsum0, add_zero]
      have hy_eq : y = ⟨⟨x0, x0_mem_Y⟩, hx0U⟩ := Subtype.ext hyx0
      rw [hy_eq]
    · have hyseq : y.1 = ⟨seq k0, seq_mem_Y k0⟩ := Subtype.ext hk0.symm
      by_cases hk0N : k0 < N
      · have hk0_fin : k0 ∈ finN := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk0N, hk0.symm ▸ y.2⟩
        rw [Finset.sum_eq_single k0]
        · have hyU : seq k0 ∈ (U : Set unitIntervalTop) := hk0.symm ▸ y.2
          rw [dif_pos hyU, if_pos hyseq, mul_one]
          have hyeq : y = ⟨⟨seq k0, seq_mem_Y k0⟩, hyU⟩ := Subtype.ext hyseq
          rw [hyeq]
          ring
        · intro k _ hk_ne
          have hne : y.1 ≠ ⟨seq k, seq_mem_Y k⟩ := by
            rw [hyseq]
            intro heq
            exact seq_ne_of_ne hk_ne.symm (congrArg (fun z : Y => z.1.1) heq)
          simp [hne]
        · intro hnot
          exact absurd hk0_fin hnot
      · have hsum0 : ∑ k ∈ finN, (if hk : seq k ∈ (U : Set unitIntervalTop) then
              s ⟨⟨seq k, seq_mem_Y k⟩, hk⟩ - c else 0) *
              (if y.1 = ⟨seq k, seq_mem_Y k⟩ then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have hne : y.1 ≠ ⟨seq k, seq_mem_Y k⟩ := by
            rw [hyseq]
            intro heq
            exact seq_ne_of_ne (by omega : k0 ≠ k) (congrArg (fun z : Y => z.1.1) heq)
          simp [hne]
        rw [hsum0, add_zero]
        have hdist : dist y.1.1 x0 < δ := by
          have hk0_ge : N ≤ k0 := Nat.le_of_not_lt hk0N
          have hle : (seq k0).1 < δ := by
            have h1 : (seq k0).1 ≤ 1 / (N : ℝ) := by
              dsimp [seq]
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hN1) (by exact_mod_cast by omega)
            exact h1.trans_lt hNlt
          have hval : y.1.1.1 = (seq k0).1 := by
            have := congrArg (fun z : Y => z.1.1) hyseq
            exact this
          change |y.1.1.1 - x0.1| < δ
          rw [hval]
          dsimp [x0]
          rw [sub_zero, abs_of_pos (seq_pos k0)]
          exact hle
        have hyW0 : y.1.1 ∈ W0 := (hδ_ball hdist).2
        have hyV0 : y.1 ∈ V0 := by rw [← hW0_eq]; exact hyW0
        have hyS : y ∈ {y : YDom U | s y = s ⟨⟨x0, x0_mem_Y⟩, hx0U⟩} := by
          rw [← hV0_eq]; exact hyV0
        exact hyS.symm
  · have hx0Zc : x0 ∈ Zᶜ := hx0
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hZ.isOpen_compl x0 hx0Zc
    obtain ⟨N, hN1, hNlt⟩ := exists_nat_one_div_lt_pos hδ_pos
    let Vopen : Opens unitIntervalTop :=
      ⟨{x : unitIntervalTop | 1 / (N : ℝ) < x.1},
        isOpen_lt continuous_const continuous_subtype_val⟩
    let V : Opens unitIntervalTop := U ⊓ Vopen
    have hZV : Z ⊆ (V : Set unitIntervalTop) := by
      intro z hz
      refine ⟨hZU hz, ?_⟩
      change 1 / (N : ℝ) < z.1
      by_contra hle
      push Not at hle
      have hdist : dist z x0 < δ := by
        change |z.1 - x0.1| < δ
        dsimp [x0]
        rw [sub_zero, abs_of_nonneg z.2.1]
        exact hle.trans_lt hNlt
      exact (hδ_ball hdist) hz
    let finN := (Finset.range N).filter (fun k => seq k ∈ (V : Set unitIntervalTop))
    let g : LocallyConstant Y ℚ :=
      ∑ k ∈ finN, (if hk : seq k ∈ (V : Set unitIntervalTop) then
        s ⟨⟨seq k, seq_mem_Y k⟩, hk.1⟩ else 0) • ind k
    refine ⟨toGlobal g, V, hZV, inf_le_left, ?_⟩
    ext y
    dsimp [ℱ, ℱPresheaf, restrictHom, toGlobal]
    have hg_eval : ∀ z : Y, g z =
        ∑ k ∈ finN, (if hk : seq k ∈ (V : Set unitIntervalTop) then
          s ⟨⟨seq k, seq_mem_Y k⟩, hk.1⟩ else 0) *
            (if z = ⟨seq k, seq_mem_Y k⟩ then 1 else 0) := by
      intro z
      rw [locallyConstant_sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : seq k ∈ (V : Set unitIntervalTop) <;>
        by_cases hzk : z = ⟨seq k, seq_mem_Y k⟩ <;> simp [ind, hk, hzk]
    change g y.1 = s ⟨y.1, y.2.1⟩
    rw [hg_eval y.1]
    have hyV : 1 / (N : ℝ) < y.1.1.1 := y.2.2
    rcases y.1.2 with hy0 | ⟨k0, hk0⟩
    · exfalso
      have := congrArg Subtype.val hy0
      dsimp [x0] at this
      linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
    · have hyseq : y.1 = ⟨seq k0, seq_mem_Y k0⟩ := Subtype.ext hk0.symm
      have hk0N : k0 < N := by
        by_contra hge
        have hle : (seq k0).1 ≤ 1 / (N : ℝ) := by
          dsimp [seq]
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hN1)
            (by exact_mod_cast (by omega : N ≤ k0 + 1))
        have hval : y.1.1.1 = (seq k0).1 := congrArg (fun z : Y => z.1.1) hyseq
        linarith
      have hk0_fin : k0 ∈ finN := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hk0N, hk0.symm ▸ y.2⟩
      rw [Finset.sum_eq_single k0]
      · have hyV' : seq k0 ∈ (V : Set unitIntervalTop) := hk0.symm ▸ y.2
        rw [dif_pos hyV', if_pos hyseq, mul_one]
        congr 1
        exact (Subtype.ext hyseq).symm
      · intro k _ hk_ne
        have hne : y.1 ≠ ⟨seq k, seq_mem_Y k⟩ := by
          rw [hyseq]
          intro heq
          exact seq_ne_of_ne hk_ne.symm (congrArg (fun z : Y => z.1.1) heq)
        simp [hne]
      · intro hnot
        exact absurd hk0_fin hnot

private lemma ℱ_countable_dim :
    ∃ S : Set (ℱ.obj.obj (op ⊤)), S.Countable ∧ Submodule.span ℚ S = ⊤ := by
  let topToY : LocallyConstant Y ℚ →ₗ[ℚ] ℱ.obj.obj (op ⊤) :=
    { toFun := fun f => f.comap ⟨fun y => y.1, continuous_subtype_val⟩
      map_add' := fun _ _ => by ext y; rfl
      map_smul' := fun _ _ => by ext y; rfl }
  let S : Set (ℱ.obj.obj (op ⊤)) := {topToY constOne} ∪ Set.range (fun n : ℕ => topToY (ind n))
  refine ⟨S, (Set.countable_singleton _).union (Set.countable_range _), ?_⟩
  rw [eq_top_iff]
  intro f _
  have hx0_top : x0 ∈ (⊤ : Opens unitIntervalTop) := trivial
  have hopen : IsOpen {y : YDom ⊤ | f y = f ⟨⟨x0, x0_mem_Y⟩, hx0_top⟩} :=
    f.isLocallyConstant.isOpen_fiber _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨V0, hV0_open, hV0_eq⟩ := hopen
  rw [isOpen_induced_iff] at hV0_open
  obtain ⟨W0, hW0_open, hW0_eq⟩ := hV0_open
  have hx0W0 : x0 ∈ W0 := by
    have hmem : (⟨⟨x0, x0_mem_Y⟩, hx0_top⟩ : YDom ⊤) ∈
        {y : YDom ⊤ | f y = f ⟨⟨x0, x0_mem_Y⟩, hx0_top⟩} := rfl
    rw [← hV0_eq] at hmem
    change (⟨x0, x0_mem_Y⟩ : Y) ∈ V0 at hmem
    rw [← hW0_eq] at hmem
    exact hmem
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hW0_open x0 hx0W0
  obtain ⟨N, hN1, hNlt⟩ := exists_nat_one_div_lt_pos hδ_pos
  let c : ℚ := f ⟨⟨x0, x0_mem_Y⟩, hx0_top⟩
  have hf_eq : f = c • topToY constOne +
      ∑ k ∈ Finset.range N, (f ⟨⟨seq k, seq_mem_Y k⟩, trivial⟩ - c) • topToY (ind k) := by
    ext y
    have hrhs : (c • topToY constOne +
        ∑ k ∈ Finset.range N, (f ⟨⟨seq k, seq_mem_Y k⟩, trivial⟩ - c) • topToY (ind k)) y =
        c + ∑ k ∈ Finset.range N, (f ⟨⟨seq k, seq_mem_Y k⟩, trivial⟩ - c) *
          (if y.1 = ⟨seq k, seq_mem_Y k⟩ then 1 else 0) := by
      change (c • topToY constOne) y +
        (∑ k ∈ Finset.range N, (f ⟨⟨seq k, seq_mem_Y k⟩, trivial⟩ - c) • topToY (ind k)) y = _
      congr 1
      · simp [topToY, constOne]
      · rw [locallyConstant_sum_apply]
        simp [topToY, ind]
    rw [hrhs]
    rcases y.1.2 with hy0 | ⟨k0, hk0⟩
    · have hyx0 : y.1 = ⟨x0, x0_mem_Y⟩ := Subtype.ext hy0
      have hsum0 : ∑ k ∈ Finset.range N, (f ⟨⟨seq k, seq_mem_Y k⟩, trivial⟩ - c) *
            (if y.1 = ⟨seq k, seq_mem_Y k⟩ then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : y.1 ≠ ⟨seq k, seq_mem_Y k⟩ := by
          rw [hyx0]
          intro heq
          exact (seq_ne_x0 k) (congrArg Subtype.val heq).symm
        simp [hne]
      rw [hsum0, add_zero]
      exact congrArg f (Subtype.ext hyx0)
    · have hyseq : y.1 = ⟨seq k0, seq_mem_Y k0⟩ := Subtype.ext hk0.symm
      by_cases hk0N : k0 < N
      · rw [Finset.sum_eq_single k0]
        · rw [if_pos hyseq, mul_one]
          have hyeq : y = ⟨⟨seq k0, seq_mem_Y k0⟩, trivial⟩ := Subtype.ext hyseq
          rw [hyeq]
          ring
        · intro k _ hk_ne
          have hne : y.1 ≠ ⟨seq k, seq_mem_Y k⟩ := by
            rw [hyseq]
            intro heq
            exact seq_ne_of_ne hk_ne.symm (congrArg (fun z : Y => z.1.1) heq)
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hk0N) hnot
      · have hsum0 : ∑ k ∈ Finset.range N, (f ⟨⟨seq k, seq_mem_Y k⟩, trivial⟩ - c) *
              (if y.1 = ⟨seq k, seq_mem_Y k⟩ then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp hk
          have hne : y.1 ≠ ⟨seq k, seq_mem_Y k⟩ := by
            rw [hyseq]
            intro heq
            exact seq_ne_of_ne (by omega : k0 ≠ k) (congrArg (fun z : Y => z.1.1) heq)
          simp [hne]
        rw [hsum0, add_zero]
        have hdist : dist y.1.1 x0 < δ := by
          have hk0_ge : N ≤ k0 := Nat.le_of_not_lt hk0N
          have hle : (seq k0).1 < δ := by
            have h1 : (seq k0).1 ≤ 1 / (N : ℝ) := by
              dsimp [seq]
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hN1) (by exact_mod_cast by omega)
            exact h1.trans_lt hNlt
          have hval : y.1.1.1 = (seq k0).1 := congrArg (fun z : Y => z.1.1) hyseq
          change |y.1.1.1 - x0.1| < δ
          rw [hval]
          dsimp [x0]
          rw [sub_zero, abs_of_pos (seq_pos k0)]
          exact hle
        have hyW0 : y.1.1 ∈ W0 := hδ_ball hdist
        have hyV0 : y.1 ∈ V0 := by rw [← hW0_eq]; exact hyW0
        have hmem : y ∈ Subtype.val ⁻¹' V0 := hyV0
        rw [hV0_eq] at hmem
        exact hmem
  rw [hf_eq]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ => ?_)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, rfl⟩))

private lemma subsingleton_of_isTerminal {T : ModuleCat.{0} ℚ} (hT : IsTerminal T) :
    Subsingleton T := by
  have hid0 : 𝟙 T = (0 : T ⟶ T) := hT.hom_ext (𝟙 T) 0
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx := ConcreteCategory.congr_hom hid0 x
  simpa using hx

private lemma germ_constOne_ne_zero :
    (TopCat.Presheaf.germ ℱ.obj ⊤ x0 trivial)
      (constOne.comap ⟨fun y => y.1, continuous_subtype_val⟩) ≠ 0 := by
  let evCocone : Cocone ((OpenNhds.inclusion x0).op ⋙ ℱ.obj) :=
    { pt := ModuleCat.of ℚ ℚ
      ι :=
        { app := fun U => ModuleCat.ofHom
            { toFun := fun f => (f : LocallyConstant (YDom U.unop.1) ℚ) ⟨⟨x0, x0_mem_Y⟩, U.unop.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          naturality := fun U V inc => by
            apply ModuleCat.hom_ext
            ext f
            rfl } }
  let ev : (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x0).obj ℱ.obj ⟶ ModuleCat.of ℚ ℚ :=
    colimit.desc _ evCocone
  intro h0
  have hev := congrArg (fun z => ev z) h0
  have hdesc : ev (TopCat.Presheaf.germ ℱ.obj ⊤ x0 trivial
      (constOne.comap ⟨fun y => y.1, continuous_subtype_val⟩)) = 1 := by
    have h1 := ConcreteCategory.congr_hom (colimit.ι_desc evCocone (op ⟨⊤, trivial⟩))
      (constOne.comap ⟨fun y => y.1, continuous_subtype_val⟩)
    exact h1
  have hz0 : (ConcreteCategory.hom ev) 0 = 0 := map_zero (ConcreteCategory.hom ev)
  exact one_ne_zero (hdesc.symm.trans (hev.trans hz0))

private lemma ℱ_not_skyscraper :
    ¬ ∃ (ι : Type) (p : ι → unitIntervalTop) (V : ι → ModuleCat.{0} ℚ),
      Nonempty (ℱ ≅ ∐ fun i => skyscraperSheaf (p i) (V i)) := by
  rintro ⟨ι, p, V, ⟨iso⟩⟩
  let L := TopCat.Sheaf.forget (ModuleCat.{0} ℚ) unitIntervalTop ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x0
  let F : Discrete ι ⥤ TopCat.Sheaf (ModuleCat.{0} ℚ) unitIntervalTop :=
    Discrete.functor fun i => skyscraperSheaf (p i) (V i)
  let hc : IsColimit (L.mapCocone (colimit.cocone F)) :=
    Limits.isColimitOfPreserves L (colimit.isColimit F)
  have hmap_ne : L.map iso.inv ≠ 0 := by
    intro h0
    let s0 := (TopCat.Presheaf.germ ℱ.obj ⊤ x0 trivial)
      (constOne.comap ⟨fun y => y.1, continuous_subtype_val⟩)
    have hcomp : (L.map iso.hom ≫ L.map iso.inv) s0 = s0 := by
      rw [← L.map_comp, iso.hom_inv_id, L.map_id]
      rfl
    rw [h0] at hcomp
    have hs0 : (0 : L.obj ℱ) = s0 := hcomp
    exact germ_constOne_ne_zero hs0.symm
  have hex_i : ∃ i0 : ι, L.map (Sigma.ι (fun i => skyscraperSheaf (p i) (V i)) i0 ≫ iso.inv) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hmap_ne
    refine hc.hom_ext fun ⟨i⟩ => ?_
    have h1 := hall i
    rw [L.map_comp] at h1
    exact h1.trans (Limits.comp_zero).symm
  rcases hex_i with ⟨i0, hi0⟩
  have hpi0 : p i0 = x0 := by
    by_contra hne
    have hns : ¬ p i0 ⤳ x0 := by
      rw [specializes_iff_eq]
      exact hne
    have hterm : IsTerminal ((skyscraperPresheaf (p i0) (V i0)).stalk x0) :=
      skyscraperPresheafStalkOfNotSpecializesIsTerminal (p i0) (V i0) hns
    have : Subsingleton (L.obj (skyscraperSheaf (p i0) (V i0))) :=
      subsingleton_of_isTerminal hterm
    apply hi0
    apply ModuleCat.hom_ext
    ext w
    rw [Subsingleton.elim w 0, map_zero, map_zero]
  let ψ : skyscraperSheaf (p i0) (V i0) ⟶ ℱ :=
    Sigma.ι (fun i => skyscraperSheaf (p i) (V i)) i0 ≫ iso.inv
  have hex_U : ∃ (U : Opens unitIntervalTop) (hxU : x0 ∈ U)
      (w : (skyscraperSheaf (p i0) (V i0)).obj.obj (op U)),
      TopCat.Presheaf.germ ℱ.obj U x0 hxU (ψ.hom.app (op U) w) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hi0
    refine TopCat.Presheaf.stalk_hom_ext _ fun U hxU => ?_
    apply ModuleCat.hom_ext
    ext w
    have h2 : TopCat.Presheaf.germ (skyscraperSheaf (p i0) (V i0)).obj U x0 hxU ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x0).map ψ.hom =
        ψ.hom.app (op U) ≫ TopCat.Presheaf.germ ℱ.obj U x0 hxU :=
      TopCat.Presheaf.stalkFunctor_map_germ U x0 hxU ψ.hom
    have h3 := ConcreteCategory.congr_hom h2 w
    change (ConcreteCategory.hom
      (TopCat.Presheaf.germ (skyscraperSheaf (p i0) (V i0)).obj U x0 hxU ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x0).map ψ.hom)) w = 0
    rw [h3]
    exact hall U hxU w
  rcases hex_U with ⟨U, hxU, w, hgerm_ne⟩
  let σ : LocallyConstant (YDom U) ℚ := ψ.hom.app (op U) w
  let U0 : Opens unitIntervalTop :=
    ⟨{x : unitIntervalTop | (0 : ℝ) < x.1}, isOpen_lt continuous_const continuous_subtype_val⟩
  have hx0_nmem : p i0 ∉ (U ⊓ U0 : Opens unitIntervalTop) := by
    rw [hpi0]
    intro hmem
    have hgt : (0 : ℝ) < x0.1 := hmem.2
    dsimp [x0] at hgt
    linarith
  have hterm0 : IsTerminal ((skyscraperSheaf (p i0) (V i0)).obj.obj (op (U ⊓ U0))) :=
    isTerminalSkyscraperSheafObjObjOfNotMem hx0_nmem
  have : Subsingleton ((skyscraperSheaf (p i0) (V i0)).obj.obj (op (U ⊓ U0))) :=
    subsingleton_of_isTerminal hterm0
  have hres0 : ℱ.obj.map (homOfLE (inf_le_left : U ⊓ U0 ≤ U)).op σ = 0 := by
    have hnat := ConcreteCategory.congr_hom (ψ.hom.naturality (homOfLE (inf_le_left : U ⊓ U0 ≤ U)).op) w
    dsimp [σ] at hnat ⊢
    rw [← hnat]
    have hw0 : ((skyscraperSheaf (p i0) (V i0)).obj.map (homOfLE (inf_le_left : U ⊓ U0 ≤ U)).op) w = 0 :=
      Subsingleton.elim _ 0
    rw [hw0, map_zero]
  have hσ_pos : ∀ (n : ℕ) (hn : seq n ∈ (U : Set unitIntervalTop)),
      σ ⟨⟨seq n, seq_mem_Y n⟩, hn⟩ = 0 := by
    intro n hn
    have hnU0 : seq n ∈ (U ⊓ U0 : Opens unitIntervalTop) := ⟨hn, seq_pos n⟩
    have h1 := congrArg (fun (f : LocallyConstant (YDom (U ⊓ U0)) ℚ) => f ⟨⟨seq n, seq_mem_Y n⟩, hnU0⟩) hres0
    exact h1
  have hopen_σ : IsOpen {y : YDom U | σ y = σ ⟨⟨x0, x0_mem_Y⟩, hxU⟩} :=
    σ.isLocallyConstant.isOpen_fiber _
  rw [isOpen_induced_iff] at hopen_σ
  obtain ⟨V0, hV0_open, hV0_eq⟩ := hopen_σ
  rw [isOpen_induced_iff] at hV0_open
  obtain ⟨W0, hW0_open, hW0_eq⟩ := hV0_open
  have hx0W0 : x0 ∈ W0 := by
    have hmem : (⟨⟨x0, x0_mem_Y⟩, hxU⟩ : YDom U) ∈
        {y : YDom U | σ y = σ ⟨⟨x0, x0_mem_Y⟩, hxU⟩} := rfl
    rw [← hV0_eq] at hmem
    change (⟨x0, x0_mem_Y⟩ : Y) ∈ V0 at hmem
    rw [← hW0_eq] at hmem
    exact hmem
  have hWU_open : IsOpen ((U : Set unitIntervalTop) ∩ W0) := U.isOpen.inter hW0_open
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hWU_open x0 ⟨hxU, hx0W0⟩
  obtain ⟨N, hN1, hNlt⟩ := exists_nat_one_div_lt_pos hδ_pos
  have hN_dist : dist (seq N) x0 < δ := by
    change |(seq N).1 - x0.1| < δ
    dsimp [seq, x0]
    rw [sub_zero, abs_of_pos (by positivity)]
    have hle : 1 / ((N : ℝ) + 1) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hN1) (by linarith)
    exact hle.trans_lt hNlt
  have hNU : seq N ∈ (U : Set unitIntervalTop) := (hδ_ball hN_dist).1
  have hNW0 : seq N ∈ W0 := (hδ_ball hN_dist).2
  have hNV0 : (⟨seq N, seq_mem_Y N⟩ : Y) ∈ V0 := by rw [← hW0_eq]; exact hNW0
  have hNσ : σ ⟨⟨seq N, seq_mem_Y N⟩, hNU⟩ = σ ⟨⟨x0, x0_mem_Y⟩, hxU⟩ := by
    have hmem : (⟨⟨seq N, seq_mem_Y N⟩, hNU⟩ : YDom U) ∈ Subtype.val ⁻¹' V0 := hNV0
    rw [hV0_eq] at hmem
    exact hmem
  have hσ_x0 : σ ⟨⟨x0, x0_mem_Y⟩, hxU⟩ = 0 := hNσ.symm.trans (hσ_pos N hNU)
  let Vnb : Opens unitIntervalTop := U ⊓ ⟨W0, hW0_open⟩
  have hxVnb : x0 ∈ Vnb := ⟨hxU, hx0W0⟩
  have hσ_Vnb : ℱ.obj.map (homOfLE (inf_le_left : Vnb ≤ U)).op σ = 0 := by
    dsimp [ℱ, ℱPresheaf, restrictHom]
    apply LocallyConstant.ext
    intro y
    have hyW0 : y.1.1 ∈ W0 := y.2.2
    have hyV0 : y.1 ∈ V0 := by rw [← hW0_eq]; exact hyW0
    have hy_eq : σ ⟨y.1, y.2.1⟩ = σ ⟨⟨x0, x0_mem_Y⟩, hxU⟩ := by
      have hmem : (⟨y.1, y.2.1⟩ : YDom U) ∈ Subtype.val ⁻¹' V0 := hyV0
      rw [hV0_eq] at hmem
      exact hmem
    exact hy_eq.trans hσ_x0
  apply hgerm_ne
  have hgerm_eq : TopCat.Presheaf.germ ℱ.obj U x0 hxU σ =
      TopCat.Presheaf.germ ℱ.obj Vnb x0 hxVnb (ℱ.obj.map (homOfLE (inf_le_left : Vnb ≤ U)).op σ) := by
    have hnat := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res ℱ.obj (homOfLE (inf_le_left : Vnb ≤ U)) x0 hxVnb) σ
    exact hnat.symm
  rw [hgerm_eq, hσ_Vnb, map_zero]

theorem main_proof : type_of% @OMA.S_mo_134660.main :=
  ⟨ℱ, ℱ_soft, ℱ_countable_dim, ℱ_not_skyscraper⟩

end MO134660

theorem OMA.solution : type_of% @OMA.S_mo_134660.main := MO134660.main_proof

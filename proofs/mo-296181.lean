import OMAStatements.S_mo_296181

open Cardinal

namespace OMA.S_mo_296181.Proof

private lemma sum_fin4_eq (x : Fin 4 → ℝ) :
    ∑ i : Fin 4, (![1, 1, -1, -1] : Fin 4 → ℝ) i * x i = x 0 + x 1 - x 2 - x 3 := by
  simp [Fin.sum_univ_four]
  ring

private lemma forward (hch : aleph.{0} 1 < (2 : Cardinal.{0}) ^ aleph0.{0}) :
    AlephZeroRegular 4 ![1, 1, -1, -1] := by
  intro c
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let ι := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  have hι_gt : aleph.{0} 1 < #ι := by
    by_contra hle
    push Not at hle
    have hcard_eq : #ℝ = #(ι →₀ ℚ) := Cardinal.mk_congr B.repr.toEquiv
    have hfinsupp : #(ι →₀ ℚ) ≤ aleph.{0} 1 := by
      cases isEmpty_or_nonempty ι with
      | inl h =>
        exact le_trans (Cardinal.mk_le_aleph0_iff.mpr inferInstance) (aleph0_le_aleph 1)
      | inr h =>
        rw [Cardinal.mk_finsupp_of_infinite' ι ℚ, Cardinal.mk_denumerable ℚ]
        exact max_le hle (aleph0_le_aleph 1)
    have hle1 : (2 : Cardinal.{0}) ^ aleph0.{0} ≤ aleph.{0} 1 := by
      rw [Cardinal.two_power_aleph0, ← Cardinal.mk_real, hcard_eq]
      exact hfinsupp
    exact not_lt_of_ge hle1 hch
  have hle_ι : aleph.{0} 1 ≤ #ι := le_of_lt hι_gt
  have h_emb : Nonempty ((aleph.{0} 1).out ↪ ι) := by
    rw [← Cardinal.le_def, Cardinal.mk_out]
    exact hle_ι
  obtain ⟨emb⟩ := h_emb
  let C : Set ι := Set.range emb
  have hC_card : #C = aleph.{0} 1 := by
    rw [Cardinal.mk_range_eq emb emb.injective, Cardinal.mk_out]
  let A : Set ι := Cᶜ
  have hA_gt : aleph.{0} 1 < #A := by
    by_contra hle
    push Not at hle
    have hsum : #A + #C = #ι := by
      have h := Cardinal.mk_sum_compl C
      rw [add_comm] at h
      exact h
    have hbound : #ι ≤ aleph.{0} 1 := by
      rw [← hsum, hC_card]
      calc #A + aleph.{0} 1 ≤ aleph.{0} 1 + aleph.{0} 1 := add_le_add hle le_rfl
        _ = aleph.{0} 1 := Cardinal.add_eq_self (aleph0_le_aleph 1)
    exact not_lt_of_ge hbound hι_gt
  have h_pair : ∀ a : A, ∃ b₁ b₂ : C, b₁ ≠ b₂ ∧ c (B a.1 + B b₁.1) = c (B a.1 + B b₂.1) := by
    intro a
    have hnotinj : ¬ Function.Injective (fun b : C => c (B a.1 + B b.1)) := by
      intro hinj
      have hle := Cardinal.mk_le_of_injective hinj
      rw [hC_card, Cardinal.mk_nat] at hle
      exact not_lt_of_ge hle aleph0_lt_aleph_one
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨b₁, b₂, heq, hne⟩ := hnotinj
    exact ⟨b₁, b₂, hne, heq⟩
  choose b₁ b₂ hb_ne hb_eq using h_pair
  let F : A → ℕ × C × C := fun a => (c (B a.1 + B (b₁ a).1), b₁ a, b₂ a)
  have hF_notinj : ¬ Function.Injective F := by
    intro hinj
    have hle := Cardinal.mk_le_of_injective hinj
    have hcod : #(ℕ × C × C) = aleph.{0} 1 := by
      rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_nat, hC_card]
      simp only [Cardinal.lift_id]
      rw [Cardinal.mul_eq_self (aleph0_le_aleph 1),
          Cardinal.mul_eq_right (aleph0_le_aleph 1) (le_of_lt aleph0_lt_aleph_one)
            Cardinal.aleph0_ne_zero]
    rw [hcod] at hle
    exact not_lt_of_ge hle hA_gt
  rw [Function.Injective] at hF_notinj
  push Not at hF_notinj
  obtain ⟨a₁, a₂, hFeq, ha_ne⟩ := hF_notinj
  have hcol_eq : c (B a₁.1 + B (b₁ a₁).1) = c (B a₂.1 + B (b₁ a₂).1) := congrArg Prod.fst hFeq
  have hb1_eq : b₁ a₁ = b₁ a₂ := congrArg (fun p => p.2.1) hFeq
  have hb2_eq : b₂ a₁ = b₂ a₂ := congrArg (fun p => p.2.2) hFeq
  let u₁ : ι := a₁.1
  let u₂ : ι := a₂.1
  let v₁ : ι := (b₁ a₁).1
  let v₂ : ι := (b₂ a₁).1
  have hu_ne : u₁ ≠ u₂ := fun h => ha_ne (Subtype.ext h)
  have hv_ne : v₁ ≠ v₂ := fun h => hb_ne a₁ (Subtype.ext h)
  have huv11 : u₁ ≠ v₁ := fun h => a₁.2 (by rw [show a₁.1 = (b₁ a₁).1 from h]; exact (b₁ a₁).2)
  have huv12 : u₁ ≠ v₂ := fun h => a₁.2 (by rw [show a₁.1 = (b₂ a₁).1 from h]; exact (b₂ a₁).2)
  have huv21 : u₂ ≠ v₁ := fun h => a₂.2 (by rw [show a₂.1 = (b₁ a₁).1 from h]; exact (b₁ a₁).2)
  have huv22 : u₂ ≠ v₂ := fun h => a₂.2 (by rw [show a₂.1 = (b₂ a₁).1 from h]; exact (b₂ a₁).2)
  let x : Fin 4 → ℝ := ![B u₁ + B v₁, B u₂ + B v₂, B u₁ + B v₂, B u₂ + B v₁]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i j hij
    have hdiag1 : B u₁ + B v₁ ≠ B u₂ + B v₂ := by
      intro h
      have h0 := congrArg (fun r => B.repr r u₁) h
      simp [B.repr_self, huv11.symm, hu_ne.symm, huv12.symm] at h0
    have hdiag2 : B u₁ + B v₂ ≠ B u₂ + B v₁ := by
      intro h
      have h0 := congrArg (fun r => B.repr r u₁) h
      simp [B.repr_self, huv12.symm, hu_ne.symm, huv11.symm] at h0
    have hB_inj : Function.Injective B := B.injective
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
    · exact absurd hij hdiag1
    · exact absurd (hB_inj hij) hv_ne
    · exact absurd (hB_inj hij) hu_ne
    · exact absurd hij.symm hdiag1
    · exact absurd (hB_inj hij) hu_ne.symm
    · exact absurd (hB_inj hij) hv_ne.symm
    · exact absurd (hB_inj hij) hv_ne.symm
    · exact absurd (hB_inj hij) hu_ne
    · exact absurd hij hdiag2
    · exact absurd (hB_inj hij) hu_ne.symm
    · exact absurd (hB_inj hij) hv_ne
    · exact absurd hij.symm hdiag2
  · have hc0 : c (x 0) = c (B u₁ + B v₁) := rfl
    have hc1 : c (x 1) = c (B u₁ + B v₁) := by
      change c (B a₂.1 + B (b₂ a₁).1) = c (B a₁.1 + B (b₁ a₁).1)
      rw [hb2_eq, ← hb_eq a₂, ← hcol_eq]
    have hc2 : c (x 2) = c (B u₁ + B v₁) := by
      change c (B a₁.1 + B (b₂ a₁).1) = c (B a₁.1 + B (b₁ a₁).1)
      exact (hb_eq a₁).symm
    have hc3 : c (x 3) = c (B u₁ + B v₁) := by
      change c (B a₂.1 + B (b₁ a₁).1) = c (B a₁.1 + B (b₁ a₁).1)
      exact (congrArg (fun b : C => c (B a₂.1 + B b.1)) hb1_eq).trans hcol_eq.symm
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hc0, hc1, hc2, hc3]
  · rw [sum_fin4_eq]
    simp [x]
    ring

private lemma backward (hreg : AlephZeroRegular 4 ![1, 1, -1, -1]) :
    aleph.{0} 1 < (2 : Cardinal.{0}) ^ aleph0.{0} := by
  classical
  by_contra hle
  push Not at hle
  rw [Cardinal.two_power_aleph0, ← Cardinal.mk_real] at hle
  let Ω := (aleph.{0} 1).ord.ToType
  have hmk_Ω : #Ω = aleph.{0} 1 := by
    simp [Ω]
  have hemb : Nonempty (ℝ ↪ Ω) := by
    rw [← Cardinal.le_def, hmk_Ω]
    exact hle
  obtain ⟨emb⟩ := hemb
  let r : Ω → ℝ := fun α =>
    if h : ∃ y : ℝ, emb y = α then h.choose else 0
  have hr_emb : ∀ y : ℝ, r (emb y) = y := by
    intro y
    have h : ∃ z : ℝ, emb z = emb y := ⟨y, rfl⟩
    dsimp only [r]
    rw [dif_pos h]
    exact emb.injective h.choose_spec
  let Vlt : Ω → Submodule ℚ ℝ := fun α => Submodule.span ℚ (r '' Set.Iio α)
  let Vle : Ω → Submodule ℚ ℝ := fun α => Submodule.span ℚ (r '' Set.Iic α)
  have hmem_Vle : ∀ y : ℝ, y ∈ Vle (emb y) := by
    intro y
    apply Submodule.subset_span
    exact ⟨emb y, Set.mem_Iic.mpr le_rfl, hr_emb y⟩
  let idx : ℝ → Ω := fun y => wellFounded_lt.min { α : Ω | y ∈ Vle α } ⟨emb y, hmem_Vle y⟩
  have hidx_mem : ∀ y : ℝ, y ∈ Vle (idx y) := fun y =>
    wellFounded_lt.min_mem { α : Ω | y ∈ Vle α } ⟨emb y, hmem_Vle y⟩
  have hidx_le : ∀ y : ℝ, ∀ α : Ω, y ∈ Vle α → idx y ≤ α := fun y α hα =>
    le_of_not_gt (wellFounded_lt.not_lt_min { β : Ω | y ∈ Vle β } hα)
  have hnot_Vlt : ∀ y : ℝ, y ≠ 0 → y ∉ Vlt (idx y) := by
    intro y hy hmem
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨f, hf_supp, hf_sum⟩ := hmem
    have hsupp_ne : f.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [Finsupp.sum, hempty, Finset.sum_empty] at hf_sum
      exact hy hf_sum.symm
    have hex : ∀ z ∈ f.support, ∃ γ : Ω, γ < idx y ∧ r γ = z := by
      intro z hz
      exact hf_supp hz
    choose γ hγ_lt hγ_eq using hex
    let S : Finset Ω := f.support.attach.image (fun z => γ z.1 z.2)
    have hS_ne : S.Nonempty := by
      obtain ⟨z, hz⟩ := hsupp_ne
      exact ⟨γ z hz, Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩⟩
    let β : Ω := S.max' hS_ne
    have hβ_lt : β < idx y := by
      have hmem_S := Finset.max'_mem S hS_ne
      obtain ⟨⟨z, hz⟩, _, hzeq⟩ := Finset.mem_image.mp hmem_S
      dsimp only [β]
      rw [← hzeq]
      exact hγ_lt z hz
    have hy_Vle : y ∈ Vle β := by
      rw [← hf_sum]
      refine Submodule.sum_mem _ fun z hz => ?_
      refine Submodule.smul_mem _ _ ?_
      apply Submodule.subset_span
      refine ⟨γ z hz, ?_, hγ_eq z hz⟩
      exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)
    exact not_le_of_gt hβ_lt (hidx_le y β hy_Vle)
  have hVle_eq : ∀ α : Ω, Vle α = Vlt α ⊔ Submodule.span ℚ {r α} := by
    intro α
    dsimp only [Vle, Vlt]
    rw [← Submodule.span_union]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      rcases lt_or_eq_of_le hγ with hlt | rfl
      · exact Or.inl ⟨γ, hlt, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨γ, hlt, rfl⟩ | rfl)
      · exact ⟨γ, le_of_lt hlt, rfl⟩
      · exact ⟨α, le_rfl, rfl⟩
  have hdecomp : ∀ y : ℝ, ∃ v : Vlt (idx y), ∃ q : ℚ, y = v.1 + q • r (idx y) := by
    intro y
    have hy := hidx_mem y
    rw [hVle_eq, Submodule.mem_sup] at hy
    obtain ⟨v, hv, w, hw, hvw⟩ := hy
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨q, rfl⟩ := hw
    exact ⟨⟨v, hv⟩, q, hvw.symm⟩
  choose v_of q_of hdecomp_eq using hdecomp
  have hVlt_countable : ∀ α : Ω, Countable (Vlt α) := by
    intro α
    have hIio_lt : #(Set.Iio α) < aleph.{0} 1 := Cardinal.mk_Iio_toType_ord_lt α
    have hIio_card : #(Set.Iio α) ≤ aleph0.{0} := by
      have hsucc : Order.succ aleph0.{0} = aleph.{0} 1 := by
        rw [← aleph_zero, Cardinal.succ_aleph]
        simp
      have hIio_lt' : #(Set.Iio α) < Order.succ aleph0.{0} := hIio_lt.trans_eq hsucc.symm
      exact Order.le_of_lt_succ hIio_lt'
    have hfs_card : #(Set.Iio α →₀ ℚ) ≤ aleph0.{0} := by
      cases isEmpty_or_nonempty (Set.Iio α) with
      | inl h =>
        exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
      | inr h =>
        rw [Cardinal.mk_finsupp_of_infinite' (Set.Iio α) ℚ, Cardinal.mk_denumerable ℚ]
        exact max_le hIio_card le_rfl
    have : Countable (Set.Iio α →₀ ℚ) := Cardinal.mk_le_aleph0_iff.mp hfs_card
    let φ : (Set.Iio α →₀ ℚ) →ₗ[ℚ] ℝ := Finsupp.linearCombination ℚ (fun x : Set.Iio α => r x.1)
    have hrange : LinearMap.range φ = Vlt α := by
      rw [Finsupp.range_linearCombination]
      dsimp only [Vlt]
      congr 1
      ext y
      simp [Set.mem_range, Set.mem_image]
    have hsurj : Function.Surjective (LinearMap.rangeRestrict φ) := fun ⟨_, y, hy⟩ =>
      ⟨y, Subtype.ext hy⟩
    have hcnt_range : Countable (LinearMap.range φ) := hsurj.countable
    rw [← hrange]
    exact hcnt_range
  have henc_Vlt : ∀ α : Ω, ∃ f : Vlt α → ℕ, Function.Injective f := fun α =>
    @Countable.exists_injective_nat _ (hVlt_countable α)
  choose encV hencV_inj using henc_Vlt
  obtain ⟨encQ, hencQ_inj⟩ := Countable.exists_injective_nat ℚ
  let c : ℝ → ℕ := fun y =>
    if y = 0 then 0
    else Nat.pair (encQ (q_of y)) (encV (idx y) (v_of y)) + 1
  obtain ⟨x, hx_inj, hx_col, hx_sum⟩ := hreg c
  rw [sum_fin4_eq] at hx_sum
  have hx_ne_zero : ∀ i : Fin 4, x i ≠ 0 := by
    intro i hi
    have hc0 : c (x i) = 0 := by simp [c, hi]
    have hall0 : ∀ j : Fin 4, x j = 0 := by
      intro j
      have hcj : c (x j) = 0 := by rw [hx_col j i, hc0]
      by_contra hj
      simp [c, hj] at hcj
    have h01 : (0 : Fin 4) = 1 := hx_inj (by rw [hall0 0, hall0 1])
    exact absurd h01 (by decide)
  let M : Ω := max (max (idx (x 0)) (idx (x 1))) (max (idx (x 2)) (idx (x 3)))
  have hle_M : ∀ i : Fin 4, idx (x i) ≤ M := by
    intro i
    fin_cases i <;> dsimp only [M]
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hex_max : ∃ i : Fin 4, idx (x i) = M := by
    dsimp only [M]
    rcases le_total (max (idx (x 0)) (idx (x 1))) (max (idx (x 2)) (idx (x 3))) with h | h
    · rw [max_eq_right h]
      rcases le_total (idx (x 2)) (idx (x 3)) with h2 | h2
      · exact ⟨3, (max_eq_right h2).symm⟩
      · exact ⟨2, (max_eq_left h2).symm⟩
    · rw [max_eq_left h]
      rcases le_total (idx (x 0)) (idx (x 1)) with h1 | h1
      · exact ⟨1, (max_eq_right h1).symm⟩
      · exact ⟨0, (max_eq_left h1).symm⟩
  obtain ⟨i, hiM⟩ := hex_max
  by_cases htwo : ∃ j : Fin 4, j ≠ i ∧ idx (x j) = M
  · obtain ⟨j, hji, hjM⟩ := htwo
    have hcij : c (x i) = c (x j) := hx_col i j
    simp only [c, hx_ne_zero i, hx_ne_zero j, ↓reduceIte, add_left_inj] at hcij
    have hpair := Nat.pair_eq_pair.mp hcij
    have hq_eq : q_of (x i) = q_of (x j) := hencQ_inj hpair.1
    have hidx_eq : idx (x i) = idx (x j) := hiM.trans hjM.symm
    have hv_eq : (v_of (x i) : ℝ) = (v_of (x j) : ℝ) := by
      have haux : ∀ (a b : Ω) (hab : a = b) (va : Vlt a) (vb : Vlt b),
          encV a va = encV b vb → (va : ℝ) = (vb : ℝ) := by
        rintro a _ rfl va vb h1
        exact congrArg Subtype.val (hencV_inj a h1)
      exact haux (idx (x i)) (idx (x j)) hidx_eq (v_of (x i)) (v_of (x j)) hpair.2
    have hxij : x i = x j := by
      rw [hdecomp_eq (x i), hdecomp_eq (x j), hv_eq, hq_eq, hidx_eq]
    exact hji (hx_inj hxij.symm)
  · push Not at htwo
    have hlt_others : ∀ j : Fin 4, j ≠ i → x j ∈ Vlt M := by
      intro j hji
      have hlt : idx (x j) < M := lt_of_le_of_ne (hle_M j) (htwo j hji)
      have hsub : Vle (idx (x j)) ≤ Vlt M := by
        apply Submodule.span_mono
        intro z hz
        obtain ⟨γ, hγ, rfl⟩ := hz
        exact ⟨γ, lt_of_le_of_lt hγ hlt, rfl⟩
      exact hsub (hidx_mem (x j))
    have hxi_mem : x i ∈ Vlt M := by
      fin_cases i
      · change x 0 ∈ Vlt M
        have h : x 0 = x 2 + x 3 - x 1 := by linarith
        rw [h]
        exact (Vlt M).sub_mem ((Vlt M).add_mem (hlt_others 2 (by decide)) (hlt_others 3 (by decide)))
          (hlt_others 1 (by decide))
      · change x 1 ∈ Vlt M
        have h : x 1 = x 2 + x 3 - x 0 := by linarith
        rw [h]
        exact (Vlt M).sub_mem ((Vlt M).add_mem (hlt_others 2 (by decide)) (hlt_others 3 (by decide)))
          (hlt_others 0 (by decide))
      · change x 2 ∈ Vlt M
        have h : x 2 = x 0 + x 1 - x 3 := by linarith
        rw [h]
        exact (Vlt M).sub_mem ((Vlt M).add_mem (hlt_others 0 (by decide)) (hlt_others 1 (by decide)))
          (hlt_others 3 (by decide))
      · change x 3 ∈ Vlt M
        have h : x 3 = x 0 + x 1 - x 2 := by linarith
        rw [h]
        exact (Vlt M).sub_mem ((Vlt M).add_mem (hlt_others 0 (by decide)) (hlt_others 1 (by decide)))
          (hlt_others 2 (by decide))
    rw [← hiM] at hxi_mem
    exact hnot_Vlt (x i) (hx_ne_zero i) hxi_mem

private lemma lift_ch_iff.{u} :
    (aleph.{u} 1 < (2 : Cardinal.{u}) ^ aleph0.{u}) ↔
      (aleph.{0} 1 < (2 : Cardinal.{0}) ^ aleph0.{0}) := by
  have h1 : Cardinal.lift.{u, 0} (aleph.{0} 1) = aleph.{u} 1 := by
    rw [Cardinal.lift_aleph, Ordinal.lift_one]
  have h2 : Cardinal.lift.{u, 0} ((2 : Cardinal.{0}) ^ aleph0.{0}) =
      (2 : Cardinal.{u}) ^ aleph0.{u} := by
    rw [Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_aleph0]
  rw [← h1, ← h2, Cardinal.lift_lt]

end OMA.S_mo_296181.Proof

theorem OMA.solution : type_of% @OMA.S_mo_296181.main := by
  rw [OMA.S_mo_296181.Proof.lift_ch_iff]
  exact ⟨OMA.S_mo_296181.Proof.forward, OMA.S_mo_296181.Proof.backward⟩

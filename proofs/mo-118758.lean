import OMAStatements.S_mo_118758

-- Problem: Question about entropy
-- Upstream: formal-conjectures statements/mo-118758.lean:0 (declaration OMA.S_mo_118758.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory Filter Topology

private lemma negMulLog_le_one {x : ℝ} (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.negMulLog]
  · have h1 : Real.log (x⁻¹) ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have h2 : x * Real.log (x⁻¹) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [Real.log_inv, mul_neg, mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at h2
    have h3 : Real.negMulLog x = -(x * Real.log x) := by rw [Real.negMulLog]; ring
    linarith

private lemma sum_negMulLog_le {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (M : ℝ) (hM : 0 < M) (hcard : (s.card : ℝ) ≤ M) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤ (∑ i ∈ s, p i) * Real.log M + 1 := by
  set S := ∑ i ∈ s, p i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hp
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · have hall : ∀ i ∈ s, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hS0.symm
    have hsum0 : ∑ i ∈ s, Real.negMulLog (p i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hall i hi]; simp [Real.negMulLog]
    rw [hsum0, ← hS0, zero_mul, zero_add]
    norm_num
  · have hterm : ∀ i ∈ s,
        Real.negMulLog (p i) ≤ p i * Real.log (M / S) + (S / M - p i) := by
      intro i hi
      rcases (hp i hi).eq_or_lt with hpi0 | hpipos
      · rw [← hpi0]
        simp only [Real.negMulLog_zero, zero_mul, sub_zero, zero_add]
        exact div_nonneg hSpos.le hM.le
      · have hpos : 0 < S / (p i * M) := div_pos hSpos (mul_pos hpipos hM)
        have hlog := Real.log_le_sub_one_of_pos hpos
        have hmul := mul_le_mul_of_nonneg_left hlog hpipos.le
        have h1 : p i * (S / (p i * M) - 1) = S / M - p i := by
          field_simp [hpipos.ne', hM.ne']
        have h2 : Real.negMulLog (p i) =
            p i * Real.log (M / S) + p i * Real.log (S / (p i * M)) := by
          rw [Real.negMulLog, Real.log_div hM.ne' hSpos.ne',
            Real.log_div hSpos.ne' (mul_pos hpipos hM).ne', Real.log_mul hpipos.ne' hM.ne']
          ring
        linarith
    calc ∑ i ∈ s, Real.negMulLog (p i)
        ≤ ∑ i ∈ s, (p i * Real.log (M / S) + (S / M - p i)) := Finset.sum_le_sum hterm
      _ = S * Real.log (M / S) + ((s.card : ℝ) * (S / M) - S) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * Real.log (M / S) + 0 := by
          have hcard' : (s.card : ℝ) * (S / M) ≤ M * (S / M) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg hSpos.le hM.le)
          rw [mul_div_cancel₀ S hM.ne'] at hcard'
          linarith
      _ = S * Real.log M + Real.negMulLog S := by
          rw [add_zero, Real.log_div hM.ne' hSpos.ne', Real.negMulLog]
          ring
      _ ≤ S * Real.log M + 1 := by
          linarith [negMulLog_le_one hSpos.le]

theorem OMA.solution : type_of% @OMA.S_mo_118758.main := by
  classical
  intro X _ ν _ T hT k a ha hcount _
  by_cases hk0 : k = 0
  · subst hk0
    have : IsEmpty X := ⟨fun x => Fin.elim0 (a x)⟩
    have h0 : ν Set.univ = 0 := by
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty]
    have h1 : ν Set.univ = 1 := measure_univ
    rw [h0] at h1
    exact absurd h1 zero_ne_one
  by_cases hk1 : k = 1
  · subst hk1
    have hzero : ∀ n : ℕ,
        (∑ w : Fin n → Fin 1,
          Real.negMulLog (ν {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i}).toReal) / (n : ℝ) = 0 := by
      intro n
      have hterm : ∀ w : Fin n → Fin 1,
          Real.negMulLog (ν {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i}).toReal = 0 := by
        intro w
        have heq : {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i} = Set.univ := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro i
          exact Subsingleton.elim _ _
        rw [heq, measure_univ, ENNReal.toReal_one, Real.negMulLog_one]
      simp [hterm]
    simp_rw [hzero]
    exact tendsto_const_nhds
  have hk2 : 2 ≤ k := by omega
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  let Ψ : X → (ℕ → Fin k) := fun x j => a (T^[j] x)
  let Φ : X → (ℕ → Fin k) := fun x j => a (T^[j + 1] x)
  let J : Set (ℕ → Fin k) := Set.range Ψ
  have hJ_sub : Countable J := by
    let pairMap : (ℕ → Fin k) → Fin k × (ℕ → Fin k) := fun t => (t 0, fun j => t (j + 1))
    have hinj : Function.Injective pairMap := by
      intro t₁ t₂ h
      have h0 : t₁ 0 = t₂ 0 := congrArg Prod.fst h
      have hs : (fun j => t₁ (j + 1)) = (fun j => t₂ (j + 1)) := congrArg Prod.snd h
      funext j
      cases j with
      | zero => exact h0
      | succ j => exact congrFun hs j
    have hprod : (Set.univ ×ˢ Set.range Φ : Set (Fin k × (ℕ → Fin k))).Countable :=
      (Set.to_countable _).prod hcount
    have : Countable (Set.univ ×ˢ Set.range Φ : Set (Fin k × (ℕ → Fin k))) := hprod.to_subtype
    let f : J → (Set.univ ×ˢ Set.range Φ : Set (Fin k × (ℕ → Fin k))) :=
      fun t => ⟨pairMap t.1, by
        rcases t.2 with ⟨x, hx⟩
        exact ⟨Set.mem_univ _, ⟨x, by rw [← hx]⟩⟩⟩
    have hf : Function.Injective f := by
      intro t₁ t₂ h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    exact Function.Injective.countable hf
  let E : (ℕ → Fin k) → Set X := fun t => {x : X | ∀ j : ℕ, a (T^[j] x) = t j}
  have hE_meas : ∀ t, MeasurableSet (E t) := by
    intro t
    have heq : E t = ⋂ j : ℕ, (T^[j]) ⁻¹' {x : X | a x = t j} := by
      ext x; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun j => (hT.measurable.iterate j) (ha (t j))
  have hE_disj : Pairwise (Function.onFun Disjoint (fun t : J => E t.1)) := by
    intro t₁ t₂ hne
    change Disjoint (E t₁.1) (E t₂.1)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    apply Subtype.ext
    funext j
    exact (hx₁ j).symm.trans (hx₂ j)
  have hE_univ : (⋃ t : J, E t.1) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨Ψ x, ⟨x, rfl⟩⟩, fun _ => rfl⟩
  have htsum : (∑' t : J, ν (E t.1)) = 1 := by
    rw [← measure_iUnion hE_disj (fun t => hE_meas t.1), hE_univ, measure_univ]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * Real.log (k : ℝ))
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hlogk)
  have hlt : 1 - ENNReal.ofReal δ < ∑' t : J, ν (E t.1) := by
    rw [htsum]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hδ).ne'
  rw [ENNReal.tsum_eq_iSup_sum] at hlt
  rcases lt_iSup_iff.mp hlt with ⟨F, hF⟩
  let U : Set X := ⋃ t ∈ F, E t.1
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion F fun t _ => hE_meas t.1
  have hU_val : ν U = ∑ t ∈ F, ν (E t.1) := by
    rw [measure_biUnion_finset]
    · intro t₁ _ t₂ _ hne
      exact hE_disj hne
    · intro t _
      exact hE_meas t.1
  have hR_le : (ν (Set.univ \ U)).toReal ≤ δ := by
    have hdiff : ν (Set.univ \ U) = ν Set.univ - ν U :=
      measure_diff (Set.subset_univ U) hU_meas.nullMeasurableSet (measure_ne_top ν U)
    rw [hdiff, measure_univ, hU_val]
    calc (1 - ∑ t ∈ F, ν (E t.1)).toReal
        ≤ (ENNReal.ofReal δ).toReal := by
          apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
          exact tsub_le_iff_left.mpr (by
            by_cases hδ1 : ENNReal.ofReal δ ≤ 1
            · have h1 := add_le_add_right hF.le (ENNReal.ofReal δ)
              rw [add_tsub_cancel_of_le hδ1, add_comm] at h1
              exact h1
            · exact le_trans (le_of_not_ge hδ1) le_add_self)
      _ = δ := ENNReal.toReal_ofReal hδ.le
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * ((F.card : ℝ) + 1)) / ε)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let C : (Fin n → Fin k) → Set X := fun w => {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i}
  have hC_meas : ∀ w, MeasurableSet (C w) := by
    intro w
    have heq : C w = ⋂ i : Fin n, (T^[i.val]) ⁻¹' {x : X | a x = w i} := by
      ext x; simp [C]
    rw [heq]
    exact MeasurableSet.iInter fun i => (hT.measurable.iterate i.val) (ha (w i))
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro w₁ w₂ hne
    change Disjoint (C w₁) (C w₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    exact (hx₁ i).symm.trans (hx₂ i)
  have hC_nonneg : ∀ w, 0 ≤ (ν (C w)).toReal := fun _ => ENNReal.toReal_nonneg
  have hC_le_one : ∀ w, (ν (C w)).toReal ≤ 1 := by
    intro w
    calc (ν (C w)).toReal ≤ (ν Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.subset_univ _))
      _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
  have hsum_nonneg : 0 ≤ ∑ w : Fin n → Fin k, Real.negMulLog (ν (C w)).toReal :=
    Finset.sum_nonneg fun w _ => Real.negMulLog_nonneg (hC_nonneg w) (hC_le_one w)
  let W₁ : Finset (Fin n → Fin k) := F.image (fun t i => t.1 i.val)
  let W₂ : Finset (Fin n → Fin k) := Finset.univ \ W₁
  have hsplit : (∑ w : Fin n → Fin k, Real.negMulLog (ν (C w)).toReal) =
      (∑ w ∈ W₁, Real.negMulLog (ν (C w)).toReal) +
      (∑ w ∈ W₂, Real.negMulLog (ν (C w)).toReal) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hW₁_bound : ∑ w ∈ W₁, Real.negMulLog (ν (C w)).toReal ≤ (F.card : ℝ) := by
    calc ∑ w ∈ W₁, Real.negMulLog (ν (C w)).toReal
        ≤ ∑ _w ∈ W₁, (1 : ℝ) := Finset.sum_le_sum fun w _ => negMulLog_le_one (hC_nonneg w)
      _ = (W₁.card : ℝ) := by simp
      _ ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_image_le
  have hW₂_mass : ∑ w ∈ W₂, (ν (C w)).toReal ≤ δ := by
    have hsub : (⋃ w ∈ W₂, C w) ⊆ Set.univ \ U := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨w, hw, hxw⟩
      refine ⟨Set.mem_univ x, ?_⟩
      intro hxU
      simp only [U, Set.mem_iUnion] at hxU
      rcases hxU with ⟨t, htF, hxt⟩
      have hw1 : w ∈ W₁ := by
        rw [Finset.mem_image]
        refine ⟨t, htF, ?_⟩
        funext i
        exact (hxt i.val).symm.trans (hxw i)
      exact (Finset.mem_sdiff.mp hw).2 hw1
    have hmeas_union : ν (⋃ w ∈ W₂, C w) = ∑ w ∈ W₂, ν (C w) :=
      measure_biUnion_finset (fun w₁ _ w₂ _ hne => hC_disj hne) (fun w _ => hC_meas w)
    have hle_enn : ∑ w ∈ W₂, ν (C w) ≤ ν (Set.univ \ U) := by
      rw [← hmeas_union]
      exact measure_mono hsub
    calc ∑ w ∈ W₂, (ν (C w)).toReal
        = (∑ w ∈ W₂, ν (C w)).toReal :=
          (ENNReal.toReal_sum fun w _ => measure_ne_top ν (C w)).symm
      _ ≤ (ν (Set.univ \ U)).toReal := ENNReal.toReal_mono (measure_ne_top ν _) hle_enn
      _ ≤ δ := hR_le
  have hkn_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < k)) n
  have hW₂_card : (W₂.card : ℝ) ≤ (k : ℝ) ^ n := by
    have h1 : W₂.card ≤ Fintype.card (Fin n → Fin k) := Finset.card_le_univ W₂
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hW₂_bound : ∑ w ∈ W₂, Real.negMulLog (ν (C w)).toReal ≤ δ * ((n : ℝ) * Real.log (k : ℝ)) + 1 := by
    calc ∑ w ∈ W₂, Real.negMulLog (ν (C w)).toReal
        ≤ (∑ w ∈ W₂, (ν (C w)).toReal) * Real.log ((k : ℝ) ^ n) + 1 :=
          sum_negMulLog_le W₂ (fun w => (ν (C w)).toReal) (fun w _ => hC_nonneg w)
            ((k : ℝ) ^ n) hkn_pos hW₂_card
      _ = (∑ w ∈ W₂, (ν (C w)).toReal) * ((n : ℝ) * Real.log (k : ℝ)) + 1 := by
          rw [Real.log_pow]
      _ ≤ δ * ((n : ℝ) * Real.log (k : ℝ)) + 1 := by
          gcongr
  have htotal : (∑ w : Fin n → Fin k, Real.negMulLog (ν (C w)).toReal) / (n : ℝ) < ε := by
    have h1 : ∑ w : Fin n → Fin k, Real.negMulLog (ν (C w)).toReal ≤
        ((F.card : ℝ) + 1) + δ * ((n : ℝ) * Real.log (k : ℝ)) := by
      linarith [hsplit, hW₁_bound, hW₂_bound]
    have h2 : (∑ w : Fin n → Fin k, Real.negMulLog (ν (C w)).toReal) / (n : ℝ) ≤
        ((F.card : ℝ) + 1) / (n : ℝ) + δ * Real.log (k : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      calc ∑ w : Fin n → Fin k, Real.negMulLog (ν (C w)).toReal
          ≤ ((F.card : ℝ) + 1) + δ * ((n : ℝ) * Real.log (k : ℝ)) := h1
        _ = (((F.card : ℝ) + 1) / (n : ℝ) + δ * Real.log (k : ℝ)) * (n : ℝ) := by
            field_simp [hn_pos.ne']
    have h3 : δ * Real.log (k : ℝ) = ε / 2 := by
      dsimp [δ]
      field_simp [hlogk.ne']
    have h4 : ((F.card : ℝ) + 1) / (n : ℝ) < ε / 2 := by
      have hnN : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      have hgt : (2 * ((F.card : ℝ) + 1)) / ε < (n : ℝ) := lt_of_lt_of_le hN₀ hnN
      rw [div_lt_iff₀ hε] at hgt
      rw [div_lt_div_iff₀ hn_pos two_pos]
      linarith
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsum_nonneg hn_pos.le)]
  exact htotal

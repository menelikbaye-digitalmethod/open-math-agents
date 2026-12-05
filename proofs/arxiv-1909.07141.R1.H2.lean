import OMAReductions.R_arxiv_1909_07141_R1

open MeasureTheory Set ProbabilityTheory

namespace H2aux

theorem cdf_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hm := (cdf μ).mono
  rw [hm.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have hs := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at hs
  have hle := hm.leftLim_le (le_refl x)
  linarith

theorem cdf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h : μ (Icc 0 1) = 1) : cdf μ 0 = 0 := by
  rw [cdf_eq_real]
  have hc : μ (Icc (0:ℝ) 1)ᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_Icc).2 h
  have hsub : Iic (0:ℝ) ⊆ (Icc 0 1)ᶜ ∪ {0} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · left
      intro hx'
      exact hx0 (le_antisymm hx hx'.1)
  have : μ (Iic (0:ℝ)) = 0 := by
    apply nonpos_iff_eq_zero.1
    calc μ (Iic (0:ℝ)) ≤ μ ((Icc 0 1)ᶜ ∪ {0}) := measure_mono hsub
      _ ≤ μ (Icc 0 1)ᶜ + μ {0} := measure_union_le _ _
      _ = 0 := by rw [hc, measure_singleton]; simp
  simp [measureReal_def, this]

theorem cdf_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : μ (Icc 0 1) = 1) : cdf μ 1 = 1 := by
  apply le_antisymm (cdf_le_one μ 1)
  rw [cdf_eq_real]
  have : μ.real (Icc (0:ℝ) 1) = 1 := by simp [measureReal_def, h]
  calc (1:ℝ) = μ.real (Icc (0:ℝ) 1) := this.symm
    _ ≤ μ.real (Iic 1) := measureReal_mono Icc_subset_Iic_self

theorem quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h : μ (Icc 0 1) = 1) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∃ t ∈ Icc (0:ℝ) 1, cdf μ t = v := by
  have := intermediate_value_Icc (zero_le_one' ℝ) (cdf_cont μ).continuousOn
  rw [cdf_zero μ h, cdf_one μ h] at this
  exact this ⟨hv0, hv1⟩

theorem core (N : ℕ) (hN : 0 < N) (F : ℝ → ℝ) (hF : Monotone F) (h0 : ∀ t, 0 ≤ F t)
    (h1 : ∀ t, F t ≤ 1) (k : Fin N → ℝ) (hk : ∀ r : Fin N, F (k r) = ((r:ℕ) + 1) / N)
    (A : Finset (Fin N)) (s : ℝ) (hA : ∀ r ∈ A, k r ≤ s) (hB : ∀ r ∉ A, s ≤ k r) :
    (A.card : ℝ) ≤ N * F s ∧ N * F s ≤ A.card + 1 := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  constructor
  · rcases A.eq_empty_or_nonempty with hE | hne
    · simp [hE]
      exact mul_nonneg hNr.le (h0 s)
    · set m := A.max' hne
      have hsub : A ⊆ Finset.Iic m := fun x hx => Finset.mem_Iic.2 (A.le_max' x hx)
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hc
      have hFm : F (k m) ≤ F s := hF (hA m (A.max'_mem hne))
      rw [hk m] at hFm
      have hcr : (A.card : ℝ) ≤ (m:ℕ) + 1 := by exact_mod_cast hc
      have : ((m:ℕ) + 1 : ℝ) = N * (((m:ℕ) + 1) / N) := by field_simp
      nlinarith
  · by_cases hB' : (Aᶜ).Nonempty
    · set m := (Aᶜ).min' hB'
      have hmA : m ∉ A := Finset.mem_compl.1 ((Aᶜ).min'_mem hB')
      have hsub : Aᶜ ⊆ Finset.Ici m := fun x hx => Finset.mem_Ici.2 ((Aᶜ).min'_le x hx)
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Ici, Finset.card_compl, Fintype.card_fin] at hc
      have hmN := m.isLt
      have hcA := A.card_le_univ
      rw [Fintype.card_fin] at hcA
      have hmc : (m:ℕ) ≤ A.card := by omega
      have hFm : F s ≤ F (k m) := hF (hB m hmA)
      rw [hk m] at hFm
      have hcr : ((m:ℕ) : ℝ) ≤ A.card := by exact_mod_cast hmc
      have : ((m:ℕ) + 1 : ℝ) = N * (((m:ℕ) + 1) / N) := by field_simp
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hB'
      rw [hB', Finset.card_univ, Fintype.card_fin]
      nlinarith [h1 s]

theorem sorting (L : ℕ) (hL : 0 < L) (K : Fin L → ℝ) (hK : ∀ h, K h ∈ Icc (0:ℝ) 1) :
    ∃ (σ : Equiv.Perm (Fin L)) (p : Fin (L+1) → Icc (0:ℝ) 1),
      Monotone p ∧ (p 0 : ℝ) = 0 ∧ (p (Fin.last L) : ℝ) = 1 ∧
      ∀ (j : Fin (L+1)) (h : Fin L), (h.val < j.val → K (σ h) ≤ p j) ∧
        (j.val ≤ h.val → (p j : ℝ) ≤ K (σ h)) := by
  set σ := Tuple.sort K
  have hm : Monotone (K ∘ σ) := Tuple.monotone_sort K
  let pv : Fin (L+1) → ℝ := fun j =>
    if h : j.val = 0 then 0 else if h2 : j.val < L then K (σ ⟨j.val - 1, by omega⟩) else 1
  have pv01 : ∀ j, pv j ∈ Icc (0:ℝ) 1 := by
    intro j
    simp only [pv]
    split_ifs
    · exact ⟨le_refl _, zero_le_one⟩
    · exact hK _
    · exact ⟨zero_le_one, le_refl _⟩
  refine ⟨σ, fun j => ⟨pv j, pv01 j⟩, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hab' : a.val ≤ b.val := hab
    show pv a ≤ pv b
    simp only [pv]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals first
      | exact le_refl _
      | exact (pv01 b).1
      | exact (hK _).1
      | exact (hK _).2
      | exact zero_le_one
      | omega
      | skip
    · exact hm (show (⟨a.val - 1, by omega⟩ : Fin L) ≤ ⟨b.val - 1, by omega⟩ from
        Fin.mk_le_mk.2 (by omega))
  · simp [pv]
  · simp only [pv, Fin.val_last]
    split_ifs <;> first | rfl | omega
  · intro j h
    constructor
    · intro hj
      show K (σ h) ≤ pv j
      simp only [pv]
      split_ifs with h1 h2
      · omega
      · exact hm (show h ≤ (⟨j.val - 1, by omega⟩ : Fin L) from Fin.mk_le_mk.2 (by omega))
      · exact (hK _).2
    · intro hj
      show pv j ≤ K (σ h)
      simp only [pv]
      split_ifs with h1 h2
      · exact (hK _).1
      · exact hm (show (⟨j.val - 1, by omega⟩ : Fin L) ≤ h from Fin.mk_le_mk.2 (by omega))
      · have := h.isLt
        omega

end H2aux

theorem OMA.solution : OMA.R_arxiv_1909_07141_R1.H2 := by
  intro n hn μ hP hS hI N hN
  have hq : ∀ (i : Fin n) (r : Fin N), ∃ t ∈ Icc (0:ℝ) 1, cdf (μ i) t = ((r:ℕ) + 1) / N := by
    intro i r
    have := hP i
    have := hS i
    apply H2aux.quantile (μ i) (hI i)
    · positivity
    · rw [div_le_one (by exact_mod_cast hN)]
      exact_mod_cast r.isLt
  choose key hkey01 hkey using hq
  let g : Fin (n*N) ≃ Fin n × Fin N := finProdFinEquiv.symm
  let K : Fin (n*N) → ℝ := fun h => key (g h).1 (g h).2
  obtain ⟨σ, p, hpm, hp0, hpL, hpos⟩ := H2aux.sorting (n*N) (Nat.mul_pos (by omega) hN) K (fun h => hkey01 _ _)
  refine ⟨n*N, fun h => (g (σ h)).1, p, ?_⟩
  intro cnt
  have hcnt : ∀ i j, cnt i j =
      (Finset.univ.filter fun r : Fin N => (σ.symm (g.symm (i, r))).val < j.val).card := by
    intro i j
    simp only [cnt]
    apply Finset.card_bij' (fun h _ => (g (σ h)).2) (fun r _ => σ.symm (g.symm (i, r)))
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      have he : (i, (g (σ h)).2) = g (σ h) := Prod.ext hh.2.symm rfl
      rw [he]
      simpa using hh.1
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨hr, ?_⟩
      simp
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      have he : (i, (g (σ h)).2) = g (σ h) := Prod.ext hh.2.symm rfl
      rw [he]
      simp
    · intro r hr
      simp
  have hbound : ∀ i j, (cnt i j : ℝ) ≤ N * (μ i).real (Iic (p j)) ∧
      N * (μ i).real (Iic (p j)) ≤ cnt i j + 1 := by
    intro i j
    have := hP i
    rw [hcnt, ← cdf_eq_real]
    apply H2aux.core N hN (cdf (μ i)) (cdf (μ i)).mono (cdf_nonneg _) (cdf_le_one _) (key i) (hkey i)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have := (hpos j _).1 hr
      simpa [K] using this
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      have := (hpos j _).2 hr
      simpa [K] using this
  refine ⟨?_, hpm, hp0, hpL, hbound⟩
  intro i
  rw [hcnt]
  simp

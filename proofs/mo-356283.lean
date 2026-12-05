import OMAStatements.S_mo_356283

open Filter MeasureTheory Topology

namespace OMA.P_mo_356283

instance two_ne_top_fact : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩

/-- The Hilbert space: square-summable real sequences, as `L2` of counting measure on `ℕ`. -/
noncomputable abbrev HS := Lp ℝ 2 (Measure.count : Measure ℕ)

theorem count_single_ne_top (n : ℕ) : (Measure.count : Measure ℕ) {n} ≠ ⊤ := by
  simp

/-- The `n`-th unit vector. -/
noncomputable def e (n : ℕ) : HS :=
  indicatorConstLp 2 (measurableSet_singleton n) (count_single_ne_top n) (1 : ℝ)

theorem inner_e (n m : ℕ) :
    @inner ℝ HS _ (e n) (e m) = if n = m then 1 else 0 := by
  unfold e
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ (count_single_ne_top n)
    (count_single_ne_top m)]
  by_cases h : n = m
  · subst h
    simp [Measure.real]
  · have : ({n} : Set ℕ) ∩ {m} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [this, h]

theorem norm_e_sq (n : ℕ) : ‖e n‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_e]
  simp

theorem norm_sub_e_sq {n m : ℕ} (h : n ≠ m) : ‖e n - e m‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real, norm_e_sq, norm_e_sq, inner_e, if_neg h]
  ring

theorem rowsum {n : ℕ} (hn : n ≠ 0) :
    (∑ _j : Fin n, ((n : ℝ)⁻¹) • e n) = e n := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]

end OMA.P_mo_356283

open OMA.P_mo_356283 in
theorem OMA.solution : type_of% @OMA.S_mo_356283.main := by
  intro h
  let _ : MeasurableSpace HS := borel HS
  have _ : BorelSpace HS := ⟨rfl⟩
  have hlim : ∃ a : ℝ, Tendsto (fun n : ℕ => ∫ _ω, ‖∑ _j : Fin n,
      (fun (n : ℕ) (_ : Fin n) (_ : Unit) => ((n : ℝ)⁻¹) • e n) n _j _ω‖ ^ 2
      ∂(Measure.dirac ())) atTop (𝓝 a) := by
    refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    rw [EventuallyEq, eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    have hn' : n ≠ 0 := by omega
    simp only [rowsum hn', norm_e_sq, integral_const, smul_eq_mul]
    simp
  obtain ⟨K, hK, hKn⟩ := h HS Unit (Measure.dirac ())
    (fun (n : ℕ) (_ : Fin n) (_ : Unit) => ((n : ℝ)⁻¹) • e n)
    (fun _ _ => measurable_const) (fun _ _ => integrable_const _)
    (fun _ _ _ _ _ _ => rfl) hlim (1 / 2) (by norm_num)
  have hmem : ∀ n : ℕ, e (n + 1) ∈ K := by
    intro n
    by_contra hn
    have h1 := hKn (n + 1)
    simp only [rowsum (Nat.succ_ne_zero n), hn, not_false_eq_true, Set.ofPred_true,
      measure_univ] at h1
    norm_num at h1
  obtain ⟨a, -, φ, hφ, hlim2⟩ := hK.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim2.cauchySeq 1 one_pos
  have hd := hN (N + 1) (by omega) N le_rfl
  have hne : φ (N + 1) + 1 ≠ φ N + 1 := by
    have := hφ (show N < N + 1 by omega)
    omega
  simp only [Function.comp_apply, dist_eq_norm] at hd
  have h2 := norm_sub_e_sq hne
  nlinarith [norm_nonneg (e (φ (N + 1) + 1) - e (φ N + 1))]

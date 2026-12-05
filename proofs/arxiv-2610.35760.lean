import OMAStatements.S_arxiv_2610_35760

/-!
Proof (Doğa Özden and Claude) of Lemma 4.2 of arXiv:2610.35760 (Long), with `Cℓ,L = 2L/ℓ`.

Following the paper: partition `[ℓ, L]` into the half-open intervals
`J_k = [ℓ + kδ, ℓ + (k+1)δ)` of length `δ = hℓ/2`, `k < N = ⌈(L-ℓ)/δ⌉ + 1`. For `a ∈ J_k ∩ [ℓ, L]`,
`a(1-h) ≤ a - hℓ < ℓ + kδ`, so `[a(1-h), L] ⊇ J_k ∩ [ℓ, L]` and `Wh(a) ≥ σ(J_k)`. Hence
`1/Wh ≤ ∑_k 1_{J_k}/σ(J_k)` σ-a.e., each interval contributes at most `1`, and
`N ≤ 2(L-ℓ)/(hℓ) + 2 ≤ 2L/(ℓh)` for `h ≤ 1`. The denominator vanishes only on the union of the
`σ`-null intervals `J_k`, a `σ`-null set.
-/

namespace OMA.P2610_35760

open MeasureTheory

theorem main_proof : type_of% @OMA.S_arxiv_2610_35760.main := by
  intro ℓ L hℓ hlL σ _ hσ h hh0 hh1
  set δ := h * ℓ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  set N := ⌈(L - ℓ) / δ⌉₊ + 1 with hN
  set J : ℕ → Set ℝ := fun k => Set.Ico (ℓ + k * δ) (ℓ + (k + 1) * δ) with hJ
  set idx : ℝ → ℕ := fun a => ⌊(a - ℓ) / δ⌋₊ with hidx
  set W : ℝ → ENNReal := fun a => σ (Set.Icc (a * (1 - h)) L) with hW
  have mem : ∀ a ∈ Set.Icc ℓ L, a ∈ J (idx a) ∧ idx a < N := by
    intro a ha
    have h0 : 0 ≤ (a - ℓ) / δ := div_nonneg (by linarith [ha.1]) hδ.le
    have f1 : (idx a : ℝ) ≤ (a - ℓ) / δ := Nat.floor_le h0
    have f2 : (a - ℓ) / δ < idx a + 1 := Nat.lt_floor_add_one _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := (le_div_iff₀ hδ).mp f1; show ℓ + (idx a : ℝ) * δ ≤ a; linarith
    · have := (div_lt_iff₀ hδ).mp f2; show a < ℓ + ((idx a : ℝ) + 1) * δ; linarith
    · have : idx a ≤ ⌈(L - ℓ) / δ⌉₊ := by
        apply Nat.floor_le_of_le
        calc (a - ℓ) / δ ≤ (L - ℓ) / δ := div_le_div_of_nonneg_right (by linarith [ha.2]) hδ.le
          _ ≤ _ := Nat.le_ceil _
      omega
  have sub : ∀ a ∈ Set.Icc ℓ L, J (idx a) ∩ Set.Icc ℓ L ⊆ Set.Icc (a * (1 - h)) L := by
    intro a ha b hb
    obtain ⟨⟨hb1, _⟩, hb3⟩ := hb
    have hm := (mem a ha).1
    have ha2 : a < ℓ + (idx a + 1) * δ := hm.2
    have hah : ℓ * h ≤ a * h := mul_le_mul_of_nonneg_right ha.1 hh0.le
    refine ⟨?_, hb3.2⟩
    have : a * (1 - h) = a - a * h := by ring
    rw [this]
    simp only [hδdef] at ha2 hb1
    nlinarith
  have key : ∀ a ∈ Set.Icc ℓ L, σ (J (idx a)) ≤ W a := by
    intro a ha
    calc σ (J (idx a)) ≤ σ (J (idx a) ∩ Set.Icc ℓ L) + σ (Set.Icc ℓ L)ᶜ := by
          apply le_trans (measure_mono _) (measure_union_le _ _)
          intro x hx
          by_cases h' : x ∈ Set.Icc ℓ L
          · exact Or.inl ⟨hx, h'⟩
          · exact Or.inr h'
      _ = σ (J (idx a) ∩ Set.Icc ℓ L) := by rw [hσ, add_zero]
      _ ≤ W a := measure_mono (sub a ha)
  have aeIcc : ∀ᵐ a ∂σ, a ∈ Set.Icc ℓ L := by
    rw [ae_iff]; exact hσ
  refine ⟨?_, ?_⟩
  · set S := (Finset.range N).filter (fun k => σ (J k) = 0) with hS
    have hnull : σ (⋃ k ∈ S, J k) = 0 := by
      apply le_antisymm _ bot_le
      calc σ (⋃ k ∈ S, J k) ≤ ∑ k ∈ S, σ (J k) := measure_biUnion_finset_le S J
        _ = 0 := Finset.sum_eq_zero (fun k hk => (Finset.mem_filter.mp hk).2)
    have aeS : ∀ᵐ a ∂σ, a ∉ ⋃ k ∈ S, J k := by
      rw [ae_iff]; exact measure_mono_null (fun a ha => by simpa using ha) hnull
    filter_upwards [aeIcc, aeS] with a ha haS
    obtain ⟨hm, hlt⟩ := mem a ha
    have hne : σ (J (idx a)) ≠ 0 := by
      intro h0
      apply haS
      simp only [Set.mem_iUnion]
      exact ⟨idx a, by simp [hS, hlt, h0], hm⟩
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (key a ha)
  · have bound : ∀ᵐ a ∂σ, 1 / W a ≤
        ∑ k ∈ Finset.range N, (J k).indicator (fun _ => 1 / σ (J k)) a := by
      filter_upwards [aeIcc] with a ha
      obtain ⟨hm, hlt⟩ := mem a ha
      calc 1 / W a ≤ 1 / σ (J (idx a)) := ENNReal.div_le_div_left (key a ha) 1
        _ = (J (idx a)).indicator (fun _ => 1 / σ (J (idx a))) a := by
          rw [Set.indicator_of_mem hm]
        _ ≤ _ := Finset.single_le_sum (f := fun k => (J k).indicator (fun _ => 1 / σ (J k)) a)
              (fun _ _ => bot_le) (Finset.mem_range.mpr hlt)
    calc ∫⁻ a, 1 / W a ∂σ ≤ ∫⁻ a, ∑ k ∈ Finset.range N, (J k).indicator (fun _ => 1 / σ (J k)) a ∂σ :=
          lintegral_mono_ae bound
      _ = ∑ k ∈ Finset.range N, 1 / σ (J k) * σ (J k) := by
          rw [lintegral_finset_sum]
          · apply Finset.sum_congr rfl; intro k _
            rw [lintegral_indicator_const measurableSet_Ico]
          · intro k _; exact (measurable_const.indicator measurableSet_Ico)
      _ ≤ ∑ _k ∈ Finset.range N, (1 : ENNReal) := by
          apply Finset.sum_le_sum; intro k _
          by_cases h0 : σ (J k) = 0
          · simp [h0]
          · rw [one_div, ENNReal.inv_mul_cancel h0 (measure_ne_top σ _)]
      _ = (N : ENNReal) := by simp
      _ ≤ ENNReal.ofReal (2 * L / ℓ / h) := by
          rw [← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          have hc : (⌈(L - ℓ) / δ⌉₊ : ℝ) < (L - ℓ) / δ + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (by linarith) hδ.le)
          have e1 : (L - ℓ) / δ = 2 * (L - ℓ) / ℓ / h := by
            rw [hδdef]; field_simp
          have e2 : 2 * L / ℓ / h = 2 * (L - ℓ) / ℓ / h + 2 / h := by
            field_simp; ring
          have e3 : 2 ≤ 2 / h := by
            rw [le_div_iff₀ hh0]; linarith
          push_cast [hN]
          linarith

end OMA.P2610_35760

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35760.main := OMA.P2610_35760.main_proof

import OMAStatements.S_mo_173283
import Mathlib

namespace OMA.Proof_mo_173283

open MeasureTheory Set

private lemma main_proof : ∀ (T : ℝ) (f φ : ℝ → ℝ), ContinuousOn f (Icc 0 T) →
    (∀ t ∈ Icc 0 T, 0 ≤ f t) → IntegrableOn φ (Icc 0 T) →
    (∀ t ∈ Icc 0 T, f t ≤ ∫ s in (0)..t, φ s * sSup (f '' Icc 0 s)) →
    ∀ t ∈ Icc 0 T, f t = 0 := by
  intro T f φ hf_cont hf_nn hφ_int hgron
  by_cases hT : T < 0
  · intro t ht
    linarith [ht.1, ht.2]
  push_neg at hT
  let g : ℝ → ℝ := fun t => sSup (f '' Icc 0 t)
  have hg_bdd : ∀ t ∈ Icc 0 T, BddAbove (f '' Icc 0 t) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    exact (isCompact_Icc.image_of_continuousOn (hf_cont.mono hsub)).bddAbove
  have hf_le_g : ∀ u t, 0 ≤ u → u ≤ t → t ≤ T → f u ≤ g t := by
    intro u t hu hut htT
    exact le_csSup (hg_bdd t ⟨le_trans hu hut, htT⟩) ⟨u, ⟨hu, hut⟩, rfl⟩
  have hg_nn : ∀ t ∈ Icc 0 T, 0 ≤ g t := by
    intro t ht
    exact le_trans (hf_nn 0 ⟨le_rfl, hT⟩) (hf_le_g 0 t le_rfl ht.1 ht.2)
  have hg_mono : MonotoneOn g (Icc 0 T) := by
    intro s hs t ht hst
    apply csSup_le_csSup (hg_bdd t ht)
    · exact ⟨f 0, ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩⟩
    · exact image_mono (Icc_subset_Icc_right hst)
  let gExt : ℝ → ℝ := fun t => g (max 0 (min t T))
  have hgExt_eq : ∀ t ∈ Icc 0 T, gExt t = g t := by
    intro t ht
    simp only [gExt, min_eq_left ht.2, max_eq_right ht.1]
  have hgExt_mono : Monotone gExt := by
    intro a b hab
    apply hg_mono
    · exact ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
    · exact ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
    · exact max_le_max_left 0 (min_le_min_right T hab)
  have hgExt_le : ∀ t : ℝ, ‖gExt t‖ ≤ g T := by
    intro t
    have hmem : max 0 (min t T) ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
    have h0 : 0 ≤ gExt t := hg_nn _ hmem
    have h1 : gExt t ≤ g T := hg_mono hmem ⟨hT, le_rfl⟩ hmem.2
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  let ψ : ℝ → ℝ := fun s => (φ s + |φ s|) / 2
  have hψ_nn : ∀ s, 0 ≤ ψ s := by
    intro s
    simp only [ψ]
    linarith [neg_abs_le (φ s)]
  have hφ_le_ψ : ∀ s, φ s ≤ ψ s := by
    intro s
    simp only [ψ]
    linarith [le_abs_self (φ s)]
  have hψ_int : IntegrableOn ψ (Icc 0 T) := by
    have h1 : IntegrableOn (fun s => φ s + |φ s|) (Icc 0 T) := hφ_int.add hφ_int.abs
    exact h1.div_const 2
  have hφg_int : IntegrableOn (fun s => φ s * gExt s) (Icc 0 T) := by
    have h := hφ_int.bdd_mul hgExt_mono.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hgExt_le)
    exact h.congr (Filter.Eventually.of_forall fun s => mul_comm _ _)
  have hψg_int : IntegrableOn (fun s => ψ s * gExt s) (Icc 0 T) := by
    have h := hψ_int.bdd_mul hgExt_mono.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hgExt_le)
    exact h.congr (Filter.Eventually.of_forall fun s => mul_comm _ _)
  have hφg_ii : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → IntervalIntegrable (fun s => φ s * gExt s) volume a b := by
    intro a b ha hb
    apply IntegrableOn.intervalIntegrable
    exact hφg_int.mono_set (uIcc_subset_Icc ha hb)
  have hψg_ii : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → IntervalIntegrable (fun s => ψ s * gExt s) volume a b := by
    intro a b ha hb
    apply IntegrableOn.intervalIntegrable
    exact hψg_int.mono_set (uIcc_subset_Icc ha hb)
  have hψ_ii : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → IntervalIntegrable ψ volume a b := by
    intro a b ha hb
    apply IntegrableOn.intervalIntegrable
    exact hψ_int.mono_set (uIcc_subset_Icc ha hb)
  have hg_int_ineq : ∀ t ∈ Icc 0 T, g t ≤ ∫ s in (0)..t, ψ s * gExt s := by
    intro t ht
    have hne : (f '' Icc 0 t).Nonempty := ⟨f 0, ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩⟩
    apply csSup_le hne
    rintro _ ⟨u, hu, rfl⟩
    have huT : u ∈ Icc 0 T := ⟨hu.1, le_trans hu.2 ht.2⟩
    have h1 : f u ≤ ∫ s in (0)..u, φ s * gExt s := by
      have hcongr : ∫ s in (0)..u, φ s * g s = ∫ s in (0)..u, φ s * gExt s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hu.1] at hs
        dsimp only
        rw [hgExt_eq s ⟨hs.1, le_trans hs.2 huT.2⟩]
      rw [← hcongr]
      exact hgron u huT
    have h2 : ∫ s in (0)..u, φ s * gExt s ≤ ∫ s in (0)..u, ψ s * gExt s := by
      apply intervalIntegral.integral_mono_on hu.1
        (hφg_ii 0 u ⟨le_rfl, hT⟩ huT) (hψg_ii 0 u ⟨le_rfl, hT⟩ huT)
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, le_trans hs.2 huT.2⟩
      have hgn : 0 ≤ gExt s := by rw [hgExt_eq s hsT]; exact hg_nn s hsT
      exact mul_le_mul_of_nonneg_right (hφ_le_ψ s) hgn
    have h3 : 0 ≤ ∫ s in u..t, ψ s * gExt s := by
      apply intervalIntegral.integral_nonneg hu.2
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨le_trans hu.1 hs.1, le_trans hs.2 ht.2⟩
      have hgn : 0 ≤ gExt s := by rw [hgExt_eq s hsT]; exact hg_nn s hsT
      exact mul_nonneg (hψ_nn s) hgn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hψg_ii 0 u ⟨le_rfl, hT⟩ huT) (hψg_ii u t huT ht)
    linarith
  let F : ℝ → ℝ := fun t => ∫ s in (0)..t, ψ s
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_Icc hψ_int
    refine h.congr fun x hx => ?_
    show ∫ s in (0)..x, ψ s = ∫ t in Icc 0 x, ψ t
    rw [intervalIntegral.integral_of_le hx.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hF_uc : UniformContinuousOn F (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF_cont
  rw [Metric.uniformContinuousOn_iff] at hF_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hF_uc (1 / 2) (by norm_num)
  have hstep : ∀ k : ℕ, g (min T ((k : ℝ) * (δ / 2))) = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT]
      have hle := hg_int_ineq 0 ⟨le_rfl, hT⟩
      simp only [intervalIntegral.integral_same] at hle
      exact le_antisymm hle (hg_nn 0 ⟨le_rfl, hT⟩)
    | succ k ih =>
      set a := min T ((k : ℝ) * (δ / 2))
      set b := min T (((k + 1 : ℕ) : ℝ) * (δ / 2))
      have ha_mem : a ∈ Icc 0 T := ⟨le_min hT (by positivity), min_le_left _ _⟩
      have hb_mem : b ∈ Icc 0 T := ⟨le_min hT (by positivity), min_le_left _ _⟩
      have hab : a ≤ b := min_le_min_left T (by push_cast; linarith)
      have hba_lt : b - a < δ := by
        have h1 : b - a ≤ ((k + 1 : ℕ) : ℝ) * (δ / 2) - (k : ℝ) * (δ / 2) := by
          rcases le_total T ((k : ℝ) * (δ / 2)) with hle1 | hle1
          · have hle2 : T ≤ ((k + 1 : ℕ) : ℝ) * (δ / 2) := by push_cast; linarith
            simp only [a, b, min_eq_left hle1, min_eq_left hle2, sub_self]
            push_cast; linarith
          · simp only [a, min_eq_right hle1]
            have : b ≤ ((k + 1 : ℕ) : ℝ) * (δ / 2) := min_le_right _ _
            linarith
        have h2 : ((k + 1 : ℕ) : ℝ) * (δ / 2) - (k : ℝ) * (δ / 2) = δ / 2 := by push_cast; ring
        linarith
      have hdist : dist b a < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hba_lt
      have hF_diff : ∫ s in a..b, ψ s < 1 / 2 := by
        have hsub_eq : F b - F a = ∫ s in a..b, ψ s := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            (hψ_ii 0 a ⟨le_rfl, hT⟩ ha_mem) (hψ_ii a b ha_mem hb_mem)
          linarith
        have hlt := hδ b hb_mem a ha_mem hdist
        rw [Real.dist_eq, hsub_eq] at hlt
        exact lt_of_le_of_lt (le_abs_self _) hlt
      have hzero_left : ∫ s in (0)..a, ψ s * gExt s = 0 := by
        have hcongr : ∫ s in (0)..a, ψ s * gExt s = ∫ _ in (0)..a, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le ha_mem.1] at hs
          have hsT : s ∈ Icc 0 T := ⟨hs.1, le_trans hs.2 ha_mem.2⟩
          have hgs : gExt s = 0 := by
            rw [hgExt_eq s hsT]
            exact le_antisymm (le_trans (hg_mono hsT ha_mem hs.2) (le_of_eq ih)) (hg_nn s hsT)
          dsimp only
          rw [hgs, mul_zero]
        rw [hcongr, intervalIntegral.integral_zero]
      have hright_le : ∫ s in a..b, ψ s * gExt s ≤ (∫ s in a..b, ψ s) * g b := by
        calc
          ∫ s in a..b, ψ s * gExt s ≤ ∫ s in a..b, ψ s * g b := by
            apply intervalIntegral.integral_mono_on hab
              (hψg_ii a b ha_mem hb_mem) ((hψ_ii a b ha_mem hb_mem).mul_const (g b))
            intro s hs
            have hsT : s ∈ Icc 0 T := ⟨le_trans ha_mem.1 hs.1, le_trans hs.2 hb_mem.2⟩
            rw [hgExt_eq s hsT]
            exact mul_le_mul_of_nonneg_left (hg_mono hsT hb_mem hs.2) (hψ_nn s)
          _ = (∫ s in a..b, ψ s) * g b := intervalIntegral.integral_mul_const _ _
      have hgb_le := hg_int_ineq b hb_mem
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hψg_ii 0 a ⟨le_rfl, hT⟩ ha_mem) (hψg_ii a b ha_mem hb_mem)
      have hgb_nn : 0 ≤ g b := hg_nn b hb_mem
      nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (T / (δ / 2))
  have hTk : T ≤ (k : ℝ) * (δ / 2) := by
    have hpos : 0 < δ / 2 := half_pos hδ_pos
    exact le_of_lt ((div_lt_iff₀ hpos).mp hk)
  have hgT : g T = 0 := by
    have := hstep k
    rwa [min_eq_left hTk] at this
  intro t ht
  exact le_antisymm (le_trans (hf_le_g t T ht.1 ht.2 le_rfl) (le_of_eq hgT)) (hf_nn t ht)

end OMA.Proof_mo_173283

theorem OMA.solution : type_of% @OMA.S_mo_173283.main :=
  OMA.Proof_mo_173283.main_proof

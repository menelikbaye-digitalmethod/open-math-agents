import OMAStatements.S_mo_182813
import Mathlib

open Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_182813.main := by
  intro m N _ A b ⟨x0, hx0⟩
  set f : (Fin N → ℝ) → ℝ := fun y => ∑ i, |y i| with hf
  have hfc : Continuous f := continuous_finsetSum _ (fun i _ => (continuous_apply i).abs)
  have sgn : ∀ a c : ℝ, 0 < Real.sign a * c → 0 < a * c := by
    intro a c h
    rcases lt_trichotomy a 0 with ha | ha | ha
    · rw [Real.sign_of_neg ha] at h; nlinarith
    · rw [ha, Real.sign_zero] at h; simp at h
    · rw [Real.sign_of_pos ha] at h; nlinarith
  have step : ∀ x h : Fin N → ℝ, (∀ j, x j = 0 → h j = 0) → 0 ≤ ∑ j, Real.sign (x j) * h j →
      (∃ j, 0 < x j * h j) → ∃ t : ℝ, f (x - t • h) ≤ f x ∧
        (univ.filter (fun i => (x - t • h) i ≠ 0)).card <
          (univ.filter (fun i => x i ≠ 0)).card := by
    intro x h hsupp hσ ⟨j1, hj1⟩
    set J := univ.filter (fun j => 0 < x j * h j) with hJ
    have hJne : J.Nonempty := ⟨j1, by simp [hJ, hj1]⟩
    obtain ⟨j0, hj0J, hmin⟩ := J.exists_min_image (fun j => x j / h j) hJne
    have hj0 : 0 < x j0 * h j0 := (mem_filter.mp hj0J).2
    set t := x j0 / h j0 with ht
    have hh0 : h j0 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hj0; exact lt_irrefl _ hj0
    have htpos : 0 < t := by
      rcases mul_pos_iff.mp hj0 with ⟨a, c⟩ | ⟨a, c⟩
      · exact div_pos a c
      · exact div_pos_of_neg_of_neg a c
    have hcoord : ∀ j, |x j - t * h j| = |x j| - t * (Real.sign (x j) * h j) := by
      intro j
      rcases lt_trichotomy (x j) 0 with hx | hx | hx
      · rw [Real.sign_of_neg hx, abs_of_neg hx]
        have hle : x j - t * h j ≤ 0 := by
          rcases le_or_gt 0 (h j) with hh | hh
          · nlinarith
          · have hjJ : j ∈ J := by simp only [hJ, mem_filter, mem_univ, true_and]; nlinarith
            have hm := hmin j hjJ
            rw [le_div_iff_of_neg hh] at hm
            linarith
        rw [abs_of_nonpos hle]; ring
      · rw [hx, hsupp j hx]; simp
      · rw [Real.sign_of_pos hx, abs_of_pos hx]
        have hle : 0 ≤ x j - t * h j := by
          rcases le_or_gt (h j) 0 with hh | hh
          · nlinarith
          · have hjJ : j ∈ J := by simp only [hJ, mem_filter, mem_univ, true_and]; nlinarith
            have hm := hmin j hjJ
            rw [le_div_iff₀ hh] at hm
            linarith
        rw [abs_of_nonneg hle]; ring
    refine ⟨t, ?_, ?_⟩
    · simp only [hf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl (fun j _ => hcoord j), Finset.sum_sub_distrib, ← Finset.mul_sum]
      nlinarith
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j0, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          intro h0; rw [h0, zero_mul] at hj0; exact lt_irrefl _ hj0
        · simp [ht, div_mul_cancel₀ _ hh0]
      · intro j
        simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        intro hj hxj; apply hj; rw [hxj, hsupp j hxj]; ring
  have flip : ∀ x h : Fin N → ℝ, A *ᵥ h = 0 → (∀ j, x j = 0 → h j = 0) → h ≠ 0 →
      ∃ h' : Fin N → ℝ, A *ᵥ h' = 0 ∧ (∀ j, x j = 0 → h' j = 0) ∧
        0 ≤ ∑ j, Real.sign (x j) * h' j ∧ ∃ j, 0 < x j * h' j := by
    intro x h hA hs hne
    have hneg : ∑ j, Real.sign (x j) * (-h) j = - ∑ j, Real.sign (x j) * h j := by
      simp [Finset.sum_neg_distrib]
    have hA' : A *ᵥ (-h) = 0 := by rw [Matrix.mulVec_neg, hA, neg_zero]
    have hs' : ∀ j, x j = 0 → (-h) j = 0 := fun j hj => by simp [hs j hj]
    rcases lt_trichotomy (∑ j, Real.sign (x j) * h j) 0 with hσ | hσ | hσ
    · refine ⟨-h, hA', hs', by rw [hneg]; linarith, ?_⟩
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
        (g := fun j => Real.sign (x j) * (-h) j) (by rw [sum_const_zero, hneg]; linarith)
      exact ⟨j, sgn _ _ hj⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hj' : h j ≠ 0 := hj
      have hxj : x j ≠ 0 := fun h0 => hj' (hs j h0)
      have hp : x j * h j ≠ 0 := mul_ne_zero hxj hj'
      rcases hp.lt_or_gt with hlt | hgt
      · exact ⟨-h, hA', hs', by rw [hneg, hσ, neg_zero], j, by simp only [Pi.neg_apply]; linarith⟩
      · exact ⟨h, hA, hs, hσ.ge, j, hgt⟩
    · refine ⟨h, hA, hs, hσ.le, ?_⟩
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
        (g := fun j => Real.sign (x j) * h j) (by rw [sum_const_zero]; exact hσ)
      exact ⟨j, sgn _ _ hj⟩
  have kern : ∀ x : Fin N → ℝ, m < (univ.filter (fun i => x i ≠ 0)).card →
      ∃ h : Fin N → ℝ, A *ᵥ h = 0 ∧ (∀ j, x j = 0 → h j = 0) ∧ h ≠ 0 := by
    intro x hx
    let Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ) × ({j // x j = 0} → ℝ) :=
      (Matrix.mulVecLin A).prod (LinearMap.funLeft ℝ ℝ (Subtype.val : {j // x j = 0} → Fin N))
    have hcard : Fintype.card {j // x j = 0} + (univ.filter (fun i => x i ≠ 0)).card = N := by
      rw [Fintype.card_subtype]
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
        (fun i => x i = 0)
      simpa using this
    have hlt : Module.finrank ℝ ((Fin m → ℝ) × ({j // x j = 0} → ℝ)) <
        Module.finrank ℝ (Fin N → ℝ) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fin_fun]
      omega
    obtain ⟨h, hker, hne⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
    refine ⟨h, ?_, ?_, hne⟩
    · have := congrArg Prod.fst (LinearMap.mem_ker.mp hker)
      simpa [Φ] using this
    · intro j hj
      have := congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hker)) ⟨j, hj⟩
      simpa [Φ, LinearMap.funLeft] using this
  have key : ∀ k : ℕ, ∀ x : Fin N → ℝ, A *ᵥ x = b → (univ.filter (fun i => x i ≠ 0)).card = k →
      ∃ y, A *ᵥ y = b ∧ f y ≤ f x ∧ (univ.filter (fun i => y i ≠ 0)).card ≤ m := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hk
      by_cases hkm : k ≤ m
      · exact ⟨x, hx, le_rfl, hk ▸ hkm⟩
      · obtain ⟨h, hA, hs, hne⟩ := kern x (by omega)
        obtain ⟨h', hA', hs', hσ, hpos⟩ := flip x h hA hs hne
        obtain ⟨t, hft, hct⟩ := step x h' hs' hσ hpos
        have hy : A *ᵥ (x - t • h') = b := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hA', smul_zero, sub_zero, hx]
        obtain ⟨z, hz, hfz, hzc⟩ := ih _ (hk ▸ hct) (x - t • h') hy rfl
        exact ⟨z, hz, hfz.trans hft, hzc⟩
  set K := {y : Fin N → ℝ | A *ᵥ y = b ∧ f y ≤ f x0} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_eq (Continuous.matrix_mulVec continuous_const continuous_id)
        continuous_const).inter (isClosed_le hfc continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨f x0, fun y hy => ?_⟩
      have hf0 : 0 ≤ f x0 := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hf0]
      intro i
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)).trans hy.2
  obtain ⟨xh, ⟨hxh, -⟩, hmin⟩ := hKc.exists_isMinOn ⟨x0, hx0, le_rfl⟩ hfc.continuousOn
  have hglob : ∀ z, A *ᵥ z = b → f xh ≤ f z := by
    intro z hz
    by_cases hzK : f z ≤ f x0
    · exact isMinOn_iff.mp hmin z ⟨hz, hzK⟩
    · have := isMinOn_iff.mp hmin x0 ⟨hx0, le_rfl⟩
      linarith [not_le.mp hzK]
  obtain ⟨y, hy, hfy, hcy⟩ := key _ xh hxh rfl
  exact ⟨y, hy, fun z hz => hfy.trans (hglob z hz), hcy⟩

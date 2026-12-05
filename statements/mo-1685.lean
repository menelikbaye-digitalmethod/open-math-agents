import Mathlib

namespace OMA.S_mo_1685

open MeasureTheory

noncomputable def Iμ : Measure ℝ := Measure.restrict volume (Set.Ioc (0 : ℝ) 1)

noncomputable def h1Antideriv (v : Lp ℝ 2 Iμ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (v : ℝ → ℝ) s

noncomputable def h1Submodule : Submodule ℝ (WithLp 2 (Lp ℝ 2 Iμ × Lp ℝ 2 Iμ)) where
  carrier :=
    {p | ∃ c : ℝ,
      ((WithLp.ofLp p).fst : ℝ → ℝ) =ᵐ[Iμ] fun t => c + h1Antideriv (WithLp.ofLp p).snd t}
  zero_mem' := by
    have h0 : ∀ᵐ t ∂Iμ, h1Antideriv 0 t = 0 := by
      have hz : ∀ᵐ s ∂volume, s ∈ Set.Ioc (0 : ℝ) 1 → ((0 : Lp ℝ 2 Iμ) : ℝ → ℝ) s = 0 :=
        (ae_restrict_iff' measurableSet_Ioc).1 (Lp.coeFn_zero ℝ 2 Iμ)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp [h1Antideriv]
      refine (intervalIntegral.integral_congr_ae (f := ((0 : Lp ℝ 2 Iμ) : ℝ → ℝ)) (g := 0) ?_).trans
        (by simp)
      filter_upwards [hz] with s hs hsu
      rw [Set.uIoc_of_le ht.1.le] at hsu
      exact hs ⟨hsu.1, hsu.2.trans ht.2⟩
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 Iμ, h0] with t ht1 ht2
    change ((0 : Lp ℝ 2 Iμ) : ℝ → ℝ) t = 0 + h1Antideriv 0 t
    rw [ht1, Pi.zero_apply, ht2, add_zero]
  add_mem' {p₁ p₂} hp₁ hp₂ := by
    have hmem : ∀ (v : Lp ℝ 2 Iμ) {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) 1 →
        IntervalIntegrable (v : ℝ → ℝ) volume 0 t := by
      intro v t ht
      have : IsFiniteMeasure Iμ := by
        dsimp [Iμ]
        infer_instance
      have hv_on : IntegrableOn (v : ℝ → ℝ) (Set.Ioc (0 : ℝ) 1) volume :=
        (Lp.memLp v).integrable one_le_two
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
        (hv_on.mono_set (Set.Ioc_subset_Ioc_right ht.2))
    have hadd_ant : ∀ᵐ t ∂Iμ,
        h1Antideriv ((WithLp.ofLp p₁).snd + (WithLp.ofLp p₂).snd) t =
          h1Antideriv (WithLp.ofLp p₁).snd t + h1Antideriv (WithLp.ofLp p₂).snd t := by
      have hadd : ∀ᵐ s ∂volume, s ∈ Set.Ioc (0 : ℝ) 1 →
          (((WithLp.ofLp p₁).snd + (WithLp.ofLp p₂).snd : Lp ℝ 2 Iμ) : ℝ → ℝ) s =
            ((WithLp.ofLp p₁).snd : ℝ → ℝ) s + ((WithLp.ofLp p₂).snd : ℝ → ℝ) s :=
        (ae_restrict_iff' measurableSet_Ioc).1
          (Lp.coeFn_add (WithLp.ofLp p₁).snd (WithLp.ofLp p₂).snd)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp [h1Antideriv]
      refine (intervalIntegral.integral_congr_ae
        (f := (((WithLp.ofLp p₁).snd + (WithLp.ofLp p₂).snd : Lp ℝ 2 Iμ) : ℝ → ℝ))
        (g := fun s => ((WithLp.ofLp p₁).snd : ℝ → ℝ) s + ((WithLp.ofLp p₂).snd : ℝ → ℝ) s)
        ?_).trans ?_
      · filter_upwards [hadd] with s hs hsu
        rw [Set.uIoc_of_le ht.1.le] at hsu
        exact hs ⟨hsu.1, hsu.2.trans ht.2⟩
      · exact intervalIntegral.integral_add
          (hmem (WithLp.ofLp p₁).snd ht) (hmem (WithLp.ofLp p₂).snd ht)
    rcases hp₁ with ⟨c₁, hc₁⟩
    rcases hp₂ with ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [Lp.coeFn_add (WithLp.ofLp p₁).fst (WithLp.ofLp p₂).fst,
      hc₁, hc₂, hadd_ant] with t hf h1 h2 hs
    change (((WithLp.ofLp p₁).fst + (WithLp.ofLp p₂).fst : Lp ℝ 2 Iμ) : ℝ → ℝ) t =
      (c₁ + c₂) + h1Antideriv ((WithLp.ofLp p₁).snd + (WithLp.ofLp p₂).snd) t
    rw [hf, Pi.add_apply, h1, h2, hs]
    ring
  smul_mem' r {p} hp := by
    have hsmul_ant : ∀ᵐ t ∂Iμ,
        h1Antideriv (r • (WithLp.ofLp p).snd) t = r * h1Antideriv (WithLp.ofLp p).snd t := by
      have hsmul : ∀ᵐ s ∂volume, s ∈ Set.Ioc (0 : ℝ) 1 →
          ((r • (WithLp.ofLp p).snd : Lp ℝ 2 Iμ) : ℝ → ℝ) s =
            r * ((WithLp.ofLp p).snd : ℝ → ℝ) s :=
        (ae_restrict_iff' measurableSet_Ioc).1 (Lp.coeFn_smul r (WithLp.ofLp p).snd)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp [h1Antideriv]
      refine (intervalIntegral.integral_congr_ae
        (f := ((r • (WithLp.ofLp p).snd : Lp ℝ 2 Iμ) : ℝ → ℝ))
        (g := fun s => r • ((WithLp.ofLp p).snd : ℝ → ℝ) s) ?_).trans ?_
      · filter_upwards [hsmul] with s hs hsu
        rw [Set.uIoc_of_le ht.1.le] at hsu
        simp only [smul_eq_mul]
        exact hs ⟨hsu.1, hsu.2.trans ht.2⟩
      · simp only [smul_eq_mul]
        exact intervalIntegral.integral_smul r ((WithLp.ofLp p).snd : ℝ → ℝ) (a := 0) (b := t)
    rcases hp with ⟨c, hc⟩
    refine ⟨r * c, ?_⟩
    filter_upwards [Lp.coeFn_smul r (WithLp.ofLp p).fst, hc, hsmul_ant] with t hf h1 hs
    change ((r • (WithLp.ofLp p).fst : Lp ℝ 2 Iμ) : ℝ → ℝ) t =
      r * c + h1Antideriv (r • (WithLp.ofLp p).snd) t
    rw [hf, Pi.smul_apply, smul_eq_mul, h1, hs]
    ring

abbrev H1 : Type := h1Submodule

theorem main :
    CompleteSpace H1 ∧
    ∀ (ρ : ℝ → ℝ), AEStronglyMeasurable ρ Iμ → (∃ M : ℝ, ∀ᵐ t ∂Iμ, |ρ t| ≤ M) →
      (∀ᵐ t ∂Iμ, ρ t ≤ 0) → (∫ t, ρ t ∂Iμ) < 0 →
      ∃! A : H1 →L[ℝ] H1,
        (∀ x y : H1,
          inner ℝ (A x) y =
            ∫ t, (((WithLp.ofLp x.1).snd : ℝ → ℝ) t * ((WithLp.ofLp y.1).snd : ℝ → ℝ) t -
              ρ t * ((WithLp.ofLp x.1).fst : ℝ → ℝ) t * ((WithLp.ofLp y.1).fst : ℝ → ℝ) t) ∂Iμ) ∧
        DenseRange A := by
  sorry

end OMA.S_mo_1685

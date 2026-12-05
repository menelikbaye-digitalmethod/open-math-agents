import FormalConjectures.Wikipedia.MontgomeryPairCorrelationConjecture

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1 of Montgomery's GUE pair correlation conjecture for zeta zeros
-- Credit: @Cameron-Lyons

/-!
# Zero-count inclusion-exclusion, `u = 1` gluing & rational-endpoint squeeze reduction for Montgomery's Pair Correlation Conjecture

We prove unconditionally:
1. **Bounded-set monotonicity & inclusion-exclusion for `Complex.zeroCountOn riemannZeta`**
   (`zeroCountOn_riemannZeta_mono`, `zeroCountOn_riemannZeta_union_inter`):
   Using `Bornology.IsBounded.finite_riemannZeta_zeros` and `finsum_mem_union_inter'`, proves that
   on bounded subsets of `ℂ`, `zeroCountOn riemannZeta` is monotone under set inclusion and
   satisfies `zeroCountOn ζ (A ∪ B) + zeroCountOn ζ (A ∩ B) = zeroCountOn ζ A + zeroCountOn ζ B`.
2. **Critical-line ordinate finiteness, interval monotonicity & inclusion-exclusion**
   (`criticalStrip_isBounded`, `finite_ordinate_support`, `zetaPairCorrelationCount_mono`,
   `zetaPairCorrelationCount_inclusion_exclusion`):
   Proves that `{γ₂ ∈ (0, T] | zetaCriticalZeroMultiplicity γ₂ ≠ 0}` is finite, that
   `zetaPairCorrelationCount T α₁ β₁ ≤ zetaPairCorrelationCount T α₂ β₂` whenever `1 < T`,
   `α₂ ≤ α₁`, and `β₁ ≤ β₂`, and that for `1 < T` and `α ≤ β ≤ γ`,
   `count(T, α, γ) + count(T, β, β) = count(T, α, β) + count(T, β, γ)`.
3. **Continuity & `[0, 1]`-Lipschitz integral bounds for `guePairKernel`**
   (`guePairKernel_continuous`, `guePairKernel_intervalIntegrable`, `gueIntegral_nonneg`,
   `gueIntegral_le_sub`):
   Establishes continuity, interval integrability, non-negativity, and `∫_a^b K ≤ b - a` for `a ≤ b`.
4. **Point-mass vanishing at `u = 1` & gluing across `q₁ < 1 < q₂`** (`point_mass_one_tendsto_zero`,
   `rat_endpoints_tendsto`):
   From `H1` alone, squeezing `[1, 1] ⊆ [1 - 1/(k+2), 1]` proves the normalized diagonal count at
   `u = 1` tends to `0`, gluing `H1` (`0 < q₁ < q₂ ≤ 1`, `q₁, q₂ : ℚ`) and `H2` (`1 ≤ q₁ < q₂`,
   `q₁, q₂ : ℚ`) across `u = 1` to establish Montgomery's conjecture for all rational `0 < q₁ < q₂`.
5. **`ε`-squeeze density transfer from `ℚ` to `ℝ`** (`main`):
   Bracketing `0 < q₁ < α < r₁ < r₂ < β < q₂` with rationals within `δ = min (ε/4) (min (α/2) ((β-α)/3))`
   upgrades rational-endpoint convergence to arbitrary real `0 < α < β`.
-/

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

theorem finite_support_analyticOrder_riemannZeta {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
  refine hS.finite_riemannZeta_zeros.subset (fun s ⟨hsS, hs_supp⟩ ↦ ⟨hsS, ?_⟩)
  by_contra hnz
  exact hs_supp (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hnz)

theorem zeroCountOn_riemannZeta_mono {A B : Set ℂ} (hAB : A ⊆ B) (hB : Bornology.IsBounded B) :
    Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B := by
  have hfinB := finite_support_analyticOrder_riemannZeta hB
  have hfinA : (A ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    hfinB.subset (Set.inter_subset_inter_left _ hAB)
  have hfinDiff : ((B \ A) ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    hfinB.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  have hunion : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  unfold Complex.zeroCountOn
  conv_rhs => rw [hunion]
  rw [finsum_mem_union' disjoint_sdiff_self_right hfinA hfinDiff]
  omega

theorem zeroCountOn_riemannZeta_union_inter {A B : Set ℂ}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Complex.zeroCountOn riemannZeta (A ∪ B) + Complex.zeroCountOn riemannZeta (A ∩ B) =
      Complex.zeroCountOn riemannZeta A + Complex.zeroCountOn riemannZeta B := by
  have hfinA := finite_support_analyticOrder_riemannZeta hA
  have hfinB := finite_support_analyticOrder_riemannZeta hB
  unfold Complex.zeroCountOn
  exact finsum_mem_union_inter' hfinA hfinB

theorem criticalStrip_isBounded (T : ℝ) :
    Bornology.IsBounded {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨1 + max T 0, fun s ⟨hre, him0, himT⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm := Complex.norm_le_abs_re_add_abs_im s
  have habs_re : |s.re| = 1 / 2 := by rw [hre]; norm_num
  have habs_im : |s.im| = s.im := abs_of_pos him0
  have him_le : s.im ≤ max T 0 := le_trans himT (le_max_left T 0)
  linarith

theorem finite_ordinate_support (T : ℝ) :
    ({γ ∈ Set.Ioc 0 T |
      MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ ≠ 0}).Finite := by
  let φ : ℝ → ℂ := fun γ ↦ (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hφ_inj : Function.Injective φ := by
    intro γ₁ γ₂ h
    have him := congrArg Complex.im h
    simpa [φ] using him
  have hfin_zeros := (criticalStrip_isBounded T).finite_riemannZeta_zeros
  have himg_sub : φ '' {γ ∈ Set.Ioc 0 T |
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ ≠ 0} ⊆
      {s ∈ {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} | riemannZeta s = 0} := by
    rintro s ⟨γ, ⟨hγ_Ioc, hγ_mult⟩, rfl⟩
    refine ⟨⟨by simp [φ], by simpa [φ] using hγ_Ioc⟩, ?_⟩
    by_contra hnz
    exact hγ_mult
      (MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity_eq_zero_of_ne_zero hnz)
  exact (hfin_zeros.subset himg_sub).of_finite_image hφ_inj.injOn

theorem finite_mul_ordinate_support (T : ℝ) (g : ℝ → ℕ) :
    (Set.Ioc 0 T ∩
      Function.support
        (fun γ ↦ MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g γ)).Finite := by
  refine (finite_ordinate_support T).subset (fun γ ⟨hγ_Ioc, hγ_supp⟩ ↦ ⟨hγ_Ioc, ?_⟩)
  intro hzero
  apply hγ_supp
  simp [hzero]

theorem finsum_ordinate_le {T : ℝ} {g₁ g₂ : ℝ → ℕ}
    (hle : ∀ γ ∈ Set.Ioc 0 T, g₁ γ ≤ g₂ γ) :
    (∑ᶠ γ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g₁ γ) ≤
      (∑ᶠ γ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g₂ γ) := by
  let d : ℝ → ℕ := fun γ ↦ g₂ γ - g₁ γ
  have hfin₁ := finite_mul_ordinate_support T g₁
  have hfin_d := finite_mul_ordinate_support T d
  have heq : (∑ᶠ γ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g₂ γ) =
      (∑ᶠ γ ∈ Set.Ioc 0 T,
        (MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g₁ γ +
         MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * d γ)) := by
    refine finsum_mem_congr rfl (fun γ hγ ↦ ?_)
    rw [← mul_add, Nat.add_sub_of_le (hle γ hγ)]
  rw [heq, finsum_mem_add_distrib' hfin₁ hfin_d]
  omega

theorem zetaPairCorrelationCount_mono {T α₁ β₁ α₂ β₂ : ℝ}
    (hT : 1 < T) (hα : α₂ ≤ α₁) (hβ : β₁ ≤ β₂) :
    MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T α₁ β₁ ≤
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T α₂ β₂ := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hα_div : 2 * Real.pi * α₂ / Real.log T ≤ 2 * Real.pi * α₁ / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα hpi) hlog.le
  have hβ_div : 2 * Real.pi * β₁ / Real.log T ≤ 2 * Real.pi * β₂ / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ hpi) hlog.le
  unfold MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount
  refine finsum_ordinate_le (fun γ₂ _ ↦ ?_)
  refine zeroCountOn_riemannZeta_mono ?_ ?_
  · rintro s ⟨hre, him, hlo, hhi⟩
    exact ⟨hre, him, hα_div.trans hlo, hhi.trans hβ_div⟩
  · refine (criticalStrip_isBounded T).subset ?_
    rintro s ⟨hre, him, _, _⟩
    exact ⟨hre, him⟩

theorem zetaPairCorrelationCount_inclusion_exclusion {T α β γ : ℝ}
    (hT : 1 < T) (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T α γ +
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T β β =
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T α β +
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T β γ := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hαβ_div : 2 * Real.pi * α / Real.log T ≤ 2 * Real.pi * β / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαβ hpi) hlog.le
  have hβγ_div : 2 * Real.pi * β / Real.log T ≤ 2 * Real.pi * γ / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβγ hpi) hlog.le
  unfold MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount
  let S (a b γ₂ : ℝ) : Set ℂ :=
    {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
      2 * Real.pi * a / Real.log T ≤ s.im - γ₂ ∧
      s.im - γ₂ ≤ 2 * Real.pi * b / Real.log T}
  have hS_bdd : ∀ a b γ₂ : ℝ, Bornology.IsBounded (S a b γ₂) := fun a b γ₂ ↦
    (criticalStrip_isBounded T).subset (fun s hs ↦ ⟨hs.1, hs.2.1⟩)
  have hunion : ∀ γ₂ : ℝ, S α β γ₂ ∪ S β γ γ₂ = S α γ γ₂ := by
    intro γ₂
    ext s
    simp only [S, Set.mem_union, Set.mem_setOf]
    constructor
    · rintro (⟨hre, him, h1, h2⟩ | ⟨hre, him, h1, h2⟩)
      · exact ⟨hre, him, h1, h2.trans hβγ_div⟩
      · exact ⟨hre, him, hαβ_div.trans h1, h2⟩
    · rintro ⟨hre, him, h1, h2⟩
      rcases le_total (s.im - γ₂) (2 * Real.pi * β / Real.log T) with hle | hge
      · exact Or.inl ⟨hre, him, h1, hle⟩
      · exact Or.inr ⟨hre, him, hge, h2⟩
  have hinter : ∀ γ₂ : ℝ, S α β γ₂ ∩ S β γ γ₂ = S β β γ₂ := by
    intro γ₂
    ext s
    simp only [S, Set.mem_inter_iff, Set.mem_setOf]
    constructor
    · rintro ⟨⟨hre, him, _, h2⟩, ⟨_, _, h3, _⟩⟩
      exact ⟨hre, him, h3, h2⟩
    · rintro ⟨hre, him, h1, h2⟩
      exact ⟨⟨hre, him, hαβ_div.trans h1, h2⟩, ⟨hre, him, h1, h2.trans hβγ_div⟩⟩
  have hfin_αγ := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S α γ γ₂))
  have hfin_ββ := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S β β γ₂))
  have hfin_αβ := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S α β γ₂))
  have hfin_βγ := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S β γ γ₂))
  change (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
        Complex.zeroCountOn riemannZeta (S α γ γ₂)) +
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
        Complex.zeroCountOn riemannZeta (S β β γ₂)) =
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
        Complex.zeroCountOn riemannZeta (S α β γ₂)) +
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
        Complex.zeroCountOn riemannZeta (S β γ γ₂))
  rw [← finsum_mem_add_distrib' hfin_αγ hfin_ββ, ← finsum_mem_add_distrib' hfin_αβ hfin_βγ]
  refine finsum_mem_congr rfl (fun γ₂ _ ↦ ?_)
  rw [← mul_add, ← mul_add, ← hunion γ₂, ← hinter γ₂,
    zeroCountOn_riemannZeta_union_inter (hS_bdd α β γ₂) (hS_bdd β γ γ₂)]

theorem guePairKernel_continuous :
    Continuous MontgomeryPairCorrelationConjecture.guePairKernel := by
  unfold MontgomeryPairCorrelationConjecture.guePairKernel
  exact continuous_const.sub ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)

theorem guePairKernel_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable MontgomeryPairCorrelationConjecture.guePairKernel MeasureTheory.volume a b :=
  guePairKernel_continuous.intervalIntegrable a b

theorem gueIntegral_nonneg {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ∫ u in a..b, MontgomeryPairCorrelationConjecture.guePairKernel u :=
  intervalIntegral.integral_nonneg hab
    (fun u _ ↦ (MontgomeryPairCorrelationConjecture.guePairKernel_even_and_mem_Icc u).2.1)

theorem gueIntegral_le_sub {a b : ℝ} (hab : a ≤ b) :
    (∫ u in a..b, MontgomeryPairCorrelationConjecture.guePairKernel u) ≤ b - a := by
  have hmono := intervalIntegral.integral_mono hab
    (guePairKernel_intervalIntegrable a b) intervalIntegrable_const
    (fun u ↦ (MontgomeryPairCorrelationConjecture.guePairKernel_even_and_mem_Icc u).2.2)
  simpa using hmono

/-- Sub-unit rational microscopic regime (`0 < q₁ < q₂ ≤ 1`, `q₁, q₂ : ℚ`) of Montgomery's Pair
Correlation Conjecture under `RiemannHypothesis`. -/
def H1 : Prop :=
  RiemannHypothesis →
    ∀ (q₁ q₂ : ℚ), 0 < q₁ → q₁ < q₂ → q₂ ≤ 1 →
      Filter.Tendsto
        (fun T : ℝ ↦
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) /
            ((T / (2 * Real.pi)) * Real.log T))
        Filter.atTop
        (nhds (∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u))

/-- Super-unit rational bulk regime (`1 ≤ q₁ < q₂`, `q₁, q₂ : ℚ`) of Montgomery's Pair Correlation
Conjecture under `RiemannHypothesis`. -/
def H2 : Prop :=
  RiemannHypothesis →
    ∀ (q₁ q₂ : ℚ), 1 ≤ q₁ → q₁ < q₂ →
      Filter.Tendsto
        (fun T : ℝ ↦
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) /
            ((T / (2 * Real.pi)) * Real.log T))
        Filter.atTop
        (nhds (∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u))

theorem point_mass_one_tendsto_zero (h1 : H1) (hRH : RiemannHypothesis) :
    Filter.Tendsto
      (fun T : ℝ ↦
        (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 1 : ℝ) /
          ((T / (2 * Real.pi)) * Real.log T))
      Filter.atTop
      (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt_one : max (1 / 2 : ℝ) (1 - ε / 2) < (1 : ℝ) :=
    max_lt (by norm_num) (by linarith)
  obtain ⟨r, hr_gt, hr_lt1⟩ := exists_rat_btwn hlt_one
  have hr_pos : (0 : ℚ) < r := by
    have hhalf : (1 / 2 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr_gt
    exact_mod_cast (by linarith : (0 : ℝ) < (r : ℝ))
  have hr_lt1_q : r < 1 := by exact_mod_cast hr_lt1
  have hr_close : 1 - (r : ℝ) < ε / 2 := by
    have h := lt_of_le_of_lt (le_max_right (1 / 2 : ℝ) (1 - ε / 2)) hr_gt
    linarith
  have htend := h1 hRH r 1 hr_pos hr_lt1_q le_rfl
  rw [Metric.tendsto_nhds] at htend
  have hev_tend := htend (ε / 2) (by positivity)
  have hev_T : ∀ᶠ T : ℝ in Filter.atTop, (2 : ℝ) ≤ T := Filter.Ici_mem_atTop 2
  refine (hev_tend.and hev_T).mono (fun T ⟨hdist, hT2⟩ ↦ ?_)
  have hT1 : 1 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos hT1
  have hden_pos : 0 < (T / (2 * Real.pi)) * Real.log T := by
    have hpi : 0 < 2 * Real.pi := by positivity
    positivity
  have hcnt_le :
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 1 ≤
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (r : ℝ) 1 :=
    zetaPairCorrelationCount_mono hT1 hr_lt1.le le_rfl
  have hrat_nonneg :
      0 ≤ (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 1 : ℝ) /
        ((T / (2 * Real.pi)) * Real.log T) :=
    div_nonneg (Nat.cast_nonneg _) hden_pos.le
  have hrat_le :
      (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 1 : ℝ) /
          ((T / (2 * Real.pi)) * Real.log T) ≤
        (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (r : ℝ) 1 : ℝ) /
          ((T / (2 * Real.pi)) * Real.log T) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcnt_le) hden_pos.le
  rw [Real.dist_eq] at hdist ⊢
  have hint_le : (∫ u in (r : ℝ)..(1 : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) ≤
      1 - (r : ℝ) :=
    gueIntegral_le_sub hr_lt1.le
  have hub := (abs_lt.mp hdist).2
  rw [sub_zero, abs_of_nonneg hrat_nonneg]
  linarith

theorem rat_endpoints_tendsto (h1 : H1) (h2 : H2) (hRH : RiemannHypothesis) :
    ∀ (q₁ q₂ : ℚ), 0 < q₁ → q₁ < q₂ →
      Filter.Tendsto
        (fun T : ℝ ↦
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) /
            ((T / (2 * Real.pi)) * Real.log T))
        Filter.atTop
        (nhds (∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u)) := by
  intro q₁ q₂ hq₁_pos hq₁₂
  by_cases hq₂_le1 : q₂ ≤ 1
  · exact h1 hRH q₁ q₂ hq₁_pos hq₁₂ hq₂_le1
  · by_cases hq₁_ge1 : 1 ≤ q₁
    · exact h2 hRH q₁ q₂ hq₁_ge1 hq₁₂
    · push Not at hq₂_le1 hq₁_ge1
      have ht_left := h1 hRH q₁ 1 hq₁_pos hq₁_ge1 le_rfl
      have ht_right := h2 hRH 1 q₂ le_rfl hq₂_le1
      have ht_pt := point_mass_one_tendsto_zero h1 hRH
      have ht_comb := (ht_left.add ht_right).sub ht_pt
      have hint_eq :
          (∫ u in (q₁ : ℝ)..(1 : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) +
              (∫ u in (1 : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) - 0 =
            ∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u := by
        rw [sub_zero, intervalIntegral.integral_add_adjacent_intervals
          (guePairKernel_intervalIntegrable (q₁ : ℝ) 1)
          (guePairKernel_intervalIntegrable 1 (q₂ : ℝ))]
      rw [show ((1 : ℚ) : ℝ) = (1 : ℝ) by norm_num] at ht_comb
      rw [hint_eq] at ht_comb
      refine ht_comb.congr' ?_
      refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop (2 : ℝ)) (fun T hT2 ↦ ?_)
      have hT1 : 1 < T := lt_of_lt_of_le one_lt_two (Set.mem_Ici.mp hT2)
      have hhq₁ : (q₁ : ℝ) ≤ 1 := by exact_mod_cast hq₁_ge1.le
      have hhq₂ : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_le1.le
      have hie := zetaPairCorrelationCount_inclusion_exclusion hT1 hhq₁ hhq₂
      have hie_real :
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) +
              (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 1 : ℝ) =
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) 1 : ℝ) +
              (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (q₂ : ℝ) : ℝ) := by
        exact_mod_cast hie
      have hnum :
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) =
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) 1 : ℝ) +
              (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (q₂ : ℝ) : ℝ) -
              (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 1 : ℝ) := by
        linarith
      rw [hnum]
      ring

theorem main :
    H1 → H2 →
      type_of% @MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture := by
  intro h1 h2 hRH α β hα hαβ
  have hrat := rat_endpoints_tendsto h1 h2 hRH
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (ε / 4) (min (α / 2) ((β - α) / 3))
  have hδ_pos : 0 < δ :=
    lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_α : δ ≤ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_gap : δ ≤ (β - α) / 3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (by linarith : α - δ < α)
  obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_rat_btwn (by linarith : α < α + δ)
  obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_rat_btwn (by linarith : β - δ < β)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (by linarith : β < β + δ)
  have hq₁_pos : 0 < q₁ := by exact_mod_cast (by linarith : (0 : ℝ) < (q₁ : ℝ))
  have hr₁_pos : 0 < r₁ := by exact_mod_cast (by linarith : (0 : ℝ) < (r₁ : ℝ))
  have hr₁₂ : r₁ < r₂ := by exact_mod_cast (by linarith : (r₁ : ℝ) < (r₂ : ℝ))
  have hq₁₂ : q₁ < q₂ := by exact_mod_cast (by linarith : (q₁ : ℝ) < (q₂ : ℝ))
  have ht_in := hrat r₁ r₂ hr₁_pos hr₁₂
  have ht_out := hrat q₁ q₂ hq₁_pos hq₁₂
  rw [Metric.tendsto_nhds] at ht_in ht_out
  have hev_in := ht_in (ε / 2) (by positivity)
  have hev_out := ht_out (ε / 2) (by positivity)
  have hev_T : ∀ᶠ T : ℝ in Filter.atTop, (2 : ℝ) ≤ T := Filter.Ici_mem_atTop 2
  refine ((hev_in.and hev_out).and hev_T).mono (fun T ⟨⟨hdist_in, hdist_out⟩, hT2⟩ ↦ ?_)
  have hT1 : 1 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos hT1
  have hden_pos : 0 < (T / (2 * Real.pi)) * Real.log T := by
    have hpi : 0 < 2 * Real.pi := by positivity
    positivity
  have hcnt_lo :
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (r₁ : ℝ) (r₂ : ℝ) ≤
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T α β :=
    zetaPairCorrelationCount_mono hT1 hr₁_gt.le hr₂_lt.le
  have hcnt_hi :
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T α β ≤
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) :=
    zetaPairCorrelationCount_mono hT1 hq₁_lt.le hq₂_gt.le
  have hR_lo :
      (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (r₁ : ℝ) (r₂ : ℝ) : ℝ) /
          ((T / (2 * Real.pi)) * Real.log T) ≤
        (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T α β : ℝ) /
          ((T / (2 * Real.pi)) * Real.log T) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcnt_lo) hden_pos.le
  have hR_hi :
      (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T α β : ℝ) /
          ((T / (2 * Real.pi)) * Real.log T) ≤
        (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) /
          ((T / (2 * Real.pi)) * Real.log T) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcnt_hi) hden_pos.le
  have hint_in_split :
      (∫ u in α..β, MontgomeryPairCorrelationConjecture.guePairKernel u) =
        (∫ u in α..(r₁ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) +
          ((∫ u in (r₁ : ℝ)..(r₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) +
            (∫ u in (r₂ : ℝ)..β, MontgomeryPairCorrelationConjecture.guePairKernel u)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (guePairKernel_intervalIntegrable (r₁ : ℝ) (r₂ : ℝ))
          (guePairKernel_intervalIntegrable (r₂ : ℝ) β),
        intervalIntegral.integral_add_adjacent_intervals
          (guePairKernel_intervalIntegrable α (r₁ : ℝ))
          (guePairKernel_intervalIntegrable (r₁ : ℝ) β)]
  have hint_out_split :
      (∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) =
        (∫ u in (q₁ : ℝ)..α, MontgomeryPairCorrelationConjecture.guePairKernel u) +
          ((∫ u in α..β, MontgomeryPairCorrelationConjecture.guePairKernel u) +
            (∫ u in β..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (guePairKernel_intervalIntegrable α β)
          (guePairKernel_intervalIntegrable β (q₂ : ℝ)),
        intervalIntegral.integral_add_adjacent_intervals
          (guePairKernel_intervalIntegrable (q₁ : ℝ) α)
          (guePairKernel_intervalIntegrable α (q₂ : ℝ))]
  have hb1 := gueIntegral_le_sub hr₁_gt.le
  have hb2 := gueIntegral_le_sub hr₂_lt.le
  have hb3 := gueIntegral_le_sub hq₁_lt.le
  have hb4 := gueIntegral_le_sub hq₂_gt.le
  rw [Real.dist_eq] at hdist_in hdist_out ⊢
  have hin_lo := (abs_lt.mp hdist_in).1
  have hout_hi := (abs_lt.mp hdist_out).2
  rw [abs_lt]
  constructor <;> linarith

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

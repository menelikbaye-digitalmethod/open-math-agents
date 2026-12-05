import OMAStatements.S_mo_260860
import Mathlib

namespace OMA.MO260860Proof

open OMA.S_mo_260860 Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-! ### 1. Elementary calculus, positivity, and Grönwall uniqueness lemmas -/

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) : f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hderiv
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have h0 : f b - f a = 0 := by
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      exact this
    linarith

private lemma le_of_hasDerivAt_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, ∃ d, HasDerivAt f d x ∧ d ≤ 0) : f b ≤ f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · choose d hd hdle using hderiv
    let d' : ℝ → ℝ := fun x => if hx : x ∈ Set.Ioo a b then d x hx else 0
    have hd' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (d' x) x := by
      intro x hx
      dsimp only [d']
      rw [dif_pos hx]
      exact hd x hx
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f d' hlt hcont hd'
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hdc : d' c ≤ 0 := by
      dsimp only [d']
      rw [dif_pos hc]
      exact hdle c hc
    have hdiv : (f b - f a) / (b - a) ≤ 0 := hslope ▸ hdc
    have hsub : f b - f a ≤ 0 := (div_nonpos_iff.mp hdiv).elim
      (fun h => by linarith) (fun h => h.1)
    linarith

private lemma positivity_of_ode {L κ : ℝ} {q y z : ℝ → ℝ}
    (hL : 0 < L) (hκ : 0 < κ)
    (hq : ∀ s ∈ Set.Ioo 0 L, 0 < q s)
    (hy_cont : ContinuousOn y (Set.Icc 0 L))
    (hz_cont : ContinuousOn z (Set.Icc 0 L))
    (hy_deriv : ∀ s ∈ Set.Ioo 0 L, HasDerivAt y (z s) s)
    (hz_deriv : ∀ s ∈ Set.Ioo 0 L, HasDerivAt z (q s * y s) s)
    (hy0 : y 0 = 1) (hz0 : z 0 = κ) :
    1 ≤ y L ∧ κ ≤ z L := by
  have hy_pos : ∀ s ∈ Set.Icc 0 L, 0 < y s := by
    by_contra h
    push Not at h
    obtain ⟨s₁, hs₁, hys₁⟩ := h
    let S : Set ℝ := Set.Icc 0 L ∩ y ⁻¹' Set.Iic 0
    have hS_ne : S.Nonempty := ⟨s₁, hs₁, hys₁⟩
    have hS_closed : IsClosed S :=
      hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_compact.sInf_mem hS_ne
    have hs₀_Icc : s₀ ∈ Set.Icc 0 L := hs₀_mem.1
    have hys₀ : y s₀ ≤ 0 := hs₀_mem.2
    have hs₀_pos : 0 < s₀ := by
      rcases eq_or_lt_of_le hs₀_Icc.1 with h0 | hpos
      · exfalso
        rw [← h0, hy0] at hys₀
        linarith
      · exact hpos
    have hy_pos_lt : ∀ t ∈ Set.Ioo 0 s₀, 0 < y t := by
      intro t ht
      by_contra hle
      push Not at hle
      have htS : t ∈ S := ⟨⟨ht.1.le, le_trans ht.2.le hs₀_Icc.2⟩, hle⟩
      have := csInf_le hS_compact.bddBelow htS
      linarith [ht.2]
    have hz_pos_lt : ∀ t ∈ Set.Ioo 0 s₀, κ < z t := by
      intro t ht
      have htL : t ≤ L := le_trans ht.2.le hs₀_Icc.2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope z (fun x => q x * y x) ht.1
        (hz_cont.mono (Set.Icc_subset_Icc_right htL))
        (fun x hx => hz_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 htL⟩)
      have hc_mem : c ∈ Set.Ioo 0 s₀ := ⟨hc.1, lt_trans hc.2 ht.2⟩
      have hc_L : c ∈ Set.Ioo 0 L := ⟨hc.1, lt_of_lt_of_le hc_mem.2 hs₀_Icc.2⟩
      have hprod : 0 < q c * y c := mul_pos (hq c hc_L) (hy_pos_lt c hc_mem)
      have hdiv : 0 < (z t - z 0) / (t - 0) := hslope ▸ hprod
      have hsub : 0 < z t - z 0 := by
        have := (div_pos_iff_of_pos_right (sub_pos.mpr ht.1)).mp hdiv
        exact this
      linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y z hs₀_pos
      (hy_cont.mono (Set.Icc_subset_Icc_right hs₀_Icc.2))
      (fun x hx => hy_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 hs₀_Icc.2⟩)
    have hzc : 0 < z c := lt_trans hκ (hz_pos_lt c hc)
    have hdiv : 0 < (y s₀ - y 0) / (s₀ - 0) := hslope ▸ hzc
    have hsub : 0 < y s₀ - y 0 := (div_pos_iff_of_pos_right (sub_pos.mpr hs₀_pos)).mp hdiv
    linarith
  have hz_gt : ∀ t ∈ Set.Ioc 0 L, κ < z t := by
    intro t ht
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope z (fun x => q x * y x) ht.1
      (hz_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun x hx => hz_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
    have hcL : c ∈ Set.Ioo 0 L := ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩
    have hprod : 0 < q c * y c := mul_pos (hq c hcL) (hy_pos c ⟨hcL.1.le, hcL.2.le⟩)
    have hdiv : 0 < (z t - z 0) / (t - 0) := hslope ▸ hprod
    have hsub : 0 < z t - z 0 := (div_pos_iff_of_pos_right (sub_pos.mpr ht.1)).mp hdiv
    linarith
  have hzL : κ ≤ z L := (hz_gt L ⟨hL, le_rfl⟩).le
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y z hL hy_cont hy_deriv
  have hzc : 0 < z c := lt_trans hκ (hz_gt c ⟨hc.1, hc.2.le⟩)
  have hdiv : 0 < (y L - y 0) / (L - 0) := hslope ▸ hzc
  have hsub : 0 < y L - y 0 := (div_pos_iff_of_pos_right (sub_pos.mpr hL)).mp hdiv
  exact ⟨by linarith, hzL⟩

private lemma gronwall_ode_unique {L Q : ℝ} {q y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (hL : 0 < L) (hQ : 0 ≤ Q)
    (hq : ∀ s ∈ Set.Ioo 0 L, |q s| ≤ Q)
    (hy₁_cont : ContinuousOn y₁ (Set.Icc 0 L))
    (hz₁_cont : ContinuousOn z₁ (Set.Icc 0 L))
    (hy₂_cont : ContinuousOn y₂ (Set.Icc 0 L))
    (hz₂_cont : ContinuousOn z₂ (Set.Icc 0 L))
    (hy₁_deriv : ∀ s ∈ Set.Ioo 0 L, HasDerivAt y₁ (z₁ s) s)
    (hz₁_deriv : ∀ s ∈ Set.Ioo 0 L, HasDerivAt z₁ (q s * y₁ s) s)
    (hy₂_deriv : ∀ s ∈ Set.Ioo 0 L, HasDerivAt y₂ (z₂ s) s)
    (hz₂_deriv : ∀ s ∈ Set.Ioo 0 L, HasDerivAt z₂ (q s * y₂ s) s)
    (hy0 : y₁ 0 = y₂ 0) (hz0 : z₁ 0 = z₂ 0) :
    y₁ L = y₂ L ∧ z₁ L = z₂ L := by
  let w : ℝ → ℝ := fun s => y₁ s - y₂ s
  let v : ℝ → ℝ := fun s => z₁ s - z₂ s
  let E : ℝ → ℝ := fun s => (w s) ^ 2 + (v s) ^ 2
  let K : ℝ := 1 + Q
  let Φ : ℝ → ℝ := fun s => Real.exp (-K * s) * E s
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 L) := by
    refine Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      |>.mul ?_
    exact ((hy₁_cont.sub hy₂_cont).pow 2).add ((hz₁_cont.sub hz₂_cont).pow 2)
  have hΦ_deriv : ∀ s ∈ Set.Ioo 0 L, ∃ d, HasDerivAt Φ d s ∧ d ≤ 0 := by
    intro s hs
    have hw : HasDerivAt w (v s) s := (hy₁_deriv s hs).sub (hy₂_deriv s hs)
    have hv : HasDerivAt v (q s * w s) s :=
      ((hz₁_deriv s hs).sub (hz₂_deriv s hs)).congr_deriv (by dsimp [w]; ring)
    have hE : HasDerivAt E (2 * w s * v s * (1 + q s)) s := by
      have hw2 : HasDerivAt (fun t => (w t) ^ 2) (2 * w s * v s) s :=
        ((hasDerivAt_pow 2 (w s)).comp s hw).congr_deriv (by ring)
      have hv2 : HasDerivAt (fun t => (v t) ^ 2) (2 * v s * (q s * w s)) s :=
        ((hasDerivAt_pow 2 (v s)).comp s hv).congr_deriv (by ring)
      exact (hw2.add hv2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun t => Real.exp (-K * t)) (Real.exp (-K * s) * (-K)) s := by
      have hlin : HasDerivAt (fun t => -K * t) (-K) s :=
        ((hasDerivAt_id s).const_mul (-K)).congr_deriv (by ring)
      exact hlin.exp
    refine ⟨Real.exp (-K * s) * (2 * w s * v s * (1 + q s) - K * E s), ?_, ?_⟩
    · exact (hexp.mul hE).congr_deriv (by ring)
    · apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have h1q : |1 + q s| ≤ K := by
        calc |1 + q s| ≤ |1| + |q s| := abs_add_le 1 (q s)
          _ = 1 + |q s| := by simp
          _ ≤ 1 + Q := add_le_add le_rfl (hq s hs)
      have hK_nonneg : 0 ≤ K := by linarith
      have h2wv : 2 * |w s| * |v s| ≤ E s := by
        dsimp [E]
        have hsq : 0 ≤ (|w s| - |v s|) ^ 2 := sq_nonneg _
        have hw_sq : |w s| ^ 2 = (w s) ^ 2 := sq_abs _
        have hv_sq : |v s| ^ 2 = (v s) ^ 2 := sq_abs _
        nlinarith
      have hprod : 2 * w s * v s * (1 + q s) ≤ K * E s := by
        calc 2 * w s * v s * (1 + q s)
            ≤ |2 * w s * v s * (1 + q s)| := le_abs_self _
          _ = 2 * |w s| * |v s| * |1 + q s| := by
              simp [abs_mul]
          _ ≤ E s * K := by
              exact mul_le_mul h2wv h1q (abs_nonneg _) (by dsimp [E]; positivity)
          _ = K * E s := mul_comm _ _
      linarith
  have hΦ_le : Φ L ≤ Φ 0 := le_of_hasDerivAt_nonpos hL.le hΦ_cont hΦ_deriv
  have hΦ0 : Φ 0 = 0 := by
    simp [Φ, E, w, v, hy0, hz0]
  rw [hΦ0] at hΦ_le
  have hEL_le : E L ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := mul_pos (Real.exp_pos (-K * L)) hpos
    dsimp [Φ] at hΦ_le
    linarith
  have hwL : w L = 0 := by
    have : (w L) ^ 2 ≤ 0 := by
      dsimp [E] at hEL_le
      nlinarith [sq_nonneg (v L)]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  have hvL : v L = 0 := by
    have : (v L) ^ 2 ≤ 0 := by
      dsimp [E] at hEL_le
      nlinarith [sq_nonneg (w L)]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  exact ⟨sub_eq_zero.mp hwL, sub_eq_zero.mp hvL⟩

/-! ### 2. Compact support and boundary reduction for admissible `κ` -/

private lemma exists_support_and_bound {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_supp : HasCompactSupport u) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ (∀ x, M ≤ |x| → u x = 0) ∧ (∀ x, |u x| ≤ C) := by
  have hbdd : Bornology.IsBounded (tsupport u) := hu_supp.isCompact.isBounded
  obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hbdd
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hsupp : ∀ x, M ≤ |x| → u x = 0 := by
    intro x hx
    by_contra hux
    have hx_mem : x ∈ tsupport u := subset_tsupport u hux
    have hx_ball : x ∈ Metric.closedBall (0 : ℝ) M₀ := hM₀ hx_mem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx_ball
    have : M₀ < M := by dsimp [M]; linarith [le_max_left M₀ 0]
    linarith
  have hIcc_ne : (Set.Icc (-M) M).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
    (hu_cont.abs.continuousOn : ContinuousOn (fun x => |u x|) (Set.Icc (-M) M))
  let C : ℝ := max |u x₀| 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ x, |u x| ≤ C := by
    intro x
    by_cases hx : M ≤ |x|
    · rw [hsupp x hx, abs_zero]
      exact hC_pos.le
    · push Not at hx
      have hx_Icc : x ∈ Set.Icc (-M) M := by
        rw [abs_lt] at hx
        exact ⟨hx.1.le, hx.2.le⟩
      exact le_trans (hx₀ hx_Icc) (le_max_left _ _)
  exact ⟨M, C, hM_pos, hC_pos, hsupp, hbound⟩

private lemma admissible_to_ivp {u : ℝ → ℝ} {M κ : ℝ}
    (hM : 0 < M) (hsupp : ∀ x, M ≤ |x| → u x = 0) (hκ : Admissible u κ) :
    ∃ y z : ℝ → ℝ,
      Continuous y ∧ Continuous z ∧
      (∀ s, HasDerivAt y (z s) s) ∧
      (∀ s, HasDerivAt z ((u (M - s) + κ ^ 2) * y s) s) ∧
      y 0 = 1 ∧ z 0 = κ ∧ z (2 * M) + κ * y (2 * M) = 0 := by
  obtain ⟨hκ_pos, ψ, hψ_cd, hode, ⟨R₁, hR₁⟩, ⟨R₂, α, hR₂⟩⟩ := hκ
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by norm_num)
  have hψ'_cd : ContDiff ℝ 1 (deriv ψ) := by
    have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
    rw [h2] at hψ_cd
    exact (contDiff_succ_iff_deriv.mp hψ_cd).2.2
  have hψ'_diff : Differentiable ℝ (deriv ψ) := hψ'_cd.differentiable (by norm_num)
  have hode' : ∀ x, deriv (deriv ψ) x = (u x + κ ^ 2) * ψ x := by
    intro x
    linarith [hode x]
  -- On [M, ∞), g(x) = exp(-κ x) * (ψ'(x) + κ ψ(x)) has derivative 0 and vanishes for large x
  let gR : ℝ → ℝ := fun x => Real.exp (-κ * x) * (deriv ψ x + κ * ψ x)
  have hgR_deriv : ∀ x, HasDerivAt gR
      (Real.exp (-κ * x) * (deriv (deriv ψ) x - κ ^ 2 * ψ x)) x := by
    intro x
    have hexp : HasDerivAt (fun t => Real.exp (-κ * t)) (Real.exp (-κ * x) * (-κ)) x := by
      have hlin : HasDerivAt (fun t => -κ * t) (-κ) x :=
        ((hasDerivAt_id x).const_mul (-κ)).congr_deriv (by ring)
      exact hlin.exp
    have hsum : HasDerivAt (fun t => deriv ψ t + κ * ψ t)
        (deriv (deriv ψ) x + κ * deriv ψ x) x :=
      (hψ'_diff x).hasDerivAt.add (((hψ_diff x).hasDerivAt).const_mul κ)
    exact (hexp.mul hsum).congr_deriv (by ring)
  have hgR_zero_on : ∀ x, M ≤ x → gR x = 0 := by
    intro x hx
    let X : ℝ := max (max M R₁) x + 1
    have hxX : x ≤ X := by
      dsimp [X]
      linarith [le_max_right (max M R₁) x]
    have hR₁X : R₁ < X := by
      dsimp [X]
      linarith [le_trans (le_max_right M R₁) (le_max_left (max M R₁) x)]
    have hgR_eq : gR X = gR x := by
      apply eq_of_hasDerivAt_zero hxX
      · exact (continuous_iff_continuousAt.mpr fun t => (hgR_deriv t).continuousAt).continuousOn
      · intro t ht
        have htM : M ≤ |t| := by
          have : M ≤ t := le_trans hx ht.1.le
          rw [abs_of_nonneg (le_trans hM.le this)]
          exact this
        have hu0 : u t = 0 := hsupp t htM
        exact (hgR_deriv t).congr_deriv (by rw [hode' t, hu0]; ring)
    have hψ_ev : ψ =ᶠ[𝓝 X] fun t => Real.exp (-κ * t) := by
      filter_upwards [Ioi_mem_nhds hR₁X] with t ht
      exact hR₁ t ht.le
    have hψX : ψ X = Real.exp (-κ * X) := hR₁ X hR₁X.le
    have hψ'X : deriv ψ X = -κ * Real.exp (-κ * X) := by
      rw [hψ_ev.deriv_eq]
      have hlin : HasDerivAt (fun t => -κ * t) (-κ) X :=
        ((hasDerivAt_id X).const_mul (-κ)).congr_deriv (by ring)
      simpa [mul_comm] using hlin.exp.deriv
    have hgRX : gR X = 0 := by
      dsimp [gR]
      rw [hψX, hψ'X]
      ring
    linarith
  have hψ'_plus : ∀ x, M ≤ x → deriv ψ x + κ * ψ x = 0 := by
    intro x hx
    have h := hgR_zero_on x hx
    dsimp [gR] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
  -- Now hR(x) = exp(κ x) * ψ(x) is constant = 1 on [M, ∞)
  let hR : ℝ → ℝ := fun x => Real.exp (κ * x) * ψ x
  have hhR_deriv : ∀ x, HasDerivAt hR (Real.exp (κ * x) * (deriv ψ x + κ * ψ x)) x := by
    intro x
    have hexp : HasDerivAt (fun t => Real.exp (κ * t)) (Real.exp (κ * x) * κ) x := by
      have hlin : HasDerivAt (fun t => κ * t) κ x :=
        ((hasDerivAt_id x).const_mul κ).congr_deriv (by ring)
      exact hlin.exp
    exact (hexp.mul (hψ_diff x).hasDerivAt).congr_deriv (by ring)
  have hψM : ψ M = Real.exp (-κ * M) := by
    let X : ℝ := max M R₁ + 1
    have hMX : M ≤ X := by dsimp [X]; linarith [le_max_left M R₁]
    have hR₁X : R₁ ≤ X := by dsimp [X]; linarith [le_max_right M R₁]
    have hh_eq : hR X = hR M := by
      apply eq_of_hasDerivAt_zero hMX
      · exact (continuous_iff_continuousAt.mpr fun t => (hhR_deriv t).continuousAt).continuousOn
      · intro t ht
        exact (hhR_deriv t).congr_deriv (by rw [hψ'_plus t ht.1.le, mul_zero])
    have hhX : hR X = 1 := by
      dsimp [hR]
      rw [hR₁ X hR₁X, ← Real.exp_add]
      simp
    have hhM : Real.exp (κ * M) * ψ M = 1 := by
      dsimp [hR] at hh_eq hhX
      linarith
    calc ψ M = Real.exp (-κ * M) * (Real.exp (κ * M) * ψ M) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
      _ = Real.exp (-κ * M) := by rw [hhM, mul_one]
  have hψ'M : deriv ψ M = -κ * Real.exp (-κ * M) := by
    have := hψ'_plus M le_rfl
    rw [hψM] at this
    linarith
  -- On (-∞, -M], gL(x) = exp(κ x) * (ψ'(x) - κ ψ(x)) has derivative 0 and vanishes for very negative x
  let gL : ℝ → ℝ := fun x => Real.exp (κ * x) * (deriv ψ x - κ * ψ x)
  have hgL_deriv : ∀ x, HasDerivAt gL
      (Real.exp (κ * x) * (deriv (deriv ψ) x - κ ^ 2 * ψ x)) x := by
    intro x
    have hexp : HasDerivAt (fun t => Real.exp (κ * t)) (Real.exp (κ * x) * κ) x := by
      have hlin : HasDerivAt (fun t => κ * t) κ x :=
        ((hasDerivAt_id x).const_mul κ).congr_deriv (by ring)
      exact hlin.exp
    have hsub : HasDerivAt (fun t => deriv ψ t - κ * ψ t)
        (deriv (deriv ψ) x - κ * deriv ψ x) x :=
      (hψ'_diff x).hasDerivAt.sub (((hψ_diff x).hasDerivAt).const_mul κ)
    exact (hexp.mul hsub).congr_deriv (by ring)
  have hψ_negM : deriv ψ (-M) = κ * ψ (-M) := by
    let X : ℝ := min (-M) R₂ - 1
    have hXM : X ≤ -M := by dsimp [X]; linarith [min_le_left (-M) R₂]
    have hXR₂ : X < R₂ := by dsimp [X]; linarith [min_le_right (-M) R₂]
    have hgL_eq : gL (-M) = gL X := by
      apply eq_of_hasDerivAt_zero hXM
      · exact (continuous_iff_continuousAt.mpr fun t => (hgL_deriv t).continuousAt).continuousOn
      · intro t ht
        have htM : M ≤ |t| := by
          have ht_le : t ≤ -M := ht.2.le
          have ht_neg : t ≤ 0 := by linarith
          rw [abs_of_nonpos ht_neg]
          linarith
        have hu0 : u t = 0 := hsupp t htM
        exact (hgL_deriv t).congr_deriv (by rw [hode' t, hu0]; ring)
    have hψ_ev : ψ =ᶠ[𝓝 X] fun t => α * Real.exp (κ * t) := by
      filter_upwards [Iio_mem_nhds hXR₂] with t ht
      exact hR₂ t ht.le
    have hψX : ψ X = α * Real.exp (κ * X) := hR₂ X hXR₂.le
    have hψ'X : deriv ψ X = α * (κ * Real.exp (κ * X)) := by
      rw [hψ_ev.deriv_eq]
      have hlin : HasDerivAt (fun t => κ * t) κ X :=
        ((hasDerivAt_id X).const_mul κ).congr_deriv (by ring)
      have hexp : HasDerivAt (fun t => α * Real.exp (κ * t)) (α * (Real.exp (κ * X) * κ)) X :=
        hlin.exp.const_mul α
      simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.deriv
    have hgLX : gL X = 0 := by
      dsimp [gL]
      rw [hψX, hψ'X]
      ring
    have hgLM : gL (-M) = 0 := by linarith
    dsimp [gL] at hgLM
    have h0 := (mul_eq_zero.mp hgLM).resolve_left (Real.exp_pos _).ne'
    linarith
  -- Construct y(s) = exp(κ M) ψ(M - s) and z(s) = -exp(κ M) ψ'(M - s)
  let y : ℝ → ℝ := fun s => Real.exp (κ * M) * ψ (M - s)
  let z : ℝ → ℝ := fun s => -Real.exp (κ * M) * deriv ψ (M - s)
  refine ⟨y, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (hψ_diff.continuous.comp (continuous_const.sub continuous_id))
  · exact continuous_const.mul (hψ'_diff.continuous.comp (continuous_const.sub continuous_id))
  · intro s
    have hsub : HasDerivAt (fun t => M - t) (-1) s :=
      ((hasDerivAt_const s M).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact (((hψ_diff (M - s)).hasDerivAt.comp s hsub).const_mul (Real.exp (κ * M))).congr_deriv
      (by dsimp [z]; ring)
  · intro s
    have hsub : HasDerivAt (fun t => M - t) (-1) s :=
      ((hasDerivAt_const s M).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact (((hψ'_diff (M - s)).hasDerivAt.comp s hsub).const_mul (-Real.exp (κ * M))).congr_deriv
      (by dsimp [y]; rw [hode' (M - s)]; ring)
  · dsimp [y]
    rw [sub_zero, hψM, ← Real.exp_add]
    simp
  · dsimp [z]
    rw [sub_zero, hψ'M]
    calc -Real.exp (κ * M) * (-κ * Real.exp (-κ * M))
        = κ * (Real.exp (κ * M) * Real.exp (-κ * M)) := by ring
      _ = κ := by rw [← Real.exp_add]; simp
  · dsimp [y, z]
    have h2M : M - 2 * M = -M := by ring
    rw [h2M, hψ_negM]
    ring

private lemma admissible_le_sqrt {u : ℝ → ℝ} {M C κ : ℝ}
    (hM : 0 < M) (hC : 0 < C)
    (hsupp : ∀ x, M ≤ |x| → u x = 0)
    (hbound : ∀ x, |u x| ≤ C)
    (hκ : Admissible u κ) : κ ≤ Real.sqrt C := by
  have hκ_pos : 0 < κ := hκ.1
  by_contra hgt
  push Not at hgt
  have hC_lt : C < κ ^ 2 := by
    have h1 : Real.sqrt C ^ 2 < κ ^ 2 :=
      pow_lt_pow_left₀ hgt (Real.sqrt_nonneg C) (by norm_num)
    rwa [Real.sq_sqrt hC.le] at h1
  obtain ⟨y, z, hy_cont, hz_cont, hy_deriv, hz_deriv, hy0, hz0, hbc⟩ :=
    admissible_to_ivp hM hsupp hκ
  have hq_pos : ∀ s ∈ Set.Ioo 0 (2 * M), 0 < u (M - s) + κ ^ 2 := by
    intro s _
    have hu : -C ≤ u (M - s) := neg_le_of_abs_le (hbound (M - s))
    linarith
  have ⟨hyL, hzL⟩ := positivity_of_ode (by linarith : 0 < 2 * M) hκ_pos hq_pos
    hy_cont.continuousOn hz_cont.continuousOn
    (fun s _ => hy_deriv s) (fun s _ => hz_deriv s) hy0 hz0
  have : 0 < z (2 * M) + κ * y (2 * M) := by nlinarith
  linarith

/-! ### 3. Picard power-series coefficients and uniform factorial bounds -/

private noncomputable def picardPQ (v : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ × ℝ
  | 0, j, _ => (if j = 0 then 1 else 0, if j = 1 then 1 else 0)
  | k + 1, j, s =>
    (∫ t in (0 : ℝ)..s, (picardPQ v k j t).2,
     (∫ t in (0 : ℝ)..s, v t * (picardPQ v k j t).1) +
       if 2 ≤ j then ∫ t in (0 : ℝ)..s, (picardPQ v k (j - 2) t).1 else 0)

private noncomputable def picardP (v : ℝ → ℝ) (k j : ℕ) (s : ℝ) : ℝ :=
  (picardPQ v k j s).1

private noncomputable def picardQ (v : ℝ → ℝ) (k j : ℕ) (s : ℝ) : ℝ :=
  (picardPQ v k j s).2

private lemma picardP_zero (v : ℝ → ℝ) (j : ℕ) (s : ℝ) :
    picardP v 0 j s = if j = 0 then 1 else 0 := rfl

private lemma picardQ_zero (v : ℝ → ℝ) (j : ℕ) (s : ℝ) :
    picardQ v 0 j s = if j = 1 then 1 else 0 := rfl

private lemma picardP_succ (v : ℝ → ℝ) (k j : ℕ) (s : ℝ) :
    picardP v (k + 1) j s = ∫ t in (0 : ℝ)..s, picardQ v k j t := rfl

private lemma picardQ_succ (v : ℝ → ℝ) (k j : ℕ) (s : ℝ) :
    picardQ v (k + 1) j s =
      (∫ t in (0 : ℝ)..s, v t * picardP v k j t) +
        if 2 ≤ j then ∫ t in (0 : ℝ)..s, picardP v k (j - 2) t else 0 := rfl

private lemma continuous_picardPQ {v : ℝ → ℝ} (hv : Continuous v) :
    ∀ k j, Continuous (picardP v k j) ∧ Continuous (picardQ v k j) := by
  intro k
  induction k with
  | zero =>
    intro j
    exact ⟨continuous_const, continuous_const⟩
  | succ k ih =>
    intro j
    constructor
    · have hq : Continuous (picardQ v k j) := (ih j).2
      have hderiv : ∀ s, HasDerivAt (picardP v (k + 1) j) (picardQ v k j s) s := fun s =>
        intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 s)
          (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
      exact continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
    · have hp : Continuous (picardP v k j) := (ih j).1
      have hvp : Continuous (fun t => v t * picardP v k j t) := hv.mul hp
      have h1 : Continuous (fun s => ∫ t in (0 : ℝ)..s, v t * picardP v k j t) := by
        refine continuous_iff_continuousAt.mpr fun s => ?_
        exact (intervalIntegral.integral_hasDerivAt_right (hvp.intervalIntegrable 0 s)
          (hvp.stronglyMeasurableAtFilter _ _) hvp.continuousAt).continuousAt
      have h2 : Continuous (fun s =>
          if 2 ≤ j then ∫ t in (0 : ℝ)..s, picardP v k (j - 2) t else 0) := by
        by_cases hj : 2 ≤ j
        · simp only [hj, ↓reduceIte]
          have hp2 : Continuous (picardP v k (j - 2)) := (ih (j - 2)).1
          refine continuous_iff_continuousAt.mpr fun s => ?_
          exact (intervalIntegral.integral_hasDerivAt_right (hp2.intervalIntegrable 0 s)
            (hp2.stronglyMeasurableAtFilter _ _) hp2.continuousAt).continuousAt
        · simp only [hj, ↓reduceIte]
          exact continuous_const
      exact h1.add h2

private lemma picardPQ_eq_zero_of_ge {v : ℝ → ℝ} :
    ∀ k j, 2 * k + 2 ≤ j → ∀ s, picardP v k j s = 0 ∧ picardQ v k j s = 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj s
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [picardP_zero, picardQ_zero, h0, h1]
  | succ k ih =>
    intro j hj s
    have hj1 : 2 * k + 2 ≤ j := by omega
    have hj2 : 2 * k + 2 ≤ j - 2 := by omega
    constructor
    · rw [picardP_succ]
      simp [fun t => (ih j hj1 t).2]
    · rw [picardQ_succ]
      have hA : (fun t => v t * picardP v k j t) = fun _ => 0 := by
        ext t
        rw [(ih j hj1 t).1, mul_zero]
      have hB : (fun t => picardP v k (j - 2) t) = fun _ => 0 := by
        ext t
        exact (ih (j - 2) hj2 t).1
      simp [hA, hB]

private noncomputable def picardBound (C : ℝ) (k : ℕ) (r s : ℝ) : ℝ :=
  (1 + r) * ((1 + C + r ^ 2) * s) ^ k / (k.factorial : ℝ)

private lemma integral_picardBound (C : ℝ) (k : ℕ) (r s : ℝ) :
    (1 + C + r ^ 2) * ∫ t in (0 : ℝ)..s, picardBound C k r t = picardBound C (k + 1) r s := by
  have hfun : (fun t => picardBound C k r t) =
      fun t => ((1 + r) * (1 + C + r ^ 2) ^ k / (k.factorial : ℝ)) * t ^ k := by
    ext t
    dsimp [picardBound]
    rw [mul_pow]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero]
  dsimp [picardBound]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ, pow_succ]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac, hk1]
  ring

private lemma picardPQ_sum_bound {v : ℝ → ℝ} {C : ℝ}
    (hv_cont : Continuous v) (hC : 0 < C) (hv_bound : ∀ t, |v t| ≤ C) :
    ∀ k, ∀ r, 0 ≤ r → ∀ s, 0 ≤ s →
      (∑ j ∈ Finset.range (2 * k + 2), |picardP v k j s| * r ^ j ≤ picardBound C k r s) ∧
      (∑ j ∈ Finset.range (2 * k + 2), |picardQ v k j s| * r ^ j ≤ picardBound C k r s) := by
  intro k
  induction k with
  | zero =>
    intro r hr s _
    constructor
    · simp [picardP_zero, picardBound, Finset.sum_range_succ]
      linarith
    · simp [picardQ_zero, picardBound, Finset.sum_range_succ]
  | succ k ih =>
    intro r hr s hs
    have hcont_P : ∀ j, Continuous (picardP v k j) := fun j => (continuous_picardPQ hv_cont k j).1
    have hcont_Q : ∀ j, Continuous (picardQ v k j) := fun j => (continuous_picardPQ hv_cont k j).2
    have hB_cont : Continuous (fun t => picardBound C k r t) := by
      unfold picardBound
      fun_prop
    have hB_int_nonneg : 0 ≤ ∫ t in (0 : ℝ)..s, picardBound C k r t := by
      apply intervalIntegral.integral_nonneg hs
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      dsimp [picardBound]
      positivity
    have hA_ge_one : 1 ≤ 1 + C + r ^ 2 := by nlinarith
    constructor
    · -- Bound for picardP v (k + 1)
      have hdrop : ∑ j ∈ Finset.range (2 * (k + 1) + 2), |picardP v (k + 1) j s| * r ^ j =
          ∑ j ∈ Finset.range (2 * k + 2), |picardP v (k + 1) j s| * r ^ j := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        rw [Finset.mem_range] at hj
        have hq0 : ∀ t, picardQ v k j t = 0 := fun t => (picardPQ_eq_zero_of_ge k j (by omega) t).2
        simp [picardP_succ, hq0]
      rw [hdrop]
      calc ∑ j ∈ Finset.range (2 * k + 2), |picardP v (k + 1) j s| * r ^ j
          ≤ ∑ j ∈ Finset.range (2 * k + 2),
              ∫ t in (0 : ℝ)..s, |picardQ v k j t| * r ^ j := by
            apply Finset.sum_le_sum
            intro j _
            rw [picardP_succ, intervalIntegral.integral_mul_const]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr j)
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm hs (f := picardQ v k j)
        _ = ∫ t in (0 : ℝ)..s, ∑ j ∈ Finset.range (2 * k + 2), |picardQ v k j t| * r ^ j := by
            rw [intervalIntegral.integral_finsetSum]
            intro j _
            exact ((hcont_Q j).abs.mul continuous_const).intervalIntegrable 0 s
        _ ≤ ∫ t in (0 : ℝ)..s, picardBound C k r t := by
            apply intervalIntegral.integral_mono_on hs
            · exact (continuous_finsetSum _ fun j _ =>
                (hcont_Q j).abs.mul continuous_const).intervalIntegrable 0 s
            · exact hB_cont.intervalIntegrable 0 s
            · intro t ht
              exact (ih r hr t ht.1).2
        _ ≤ (1 + C + r ^ 2) * ∫ t in (0 : ℝ)..s, picardBound C k r t := by
            nlinarith
        _ = picardBound C (k + 1) r s := integral_picardBound C k r s
    · -- Bound for picardQ v (k + 1)
      have hsplit : ∀ j ∈ Finset.range (2 * (k + 1) + 2),
          |picardQ v (k + 1) j s| * r ^ j ≤
            |∫ t in (0 : ℝ)..s, v t * picardP v k j t| * r ^ j +
            (if 2 ≤ j then |∫ t in (0 : ℝ)..s, picardP v k (j - 2) t| * r ^ j else 0) := by
        intro j _
        rw [picardQ_succ]
        have htri := abs_add_le (∫ t in (0 : ℝ)..s, v t * picardP v k j t)
          (if 2 ≤ j then ∫ t in (0 : ℝ)..s, picardP v k (j - 2) t else 0)
        have hmul := mul_le_mul_of_nonneg_right htri (pow_nonneg hr j)
        rw [add_mul] at hmul
        by_cases hj : 2 ≤ j
        · simp only [hj, ↓reduceIte] at hmul ⊢
          exact hmul
        · simp [hj]
      have hpart1 : ∑ j ∈ Finset.range (2 * (k + 1) + 2),
          |∫ t in (0 : ℝ)..s, v t * picardP v k j t| * r ^ j ≤
          C * ∫ t in (0 : ℝ)..s, picardBound C k r t := by
        have hdrop : ∑ j ∈ Finset.range (2 * (k + 1) + 2),
            |∫ t in (0 : ℝ)..s, v t * picardP v k j t| * r ^ j =
            ∑ j ∈ Finset.range (2 * k + 2),
              |∫ t in (0 : ℝ)..s, v t * picardP v k j t| * r ^ j := by
          symm
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j _ hj
          rw [Finset.mem_range] at hj
          have hp0 : ∀ t, v t * picardP v k j t = 0 := fun t => by
            rw [(picardPQ_eq_zero_of_ge k j (by omega) t).1, mul_zero]
          simp [hp0]
        rw [hdrop]
        calc ∑ j ∈ Finset.range (2 * k + 2),
              |∫ t in (0 : ℝ)..s, v t * picardP v k j t| * r ^ j
            ≤ ∑ j ∈ Finset.range (2 * k + 2),
                ∫ t in (0 : ℝ)..s, C * (|picardP v k j t| * r ^ j) := by
              apply Finset.sum_le_sum
              intro j _
              have h1 : |∫ t in (0 : ℝ)..s, v t * picardP v k j t| ≤
                  ∫ t in (0 : ℝ)..s, |v t * picardP v k j t| := by
                simpa [Real.norm_eq_abs] using
                  intervalIntegral.norm_integral_le_integral_norm hs
                    (f := fun t => v t * picardP v k j t)
              have h2 : ∫ t in (0 : ℝ)..s, |v t * picardP v k j t| ≤
                  ∫ t in (0 : ℝ)..s, C * |picardP v k j t| := by
                apply intervalIntegral.integral_mono_on hs
                · exact (hv_cont.mul (hcont_P j)).abs.intervalIntegrable 0 s
                · exact (continuous_const.mul (hcont_P j).abs).intervalIntegrable 0 s
                · intro t _
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_right (hv_bound t) (abs_nonneg _)
              have h3 : (∫ t in (0 : ℝ)..s, C * |picardP v k j t|) * r ^ j =
                  ∫ t in (0 : ℝ)..s, C * (|picardP v k j t| * r ^ j) := by
                rw [← intervalIntegral.integral_mul_const]
                congr 1; ext t; ring
              rw [← h3]
              exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (pow_nonneg hr j)
          _ = ∫ t in (0 : ℝ)..s, ∑ j ∈ Finset.range (2 * k + 2),
                C * (|picardP v k j t| * r ^ j) := by
              rw [intervalIntegral.integral_finsetSum]
              intro j _
              exact (continuous_const.mul ((hcont_P j).abs.mul continuous_const)).intervalIntegrable 0 s
          _ = C * ∫ t in (0 : ℝ)..s, ∑ j ∈ Finset.range (2 * k + 2),
                |picardP v k j t| * r ^ j := by
              simp_rw [← Finset.mul_sum, intervalIntegral.integral_const_mul]
          _ ≤ C * ∫ t in (0 : ℝ)..s, picardBound C k r t := by
              apply mul_le_mul_of_nonneg_left _ hC.le
              apply intervalIntegral.integral_mono_on hs
              · exact (continuous_finsetSum _ fun j _ =>
                  (hcont_P j).abs.mul continuous_const).intervalIntegrable 0 s
              · exact hB_cont.intervalIntegrable 0 s
              · intro t ht
                exact (ih r hr t ht.1).1
      have hpart2 : ∑ j ∈ Finset.range (2 * (k + 1) + 2),
          (if 2 ≤ j then |∫ t in (0 : ℝ)..s, picardP v k (j - 2) t| * r ^ j else 0) ≤
          r ^ 2 * ∫ t in (0 : ℝ)..s, picardBound C k r t := by
        have hshift : ∑ j ∈ Finset.range (2 * (k + 1) + 2),
            (if 2 ≤ j then |∫ t in (0 : ℝ)..s, picardP v k (j - 2) t| * r ^ j else 0) =
            ∑ j' ∈ Finset.range (2 * k + 2),
              |∫ t in (0 : ℝ)..s, picardP v k j' t| * r ^ (j' + 2) := by
          have hrng : 2 * (k + 1) + 2 = 2 + (2 * k + 2) := by omega
          rw [hrng, Finset.sum_range_add]
          have h0 : ∑ x ∈ Finset.range 2,
              (if 2 ≤ x then |∫ t in (0 : ℝ)..s, picardP v k (x - 2) t| * r ^ x else 0) = 0 := by
            simp [Finset.sum_range_succ]
          rw [h0, zero_add]
          apply Finset.sum_congr rfl
          intro j' _
          simp [Nat.add_comm 2 j']
        rw [hshift]
        calc ∑ j' ∈ Finset.range (2 * k + 2),
              |∫ t in (0 : ℝ)..s, picardP v k j' t| * r ^ (j' + 2)
            ≤ ∑ j' ∈ Finset.range (2 * k + 2),
                ∫ t in (0 : ℝ)..s, r ^ 2 * (|picardP v k j' t| * r ^ j') := by
              apply Finset.sum_le_sum
              intro j' _
              have h1 : |∫ t in (0 : ℝ)..s, picardP v k j' t| ≤
                  ∫ t in (0 : ℝ)..s, |picardP v k j' t| := by
                simpa [Real.norm_eq_abs] using
                  intervalIntegral.norm_integral_le_integral_norm hs (f := picardP v k j')
              have h2 : (∫ t in (0 : ℝ)..s, |picardP v k j' t|) * r ^ (j' + 2) =
                  ∫ t in (0 : ℝ)..s, r ^ 2 * (|picardP v k j' t| * r ^ j') := by
                rw [← intervalIntegral.integral_mul_const]
                congr 1; ext t; rw [pow_add]; ring
              rw [← h2]
              exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr _)
          _ = ∫ t in (0 : ℝ)..s, ∑ j' ∈ Finset.range (2 * k + 2),
                r ^ 2 * (|picardP v k j' t| * r ^ j') := by
              rw [intervalIntegral.integral_finsetSum]
              intro j' _
              exact (continuous_const.mul ((hcont_P j').abs.mul continuous_const)).intervalIntegrable 0 s
          _ = r ^ 2 * ∫ t in (0 : ℝ)..s, ∑ j' ∈ Finset.range (2 * k + 2),
                |picardP v k j' t| * r ^ j' := by
              simp_rw [← Finset.mul_sum, intervalIntegral.integral_const_mul]
          _ ≤ r ^ 2 * ∫ t in (0 : ℝ)..s, picardBound C k r t := by
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
              apply intervalIntegral.integral_mono_on hs
              · exact (continuous_finsetSum _ fun j' _ =>
                  (hcont_P j').abs.mul continuous_const).intervalIntegrable 0 s
              · exact hB_cont.intervalIntegrable 0 s
              · intro t ht
                exact (ih r hr t ht.1).1
      calc ∑ j ∈ Finset.range (2 * (k + 1) + 2), |picardQ v (k + 1) j s| * r ^ j
          ≤ ∑ j ∈ Finset.range (2 * (k + 1) + 2),
              (|∫ t in (0 : ℝ)..s, v t * picardP v k j t| * r ^ j +
               if 2 ≤ j then |∫ t in (0 : ℝ)..s, picardP v k (j - 2) t| * r ^ j else 0) :=
            Finset.sum_le_sum hsplit
        _ = (∑ j ∈ Finset.range (2 * (k + 1) + 2),
              |∫ t in (0 : ℝ)..s, v t * picardP v k j t| * r ^ j) +
            (∑ j ∈ Finset.range (2 * (k + 1) + 2),
              if 2 ≤ j then |∫ t in (0 : ℝ)..s, picardP v k (j - 2) t| * r ^ j else 0) :=
            Finset.sum_add_distrib
        _ ≤ C * (∫ t in (0 : ℝ)..s, picardBound C k r t) +
            r ^ 2 * (∫ t in (0 : ℝ)..s, picardBound C k r t) := add_le_add hpart1 hpart2
        _ ≤ (1 + C + r ^ 2) * ∫ t in (0 : ℝ)..s, picardBound C k r t := by nlinarith
        _ = picardBound C (k + 1) r s := integral_picardBound C k r s

private lemma summable_picardBound (C r s : ℝ) :
    Summable (fun k => picardBound C k r s) := by
  have h : (fun k => picardBound C k r s) =
      fun k => (1 + r) * (((1 + C + r ^ 2) * s) ^ k / (k.factorial : ℝ)) := by
    ext k
    dsimp [picardBound]
    ring
  rw [h]
  exact (Real.summable_pow_div_factorial ((1 + C + r ^ 2) * s)).mul_left (1 + r)

private lemma picardBound_mono_s {C r s₁ s₂ : ℝ} (hC : 0 < C) (hr : 0 ≤ r)
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (k : ℕ) :
    picardBound C k r s₁ ≤ picardBound C k r s₂ := by
  dsimp [picardBound]
  gcongr

/-! ### 4. Picard iterates `a_k, b_k`, ODE solution `Y, Z`, and analyticity of `F` -/

private noncomputable def picardA (v : ℝ → ℝ) (k : ℕ) (κ s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * k + 2), picardP v k j s * κ ^ j

private noncomputable def picardB (v : ℝ → ℝ) (k : ℕ) (κ s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * k + 2), picardQ v k j s * κ ^ j

private lemma picardA_zero (v : ℝ → ℝ) (κ s : ℝ) : picardA v 0 κ s = 1 := by
  simp [picardA, picardP_zero]

private lemma picardB_zero (v : ℝ → ℝ) (κ s : ℝ) : picardB v 0 κ s = κ := by
  simp [picardB, picardQ_zero]

private lemma continuous_picardA {v : ℝ → ℝ} (hv : Continuous v) (k : ℕ) (κ : ℝ) :
    Continuous (picardA v k κ) :=
  continuous_finsetSum _ fun j _ => (continuous_picardPQ hv k j).1.mul continuous_const

private lemma continuous_picardB {v : ℝ → ℝ} (hv : Continuous v) (k : ℕ) (κ : ℝ) :
    Continuous (picardB v k κ) :=
  continuous_finsetSum _ fun j _ => (continuous_picardPQ hv k j).2.mul continuous_const

private lemma picardA_succ {v : ℝ → ℝ} (hv : Continuous v) (k : ℕ) (κ s : ℝ) :
    picardA v (k + 1) κ s = ∫ t in (0 : ℝ)..s, picardB v k κ t := by
  dsimp [picardA, picardB]
  have hdrop : ∑ j ∈ Finset.range (2 * (k + 1) + 2), picardP v (k + 1) j s * κ ^ j =
      ∑ j ∈ Finset.range (2 * k + 2), picardP v (k + 1) j s * κ ^ j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    rw [Finset.mem_range] at hj
    have hq0 : ∀ t, picardQ v k j t = 0 := fun t => (picardPQ_eq_zero_of_ge k j (by omega) t).2
    simp [picardP_succ, hq0]
  rw [hdrop]
  simp_rw [picardP_succ, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum]
  intro j _
  exact ((continuous_picardPQ hv k j).2.mul continuous_const).intervalIntegrable 0 s

private lemma picardB_succ {v : ℝ → ℝ} (hv : Continuous v) (k : ℕ) (κ s : ℝ) :
    picardB v (k + 1) κ s = ∫ t in (0 : ℝ)..s, (v t + κ ^ 2) * picardA v k κ t := by
  dsimp [picardB, picardA]
  simp_rw [picardQ_succ, add_mul]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (2 * (k + 1) + 2),
      (∫ t in (0 : ℝ)..s, v t * picardP v k j t) * κ ^ j =
      ∫ t in (0 : ℝ)..s, v t * ∑ j ∈ Finset.range (2 * k + 2), picardP v k j t * κ ^ j := by
    have hdrop : ∑ j ∈ Finset.range (2 * (k + 1) + 2),
        (∫ t in (0 : ℝ)..s, v t * picardP v k j t) * κ ^ j =
        ∑ j ∈ Finset.range (2 * k + 2),
          (∫ t in (0 : ℝ)..s, v t * picardP v k j t) * κ ^ j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      rw [Finset.mem_range] at hj
      have hp0 : ∀ t, v t * picardP v k j t = 0 := fun t => by
        rw [(picardPQ_eq_zero_of_ge k j (by omega) t).1, mul_zero]
      simp [hp0]
    rw [hdrop]
    simp_rw [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum]
    · congr 1; ext t; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    · intro j _
      exact ((hv.mul (continuous_picardPQ hv k j).1).mul continuous_const).intervalIntegrable 0 s
  have h2 : ∑ j ∈ Finset.range (2 * (k + 1) + 2),
      (if 2 ≤ j then ∫ t in (0 : ℝ)..s, picardP v k (j - 2) t else 0) * κ ^ j =
      ∫ t in (0 : ℝ)..s, κ ^ 2 * ∑ j ∈ Finset.range (2 * k + 2), picardP v k j t * κ ^ j := by
    have hshift : ∑ j ∈ Finset.range (2 * (k + 1) + 2),
        (if 2 ≤ j then ∫ t in (0 : ℝ)..s, picardP v k (j - 2) t else 0) * κ ^ j =
        ∑ j' ∈ Finset.range (2 * k + 2),
          (∫ t in (0 : ℝ)..s, picardP v k j' t) * κ ^ (j' + 2) := by
      have hrng : 2 * (k + 1) + 2 = 2 + (2 * k + 2) := by omega
      rw [hrng, Finset.sum_range_add]
      have h0 : ∑ x ∈ Finset.range 2,
          (if 2 ≤ x then ∫ t in (0 : ℝ)..s, picardP v k (x - 2) t else 0) * κ ^ x = 0 := by
        simp [Finset.sum_range_succ]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro j' _
      simp [Nat.add_comm 2 j']
    rw [hshift]
    simp_rw [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum]
    · congr 1; ext t; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
    · intro j _
      exact ((continuous_picardPQ hv k j).1.mul continuous_const).intervalIntegrable 0 s
  have hInt1 : IntervalIntegrable
      (fun t => v t * ∑ j ∈ Finset.range (2 * k + 2), picardP v k j t * κ ^ j) volume 0 s :=
    (hv.mul (continuous_picardA hv k κ)).intervalIntegrable 0 s
  have hInt2 : IntervalIntegrable
      (fun t => κ ^ 2 * ∑ j ∈ Finset.range (2 * k + 2), picardP v k j t * κ ^ j) volume 0 s :=
    (continuous_const.mul (continuous_picardA hv k κ)).intervalIntegrable 0 s
  rw [h1, h2, ← intervalIntegral.integral_add hInt1 hInt2]

private lemma abs_picardA_le {v : ℝ → ℝ} {C : ℝ}
    (hv_cont : Continuous v) (hC : 0 < C) (hv_bound : ∀ t, |v t| ≤ C)
    (k : ℕ) (κ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |picardA v k κ s| ≤ picardBound C k |κ| s := by
  calc |picardA v k κ s|
      ≤ ∑ j ∈ Finset.range (2 * k + 2), |picardP v k j s * κ ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (2 * k + 2), |picardP v k j s| * |κ| ^ j := by
        simp_rw [abs_mul, abs_pow]
    _ ≤ picardBound C k |κ| s := (picardPQ_sum_bound hv_cont hC hv_bound k |κ| (abs_nonneg κ) s hs).1

private lemma abs_picardB_le {v : ℝ → ℝ} {C : ℝ}
    (hv_cont : Continuous v) (hC : 0 < C) (hv_bound : ∀ t, |v t| ≤ C)
    (k : ℕ) (κ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |picardB v k κ s| ≤ picardBound C k |κ| s := by
  calc |picardB v k κ s|
      ≤ ∑ j ∈ Finset.range (2 * k + 2), |picardQ v k j s * κ ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (2 * k + 2), |picardQ v k j s| * |κ| ^ j := by
        simp_rw [abs_mul, abs_pow]
    _ ≤ picardBound C k |κ| s := (picardPQ_sum_bound hv_cont hC hv_bound k |κ| (abs_nonneg κ) s hs).2

private noncomputable def picardY (v : ℝ → ℝ) (κ s : ℝ) : ℝ :=
  ∑' k, picardA v k κ s

private noncomputable def picardZ (v : ℝ → ℝ) (κ s : ℝ) : ℝ :=
  ∑' k, picardB v k κ s

private lemma picardY_zero (v : ℝ → ℝ) (κ : ℝ) : picardY v κ 0 = 1 := by
  dsimp [picardY]
  have h : ∀ k ≠ 0, picardA v k κ 0 = 0 := by
    intro k hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k =>
      dsimp [picardA]
      apply Finset.sum_eq_zero
      intro j _
      simp [picardP_succ]
  rw [tsum_eq_single 0 h, picardA_zero]

private lemma picardZ_zero (v : ℝ → ℝ) (κ : ℝ) : picardZ v κ 0 = κ := by
  dsimp [picardZ]
  have h : ∀ k ≠ 0, picardB v k κ 0 = 0 := by
    intro k hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k =>
      dsimp [picardB]
      apply Finset.sum_eq_zero
      intro j _
      simp [picardQ_succ]
  rw [tsum_eq_single 0 h, picardB_zero]

private lemma continuousOn_picardY {v : ℝ → ℝ} {C L : ℝ}
    (hv_cont : Continuous v) (hC : 0 < C) (hv_bound : ∀ t, |v t| ≤ C)
    (κ : ℝ) :
    ContinuousOn (picardY v κ) (Set.Icc 0 L) := by
  apply continuousOn_tsum (u := fun k => picardBound C k |κ| L)
  · intro k
    exact (continuous_picardA hv_cont k κ).continuousOn
  · exact summable_picardBound C |κ| L
  · intro k s hs
    rw [Real.norm_eq_abs]
    exact le_trans (abs_picardA_le hv_cont hC hv_bound k κ hs.1)
      (picardBound_mono_s hC (abs_nonneg κ) hs.1 hs.2 k)

private lemma continuousOn_picardZ {v : ℝ → ℝ} {C L : ℝ}
    (hv_cont : Continuous v) (hC : 0 < C) (hv_bound : ∀ t, |v t| ≤ C)
    (κ : ℝ) :
    ContinuousOn (picardZ v κ) (Set.Icc 0 L) := by
  apply continuousOn_tsum (u := fun k => picardBound C k |κ| L)
  · intro k
    exact (continuous_picardB hv_cont k κ).continuousOn
  · exact summable_picardBound C |κ| L
  · intro k s hs
    rw [Real.norm_eq_abs]
    exact le_trans (abs_picardB_le hv_cont hC hv_bound k κ hs.1)
      (picardBound_mono_s hC (abs_nonneg κ) hs.1 hs.2 k)

private lemma picardY_integral_eq {v : ℝ → ℝ} {C : ℝ}
    (hv_cont : Continuous v) (hC : 0 < C) (hv_bound : ∀ t, |v t| ≤ C)
    (κ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    picardY v κ s = 1 + ∫ t in (0 : ℝ)..s, picardZ v κ t := by
  have hsum_A : Summable (fun k => picardA v k κ s) :=
    Summable.of_norm_bounded (summable_picardBound C |κ| s) fun k => by
      rw [Real.norm_eq_abs]
      exact abs_picardA_le hv_cont hC hv_bound k κ hs
  have hhasSum : HasSum (fun k => ∫ t in (0 : ℝ)..s, picardB v k κ t)
      (∫ t in (0 : ℝ)..s, picardZ v κ t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => picardBound C k |κ| s)
      (fun k => (continuous_picardB hv_cont k κ).aestronglyMeasurable)
      ?_ ?_ intervalIntegrable_const ?_
    · intro k
      refine ae_of_all _ fun t ht => ?_
      rw [Set.uIoc_of_le hs] at ht
      rw [Real.norm_eq_abs]
      exact le_trans (abs_picardB_le hv_cont hC hv_bound k κ ht.1.le)
        (picardBound_mono_s hC (abs_nonneg κ) ht.1.le ht.2 k)
    · exact ae_of_all _ fun _ _ => summable_picardBound C |κ| s
    · refine ae_of_all _ fun t ht => ?_
      rw [Set.uIoc_of_le hs] at ht
      refine Summable.hasSum ?_
      exact Summable.of_norm_bounded (summable_picardBound C |κ| s) fun k => by
        rw [Real.norm_eq_abs]
        exact le_trans (abs_picardB_le hv_cont hC hv_bound k κ ht.1.le)
          (picardBound_mono_s hC (abs_nonneg κ) ht.1.le ht.2 k)
  have htsum : ∫ t in (0 : ℝ)..s, picardZ v κ t = ∑' k, picardA v (k + 1) κ s := by
    rw [← hhasSum.tsum_eq]
    exact tsum_congr fun k => (picardA_succ hv_cont k κ s).symm
  rw [htsum]
  dsimp [picardY]
  rw [hsum_A.tsum_eq_zero_add, picardA_zero]

private lemma picardZ_integral_eq {v : ℝ → ℝ} {C : ℝ}
    (hv_cont : Continuous v) (hC : 0 < C) (hv_bound : ∀ t, |v t| ≤ C)
    (κ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    picardZ v κ s = κ + ∫ t in (0 : ℝ)..s, (v t + κ ^ 2) * picardY v κ t := by
  have hsum_B : Summable (fun k => picardB v k κ s) :=
    Summable.of_norm_bounded (summable_picardBound C |κ| s) fun k => by
      rw [Real.norm_eq_abs]
      exact abs_picardB_le hv_cont hC hv_bound k κ hs
  have hhasSum : HasSum (fun k => ∫ t in (0 : ℝ)..s, (v t + κ ^ 2) * picardA v k κ t)
      (∫ t in (0 : ℝ)..s, (v t + κ ^ 2) * picardY v κ t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => (C + κ ^ 2) * picardBound C k |κ| s)
      (fun k => ((hv_cont.add continuous_const).mul (continuous_picardA hv_cont k κ)).aestronglyMeasurable)
      ?_ ?_ intervalIntegrable_const ?_
    · intro k
      refine ae_of_all _ fun t ht => ?_
      rw [Set.uIoc_of_le hs] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have hvk : |v t + κ ^ 2| ≤ C + κ ^ 2 := by
        calc |v t + κ ^ 2| ≤ |v t| + |κ ^ 2| := abs_add_le _ _
          _ = |v t| + κ ^ 2 := by rw [abs_of_nonneg (sq_nonneg κ)]
          _ ≤ C + κ ^ 2 := add_le_add (hv_bound t) le_rfl
      have hA : |picardA v k κ t| ≤ picardBound C k |κ| s :=
        le_trans (abs_picardA_le hv_cont hC hv_bound k κ ht.1.le)
          (picardBound_mono_s hC (abs_nonneg κ) ht.1.le ht.2 k)
      exact mul_le_mul hvk hA (abs_nonneg _) (by positivity)
    · exact ae_of_all _ fun _ _ => (summable_picardBound C |κ| s).mul_left (C + κ ^ 2)
    · refine ae_of_all _ fun t ht => ?_
      rw [Set.uIoc_of_le hs] at ht
      have hsum_t : Summable (fun k => picardA v k κ t) :=
        Summable.of_norm_bounded (summable_picardBound C |κ| s) fun k => by
          rw [Real.norm_eq_abs]
          exact le_trans (abs_picardA_le hv_cont hC hv_bound k κ ht.1.le)
            (picardBound_mono_s hC (abs_nonneg κ) ht.1.le ht.2 k)
      exact hsum_t.hasSum.mul_left (v t + κ ^ 2)
  have htsum : ∫ t in (0 : ℝ)..s, (v t + κ ^ 2) * picardY v κ t = ∑' k, picardB v (k + 1) κ s := by
    rw [← hhasSum.tsum_eq]
    exact tsum_congr fun k => (picardB_succ hv_cont k κ s).symm
  rw [htsum]
  dsimp [picardZ]
  rw [hsum_B.tsum_eq_zero_add, picardB_zero]

private lemma picard_hasDerivAt {v : ℝ → ℝ} {C L : ℝ}
    (hv_cont : Continuous v) (hC : 0 < C) (hv_bound : ∀ t, |v t| ≤ C)
    (κ : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo 0 L) :
    HasDerivAt (picardY v κ) (picardZ v κ s) s ∧
    HasDerivAt (picardZ v κ) ((v s + κ ^ 2) * picardY v κ s) s := by
  have hY_cont : ContinuousOn (picardY v κ) (Set.Icc 0 L) :=
    continuousOn_picardY hv_cont hC hv_bound κ
  have hZ_cont : ContinuousOn (picardZ v κ) (Set.Icc 0 L) :=
    continuousOn_picardZ hv_cont hC hv_bound κ
  have hIcc_nhds : Set.Icc 0 L ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  constructor
  · have hZ_at : ContinuousAt (picardZ v κ) s := hZ_cont.continuousAt hIcc_nhds
    have hZ_int : IntervalIntegrable (picardZ v κ) volume 0 s :=
      (hZ_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hZ_meas : StronglyMeasurableAtFilter (picardZ v κ) (𝓝 s) volume :=
      (hZ_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hint : HasDerivAt (fun x => 1 + ∫ t in (0 : ℝ)..x, picardZ v κ t) (picardZ v κ s) s := by
      simpa using (intervalIntegral.integral_hasDerivAt_right hZ_int hZ_meas hZ_at).const_add 1
    refine hint.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs.1] with x hx
    exact picardY_integral_eq hv_cont hC hv_bound κ hx.le
  · let g : ℝ → ℝ := fun t => (v t + κ ^ 2) * picardY v κ t
    have hg_cont : ContinuousOn g (Set.Icc 0 L) :=
      (hv_cont.add continuous_const).continuousOn.mul hY_cont
    have hg_at : ContinuousAt g s := hg_cont.continuousAt hIcc_nhds
    have hg_int : IntervalIntegrable g volume 0 s :=
      (hg_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hg_meas : StronglyMeasurableAtFilter g (𝓝 s) volume :=
      (hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hint : HasDerivAt (fun x => κ + ∫ t in (0 : ℝ)..x, g t) (g s) s := by
      simpa using (intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_at).const_add κ
    refine hint.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs.1] with x hx
    exact picardZ_integral_eq hv_cont hC hv_bound κ hx.le

/-! ### 5. Power series expansion and global analyticity -/

private lemma analyticOnNhd_tsum_pow {c : ℕ → ℝ}
    (hsum : ∀ r : ℝ, 0 ≤ r → Summable (fun j => |c j| * r ^ j)) :
    AnalyticOnNhd ℝ (fun x => ∑' j, c j * x ^ j) Set.univ := by
  let P : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : P.radius = ⊤ := by
    by_contra hne
    let r : ℝ≥0 := P.radius.toNNReal + 1
    have hr_le : (r : ENNReal) ≤ P.radius := by
      apply P.le_radius_of_summable
      simpa [P, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using
        hsum (r : ℝ) r.coe_nonneg
    have hlt' : P.radius < (r : ENNReal) := by
      rw [← ENNReal.coe_toNNReal hne]
      exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
    exact not_lt_of_ge hr_le hlt'
  have hP : AnalyticOnNhd ℝ P.sum (Metric.eball 0 P.radius) := P.analyticOnNhd
  rw [hrad, Metric.eball_top] at hP
  have hsum_eq : P.sum = fun x => ∑' j, c j * x ^ j := by
    ext x
    change FormalMultilinearSeries.ofScalarsSum c x = ∑' j, c j * x ^ j
    simpa [smul_eq_mul] using FormalMultilinearSeries.ofScalars_sum_eq c x
  rwa [hsum_eq] at hP

private lemma analyticOnNhd_double_series {coeff : ℕ → ℕ → ℝ} {B : ℕ → ℝ → ℝ}
    (hzero : ∀ k j, 2 * k + 2 ≤ j → coeff k j = 0)
    (hbound : ∀ k r, 0 ≤ r → ∑ j ∈ Finset.range (2 * k + 2), |coeff k j| * r ^ j ≤ B k r)
    (hB_sum : ∀ r, 0 ≤ r → Summable (fun k => B k r)) :
    AnalyticOnNhd ℝ (fun κ => ∑' k, ∑ j ∈ Finset.range (2 * k + 2), coeff k j * κ ^ j) Set.univ := by
  have hprod_abs : ∀ r : ℝ, 0 ≤ r →
      Summable (fun p : ℕ × ℕ => |coeff p.1 p.2| * r ^ p.2) := by
    intro r hr
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (pow_nonneg hr _))).2 ?_
    refine ⟨fun k => ?_, ?_⟩
    · apply summable_of_ne_finset_zero (s := Finset.range (2 * k + 2))
      intro j hj
      rw [Finset.mem_range, not_lt] at hj
      simp [hzero k j hj]
    · refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun j =>
        mul_nonneg (abs_nonneg _) (pow_nonneg hr _)) (fun k => ?_) (hB_sum r hr)
      rw [tsum_eq_sum (s := Finset.range (2 * k + 2))]
      · exact hbound k r hr
      · intro j hj
        rw [Finset.mem_range, not_lt] at hj
        simp [hzero k j hj]
  let c : ℕ → ℝ := fun j => ∑' k, coeff k j
  have hc_sum : ∀ r : ℝ, 0 ≤ r → Summable (fun j => |c j| * r ^ j) := by
    intro r hr
    have hsym : Summable (fun p : ℕ × ℕ => |coeff p.2 p.1| * r ^ p.1) := by
      have h := (hprod_abs r hr).comp_injective Prod.swap_injective
      simpa [Function.comp_def, Prod.swap] using h
    have houter : Summable (fun j => ∑' k, |coeff k j| * r ^ j) :=
      ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => |coeff p.2 p.1| * r ^ p.1)
        (fun p => mul_nonneg (abs_nonneg _) (pow_nonneg hr _))).1 hsym).2
    have hinner : ∀ j, Summable (fun k => ‖coeff k j‖) := by
      intro j
      have h := (hprod_abs 1 zero_le_one).comp_injective (Prod.mk_left_injective j)
      have h' : Summable (fun k => |coeff k j|) := by
        simpa [Function.comp_def] using h
      simpa only [Real.norm_eq_abs] using h'
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
      (fun j => ?_) houter
    have hnorm_le : |c j| ≤ ∑' k, |coeff k j| := by
      have h := norm_tsum_le_tsum_norm (hinner j)
      simpa only [Real.norm_eq_abs] using h
    calc |c j| * r ^ j
        ≤ (∑' k, |coeff k j|) * r ^ j := mul_le_mul_of_nonneg_right hnorm_le (pow_nonneg hr _)
      _ = ∑' k, |coeff k j| * r ^ j := (tsum_mul_right).symm
  have heq : (fun κ => ∑' k, ∑ j ∈ Finset.range (2 * k + 2), coeff k j * κ ^ j) =
      fun κ => ∑' j, c j * κ ^ j := by
    ext κ
    have hprod : Summable (Function.uncurry fun k j => coeff k j * κ ^ j) := by
      refine Summable.of_norm ?_
      simpa [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_pow] using
        hprod_abs |κ| (abs_nonneg κ)
    calc ∑' k, ∑ j ∈ Finset.range (2 * k + 2), coeff k j * κ ^ j
        = ∑' k, ∑' j, coeff k j * κ ^ j := by
          refine tsum_congr fun k => (tsum_eq_sum (s := Finset.range (2 * k + 2)) ?_).symm
          intro j hj
          rw [Finset.mem_range, not_lt] at hj
          simp [hzero k j hj]
      _ = ∑' j, ∑' k, coeff k j * κ ^ j := (Summable.tsum_comm hprod).symm
      _ = ∑' j, c j * κ ^ j := by
          refine tsum_congr fun j => ?_
          dsimp [c]
          exact tsum_mul_right
  rw [heq]
  exact analyticOnNhd_tsum_pow hc_sum

/-! ### 6. Main theorem -/

theorem main_proof (u : ℝ → ℝ) (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_supp : HasCompactSupport u) :
    {κ : ℝ | Admissible u κ}.Finite := by
  have hu_cont : Continuous u := hu_smooth.continuous
  obtain ⟨M, C, hM, hC, hsupp, hbound⟩ := exists_support_and_bound hu_cont hu_supp
  let v : ℝ → ℝ := fun t => u (M - t)
  have hv_cont : Continuous v := hu_cont.comp (continuous_const.sub continuous_id)
  have hv_bound : ∀ t, |v t| ≤ C := fun t => hbound (M - t)
  let L : ℝ := 2 * M
  have hL : 0 < L := by dsimp [L]; linarith
  -- Analytic boundary functional F(κ) = Z(κ, 2M) + κ Y(κ, 2M)
  let F : ℝ → ℝ := fun κ => picardZ v κ L + κ * picardY v κ L
  have hY_an : AnalyticOnNhd ℝ (fun κ => picardY v κ L) Set.univ :=
    analyticOnNhd_double_series (B := fun k r => picardBound C k r L)
      (fun k j hj => (picardPQ_eq_zero_of_ge k j hj L).1)
      (fun k r hr => (picardPQ_sum_bound hv_cont hC hv_bound k r hr L hL.le).1)
      (fun r _ => summable_picardBound C r L)
  have hZ_an : AnalyticOnNhd ℝ (fun κ => picardZ v κ L) Set.univ :=
    analyticOnNhd_double_series (B := fun k r => picardBound C k r L)
      (fun k j hj => (picardPQ_eq_zero_of_ge k j hj L).2)
      (fun k r hr => (picardPQ_sum_bound hv_cont hC hv_bound k r hr L hL.le).2)
      (fun r _ => summable_picardBound C r L)
  have hF_an : AnalyticOnNhd ℝ F Set.univ :=
    hZ_an.add (analyticOnNhd_id.mul hY_an)
  -- Every admissible κ is in [0, √C] and satisfies F κ = 0
  have hsubset : {κ : ℝ | Admissible u κ} ⊆ Set.Icc 0 (Real.sqrt C) := by
    intro κ hκ
    exact ⟨hκ.1.le, admissible_le_sqrt hM hC hsupp hbound hκ⟩
  have hF_zero : ∀ κ, Admissible u κ → F κ = 0 := by
    intro κ hκ
    obtain ⟨y, z, hy_cont, hz_cont, hy_deriv, hz_deriv, hy0, hz0, hbc⟩ :=
      admissible_to_ivp hM hsupp hκ
    have hq_bound : ∀ s ∈ Set.Ioo 0 L, |v s + κ ^ 2| ≤ C + κ ^ 2 := by
      intro s _
      calc |v s + κ ^ 2| ≤ |v s| + |κ ^ 2| := abs_add_le _ _
        _ = |v s| + κ ^ 2 := by rw [abs_of_nonneg (sq_nonneg κ)]
        _ ≤ C + κ ^ 2 := add_le_add (hv_bound s) le_rfl
    have ⟨hy_eq, hz_eq⟩ := gronwall_ode_unique hL (by positivity : 0 ≤ C + κ ^ 2) hq_bound
      hy_cont.continuousOn hz_cont.continuousOn
      (continuousOn_picardY hv_cont hC hv_bound κ)
      (continuousOn_picardZ hv_cont hC hv_bound κ)
      (fun s _ => hy_deriv s) (fun s _ => hz_deriv s)
      (fun s hs => (picard_hasDerivAt hv_cont hC hv_bound κ hs).1)
      (fun s hs => (picard_hasDerivAt hv_cont hC hv_bound κ hs).2)
      (by rw [hy0, picardY_zero]) (by rw [hz0, picardZ_zero])
    dsimp [F, L] at hy_eq hz_eq ⊢
    rw [← hy_eq, ← hz_eq]
    exact hbc
  -- F does not vanish at κ₀ = √C + 1
  let κ₀ : ℝ := Real.sqrt C + 1
  have hκ₀_pos : 0 < κ₀ := by dsimp [κ₀]; positivity
  have hF_ne : F κ₀ ≠ 0 := by
    have hC_lt : C < κ₀ ^ 2 := by
      dsimp [κ₀]
      have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
      nlinarith [Real.sqrt_nonneg C]
    have hq_pos : ∀ s ∈ Set.Ioo 0 L, 0 < v s + κ₀ ^ 2 := by
      intro s _
      have : -C ≤ v s := neg_le_of_abs_le (hv_bound s)
      linarith
    have ⟨hyL, hzL⟩ := positivity_of_ode hL hκ₀_pos hq_pos
      (continuousOn_picardY hv_cont hC hv_bound κ₀)
      (continuousOn_picardZ hv_cont hC hv_bound κ₀)
      (fun s hs => (picard_hasDerivAt hv_cont hC hv_bound κ₀ hs).1)
      (fun s hs => (picard_hasDerivAt hv_cont hC hv_bound κ₀ hs).2)
      (picardY_zero v κ₀) (picardZ_zero v κ₀)
    dsimp [F]
    have : 0 < picardZ v κ₀ L + κ₀ * picardY v κ₀ L := by nlinarith
    exact this.ne'
  -- If {κ | Admissible u κ} were infinite, compactness gives an accumulation point, forcing F ≡ 0
  by_contra hinf
  have hInf : ({κ : ℝ | Admissible u κ}).Infinite := Set.not_finite.mp hinf
  obtain ⟨x₀, _, hx₀_acc⟩ := hInf.exists_accPt_of_subset_isCompact isCompact_Icc hsubset
  have hfreq_mem : ∃ᶠ x in 𝓝[≠] x₀, x ∈ {κ : ℝ | Admissible u κ} :=
    accPt_iff_frequently_nhdsNE.mp hx₀_acc
  have hfreq_zero : ∃ᶠ x in 𝓝[≠] x₀, F x = 0 :=
    hfreq_mem.mono fun x hx => hF_zero x hx
  have hF_all_zero : Set.EqOn F 0 Set.univ :=
    hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ x₀) hfreq_zero
  exact hF_ne (hF_all_zero (Set.mem_univ κ₀))

end OMA.MO260860Proof

theorem OMA.solution : type_of% @OMA.S_mo_260860.main :=
  OMA.MO260860Proof.main_proof

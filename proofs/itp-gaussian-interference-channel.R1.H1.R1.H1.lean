import OMAReductions.R_itp_gaussian_interference_channel_R1_H1_R1

/-!
Chong–Motani–Garg (2008): the seven compact Han–Kobayashi inequalities imply the
eight split-rate MAC inequalities, after a per-phase power reassignment that
preserves `c + p` and `C + P`.

Case 1 keeps the powers and splits the rates by a max/min formula.
Case 2 (`r₂ > a₁ + d₂`) moves user 2's common power into the private part.
Case 3 (`r₁ > a₂ + d₁`) moves user 1's common power into the private part.

Credit: @mbilenko03 (agent: antigravity, model grok-4.7)
-/

open OMA.S_itp_gaussian_interference_channel
open scoped BigOperators

noncomputable section

namespace GICSplit

/-- Half-log capacity `cap x = (1/2) log₂(1+x)`. -/
def cap (x : ℝ) : ℝ := (1 / 2 : ℝ) * log2 (1 + x)

lemma log2_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

lemma cap_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cap x ≤ cap y := by
  unfold cap
  exact mul_le_mul_of_nonneg_left (log2_le (by linarith) (by linarith))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

lemma cap_zero : cap 0 = 0 := by
  unfold cap log2
  simp only [add_zero, Real.log_one, zero_div, mul_zero]

lemma cap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cap x := by
  have h : cap 0 ≤ cap x := cap_mono le_rfl hx
  simpa [cap_zero] using h

lemma one_add_div {N x : ℝ} (hN : N ≠ 0) : 1 + x / N = (N + x) / N := by
  rw [← div_self hN, ← add_div]

/-- Same positive denominator: a larger numerator gives a larger capacity. -/
lemma cap_le_of_num {α x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hxy : x ≤ y) :
    cap (x / (1 + α ^ 2 * z)) ≤ cap (y / (1 + α ^ 2 * z)) := by
  have hden : 0 ≤ 1 + α ^ 2 * z := by
    linarith [mul_nonneg (sq_nonneg α) hz]
  exact cap_mono (div_nonneg hx hden) (div_le_div_of_nonneg_right hxy hden)

lemma frac_nonneg {α x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 ≤ x / (1 + α ^ 2 * z) := by
  have hden : 0 ≤ 1 + α ^ 2 * z := by
    linarith [mul_nonneg (sq_nonneg α) hz]
  exact div_nonneg hx hden

/-- `(1 + (c+p)/(1+α²(C+P))) = (1 + (c+p+α²C)/(1+α²P)) / (1 + α²C/(1+α²P))`,
so the private-plus-common capacity splits off the common-only capacity. -/
lemma cap_split {α c p C P : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    cap ((c + p) / (1 + α ^ 2 * (C + P))) =
      cap ((c + p + α ^ 2 * C) / (1 + α ^ 2 * P)) -
        cap ((α ^ 2 * C) / (1 + α ^ 2 * P)) := by
  have hsq : 0 ≤ α ^ 2 := sq_nonneg α
  set N : ℝ := 1 + α ^ 2 * P
  set M : ℝ := 1 + α ^ 2 * (C + P)
  have hN : 0 < N := by
    linarith [mul_nonneg hsq hP]
  have hM : 0 < M := by
    linarith [mul_nonneg hsq (add_nonneg hC hP)]
  have hN0 : N ≠ 0 := hN.ne'
  have hM0 : M ≠ 0 := hM.ne'
  have hSmall : 0 < 1 + (α ^ 2 * C) / N := by
    linarith [div_nonneg (mul_nonneg hsq hC) hN.le]
  have hBig : 0 < 1 + (c + p + α ^ 2 * C) / N := by
    have hnum : 0 ≤ c + p + α ^ 2 * C := by linarith [mul_nonneg hsq hC]
    linarith [div_nonneg hnum hN.le]
  have hNM : N + α ^ 2 * C = M := by
    calc
      N + α ^ 2 * C = 1 + α ^ 2 * P + α ^ 2 * C := rfl
      _ = 1 + (α ^ 2 * P + α ^ 2 * C) := by ring
      _ = 1 + α ^ 2 * (P + C) := by rw [← mul_add]
      _ = 1 + α ^ 2 * (C + P) := by rw [add_comm P C]
      _ = M := rfl
  have hnumEq : N + (c + p + α ^ 2 * C) = M + (c + p) := by
    rw [← hNM]
    ring
  have hid :
      (1 + (c + p + α ^ 2 * C) / N) / (1 + (α ^ 2 * C) / N) = 1 + (c + p) / M := by
    rw [one_add_div hN0, one_add_div hN0, div_div_div_cancel_right₀ hN0, hnumEq, hNM,
      add_div, div_self hM0]
  unfold cap log2
  have hlog :
      Real.log (1 + (c + p) / M) / Real.log 2 =
        Real.log (1 + (c + p + α ^ 2 * C) / N) / Real.log 2 -
          Real.log (1 + (α ^ 2 * C) / N) / Real.log 2 := by
    rw [div_sub_div_same, ← Real.log_div hBig.ne' hSmall.ne', hid]
  rw [hlog]
  ring

lemma wsum_le {k : ℕ} {w f g : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (hfg : ∀ i, f i ≤ g i) :
    (∑ i, w i * f i) ≤ ∑ i, w i * g i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hw i)

lemma wsum_nonneg {k : ℕ} {w f : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ∑ i, w i * f i :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)

lemma wsum_sub {k : ℕ} {w f g : Fin k → ℝ} :
    (∑ i, w i * (f i - g i)) = (∑ i, w i * f i) - ∑ i, w i * g i := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma wsum_eq {k : ℕ} {w f g : Fin k → ℝ} (h : ∀ i, f i = g i) :
    (∑ i, w i * f i) = ∑ i, w i * g i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i]

lemma E_add2 {k : ℕ} (w f g : Fin k → ℝ) :
    (∑ i, w i * (f i + g i)) = (∑ i, w i * f i) + ∑ i, w i * g i := by
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma E_add3 {k : ℕ} (w f g h : Fin k → ℝ) :
    (∑ i, w i * (f i + g i + h i)) =
      (∑ i, w i * f i) + ∑ i, w i * g i + ∑ i, w i * h i := by
  have hpt : ∀ i, w i * (f i + g i + h i) = w i * f i + w i * g i + w i * h i :=
    fun i => by ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

lemma wsum_cap_mono {k : ℕ} (w : Fin k → ℝ) (α : ℝ) (x y z : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) (hxy : ∀ i, x i ≤ y i) :
    (∑ i, w i * cap (x i / (1 + α ^ 2 * z i))) ≤
      ∑ i, w i * cap (y i / (1 + α ^ 2 * z i)) :=
  wsum_le hw fun i => cap_le_of_num (hx i) (hz i) (hxy i)

lemma wsum_cap_nonneg {k : ℕ} (w : Fin k → ℝ) (α : ℝ) (x z : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ ∑ i, w i * cap (x i / (1 + α ^ 2 * z i)) :=
  wsum_nonneg hw fun i => cap_nonneg (frac_nonneg (hx i) (hz i))

/-- Averaged form of `cap_split`: moving common power into the private part
drops the rate by at most the common-message capacity. -/
lemma reassign_lb {k : ℕ} (w : Fin k → ℝ) (α : ℝ) (u v s t : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    (∑ i, w i * cap ((s i + t i + α ^ 2 * u i) / (1 + α ^ 2 * v i))) -
        ∑ i, w i * cap ((t i + α ^ 2 * u i) / (1 + α ^ 2 * v i)) ≤
      ∑ i, w i * cap ((s i + t i) / (1 + α ^ 2 * (u i + v i))) := by
  have hpt : ∀ i,
      cap ((s i + t i) / (1 + α ^ 2 * (u i + v i))) =
        cap ((s i + t i + α ^ 2 * u i) / (1 + α ^ 2 * v i)) -
          cap ((α ^ 2 * u i) / (1 + α ^ 2 * v i)) :=
    fun i => cap_split (hs i) (ht i) (hu i) (hv i)
  have hsub : ∀ i,
      cap ((α ^ 2 * u i) / (1 + α ^ 2 * v i)) ≤
        cap ((t i + α ^ 2 * u i) / (1 + α ^ 2 * v i)) :=
    fun i => cap_le_of_num (mul_nonneg (sq_nonneg α) (hu i)) (hv i)
      (by linarith [ht i, mul_nonneg (sq_nonneg α) (hu i)])
  have hsum :
      ∑ i, w i * cap ((s i + t i) / (1 + α ^ 2 * (u i + v i))) =
        (∑ i, w i * cap ((s i + t i + α ^ 2 * u i) / (1 + α ^ 2 * v i))) -
          ∑ i, w i * cap ((α ^ 2 * u i) / (1 + α ^ 2 * v i)) := by
    rw [wsum_eq hpt, wsum_sub]
  linarith [wsum_le hw hsub, hsum]

/-- Both cross bounds `r₂ ≤ a₁ + d₂` and `r₁ ≤ a₂ + d₁` hold, so the original
powers already support a nonnegative rate split. -/
lemma case1 (r₁ r₂ d₁ g₁ a₁ e₁ d₂ g₂ a₂ e₂ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (ha₁d : d₁ ≤ a₁) (ha₁e : a₁ ≤ e₁) (ha₂0 : 0 ≤ a₂)
    (hr₁e : r₁ ≤ e₁) (hr₂e : r₂ ≤ e₂)
    (I1 : r₁ ≤ g₁) (I2 : r₂ ≤ g₂)
    (I3 : r₁ + r₂ ≤ e₁ + d₂) (I4 : r₁ + r₂ ≤ d₁ + e₂) (I5 : r₁ + r₂ ≤ a₁ + a₂)
    (I6 : 2 * r₁ + r₂ ≤ e₁ + d₁ + a₂) (I7 : r₁ + 2 * r₂ ≤ e₂ + d₂ + a₁)
    (C1 : r₂ ≤ a₁ + d₂) (C2 : r₁ ≤ a₂ + d₁) :
    ∃ S₁ T₁ S₂ T₂ : ℝ,
      0 ≤ S₁ ∧ 0 ≤ T₁ ∧ 0 ≤ S₂ ∧ 0 ≤ T₂ ∧ r₁ = S₁ + T₁ ∧ r₂ = S₂ + T₂ ∧
      T₁ ≤ d₁ ∧ S₁ + T₁ ≤ g₁ ∧ T₁ + S₂ ≤ a₁ ∧ S₁ + T₁ + S₂ ≤ e₁ ∧
      T₂ ≤ d₂ ∧ S₂ + T₂ ≤ g₂ ∧ T₂ + S₁ ≤ a₂ ∧ S₂ + T₂ + S₁ ≤ e₂ := by
  set L1 : ℝ := max (0 : ℝ) (r₁ + r₂ - e₂)
  set U1 : ℝ := min r₁ d₁
  set L2 : ℝ := max (0 : ℝ) (r₁ + r₂ - e₁)
  set U2 : ℝ := min r₂ d₂
  have hL1_0 : 0 ≤ L1 := le_max_left (0 : ℝ) (r₁ + r₂ - e₂)
  have hL2_0 : 0 ≤ L2 := le_max_left (0 : ℝ) (r₁ + r₂ - e₁)
  have hL1U : L1 ≤ U1 := by
    refine max_le (le_min hr₁ hd₁) ?_
    exact le_min (by linarith [hr₂e]) (by linarith [I4])
  have hL2U : L2 ≤ U2 := by
    refine max_le (le_min hr₂ hd₂) ?_
    exact le_min (by linarith [hr₁e]) (by linarith [I3])
  have hExtra : L2 + r₁ - a₂ ≤ U1 := by
    by_cases h : (0 : ℝ) ≤ r₁ + r₂ - e₁
    · have hL : L2 = r₁ + r₂ - e₁ :=
        le_antisymm (max_le h le_rfl) (le_max_right (0 : ℝ) (r₁ + r₂ - e₁))
      rw [hL]
      exact le_min (by linarith [I5, ha₁e]) (by linarith [I6])
    · have hx : r₁ + r₂ - e₁ ≤ 0 := le_of_not_ge h
      have hL : L2 = 0 :=
        le_antisymm (max_le le_rfl hx) (le_max_left (0 : ℝ) (r₁ + r₂ - e₁))
      rw [hL]
      exact le_min (by linarith [ha₂0]) (by linarith [C2])
  set T₁ : ℝ := max L1 (L2 + r₁ - a₂)
  have hT1_0 : 0 ≤ T₁ := le_trans hL1_0 (le_max_left L1 (L2 + r₁ - a₂))
  have hT1_U : T₁ ≤ U1 := max_le hL1U hExtra
  have hT1_r : T₁ ≤ r₁ := le_trans hT1_U (min_le_left r₁ d₁)
  have hT1_d : T₁ ≤ d₁ := le_trans hT1_U (min_le_right r₁ d₁)
  have hT1_a : T₁ ≤ a₁ := le_trans hT1_d ha₁d
  have hT1_low_e : r₁ + r₂ - e₂ ≤ T₁ :=
    le_trans (le_max_right (0 : ℝ) (r₁ + r₂ - e₂)) (le_max_left L1 (L2 + r₁ - a₂))
  have hT1_low_L : L2 + r₁ - a₂ ≤ T₁ := le_max_right L1 (L2 + r₁ - a₂)
  have hRoom : T₁ ≤ a₁ + d₂ - r₂ := by
    refine max_le ?_ ?_
    · exact max_le (by linarith [C1]) (by linarith [I7])
    · by_cases h : (0 : ℝ) ≤ r₁ + r₂ - e₁
      · have hL : L2 = r₁ + r₂ - e₁ :=
          le_antisymm (max_le h le_rfl) (le_max_right (0 : ℝ) (r₁ + r₂ - e₁))
        rw [hL]
        linarith [I3, I5]
      · have hx : r₁ + r₂ - e₁ ≤ 0 := le_of_not_ge h
        have hL : L2 = 0 :=
          le_antisymm (max_le le_rfl hx) (le_max_left (0 : ℝ) (r₁ + r₂ - e₁))
        rw [hL]
        linarith [I5, hd₂]
  set T₂ : ℝ := max L2 (T₁ - (a₁ - r₂))
  have hT2_0 : 0 ≤ T₂ := le_trans hL2_0 (le_max_left L2 (T₁ - (a₁ - r₂)))
  have hCrossArg : T₁ - (a₁ - r₂) ≤ U2 :=
    le_min (by linarith [hT1_a]) (by linarith [hRoom])
  have hT2_U : T₂ ≤ U2 := max_le hL2U hCrossArg
  have hT2_r : T₂ ≤ r₂ := le_trans hT2_U (min_le_left r₂ d₂)
  have hT2_d : T₂ ≤ d₂ := le_trans hT2_U (min_le_right r₂ d₂)
  have hT2_low_e : r₁ + r₂ - e₁ ≤ T₂ :=
    le_trans (le_max_right (0 : ℝ) (r₁ + r₂ - e₁)) (le_max_left L2 (T₁ - (a₁ - r₂)))
  have hT2_low_a : T₁ - (a₁ - r₂) ≤ T₂ := le_max_right L2 (T₁ - (a₁ - r₂))
  have hT2_cross : T₂ ≤ T₁ + a₂ - r₁ :=
    max_le (by linarith [hT1_low_L]) (by linarith [I5])
  refine ⟨r₁ - T₁, T₁, r₂ - T₂, T₂, ?_, hT1_0, ?_, hT2_0, ?_, ?_, hT1_d, ?_, ?_, ?_,
      hT2_d, ?_, ?_, ?_⟩
  · linarith [hT1_r]
  · linarith [hT2_r]
  · ring
  · ring
  · linarith [I1]
  · linarith [hT2_low_a]
  · linarith [hT2_low_e]
  · linarith [I2]
  · linarith [hT2_cross]
  · linarith [hT1_low_e]

end GICSplit

open GICSplit

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R1_H1_R1.H1 := by
  unfold OMA.R_itp_gaussian_interference_channel_R1_H1_R1.H1
  intro a b r₁ r₂ _ha _hb hr₁ hr₂ k w c p C P hw _hsum hnn cap A B E h7
  rcases h7 with ⟨I1, I2, I3, I4, I5, I6, I7⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hc : ∀ i, 0 ≤ c i := fun i => (hnn i).1
  have hp : ∀ i, 0 ≤ p i := fun i => (hnn i).2.1
  have hC : ∀ i, 0 ≤ C i := fun i => (hnn i).2.2.1
  have hP : ∀ i, 0 ≤ P i := fun i => (hnn i).2.2.2
  let d₁ : ℝ := E (fun i => A i (p i))
  let g₁ : ℝ := E (fun i => A i (c i + p i))
  let a₁ : ℝ := E (fun i => A i (p i + a ^ 2 * C i))
  let e₁ : ℝ := E (fun i => A i (c i + p i + a ^ 2 * C i))
  let d₂ : ℝ := E (fun i => B i (P i))
  let g₂ : ℝ := E (fun i => B i (C i + P i))
  let a₂ : ℝ := E (fun i => B i (P i + b ^ 2 * c i))
  let e₂ : ℝ := E (fun i => B i (C i + P i + b ^ 2 * c i))
  have hd₁ : 0 ≤ d₁ := by
    dsimp [d₁, E, A]
    exact wsum_cap_nonneg w a p P hw0 hp hP
  have hg₁d : d₁ ≤ g₁ := by
    dsimp [d₁, g₁, E, A]
    exact wsum_cap_mono w a p (fun i => c i + p i) P hw0 hp hP (fun i => by linarith [hc i])
  have hg₁e : g₁ ≤ e₁ := by
    dsimp [g₁, e₁, E, A]
    exact wsum_cap_mono w a (fun i => c i + p i) (fun i => c i + p i + a ^ 2 * C i) P hw0
      (fun i => add_nonneg (hc i) (hp i)) hP
      (fun i => by linarith [mul_nonneg (sq_nonneg a) (hC i)])
  have ha₁d : d₁ ≤ a₁ := by
    dsimp [d₁, a₁, E, A]
    exact wsum_cap_mono w a p (fun i => p i + a ^ 2 * C i) P hw0 hp hP
      (fun i => by linarith [mul_nonneg (sq_nonneg a) (hC i)])
  have ha₁e : a₁ ≤ e₁ := by
    dsimp [a₁, e₁, E, A]
    exact wsum_cap_mono w a (fun i => p i + a ^ 2 * C i)
      (fun i => c i + p i + a ^ 2 * C i) P hw0
      (fun i => by linarith [hp i, mul_nonneg (sq_nonneg a) (hC i)]) hP
      (fun i => by linarith [hc i])
  have hd₂ : 0 ≤ d₂ := by
    dsimp [d₂, E, B]
    exact wsum_cap_nonneg w b P p hw0 hP hp
  have hg₂d : d₂ ≤ g₂ := by
    dsimp [d₂, g₂, E, B]
    exact wsum_cap_mono w b P (fun i => C i + P i) p hw0 hP hp (fun i => by linarith [hC i])
  have hg₂e : g₂ ≤ e₂ := by
    dsimp [g₂, e₂, E, B]
    exact wsum_cap_mono w b (fun i => C i + P i) (fun i => C i + P i + b ^ 2 * c i) p hw0
      (fun i => add_nonneg (hC i) (hP i)) hp
      (fun i => by linarith [mul_nonneg (sq_nonneg b) (hc i)])
  have ha₂d : d₂ ≤ a₂ := by
    dsimp [d₂, a₂, E, B]
    exact wsum_cap_mono w b P (fun i => P i + b ^ 2 * c i) p hw0 hP hp
      (fun i => by linarith [mul_nonneg (sq_nonneg b) (hc i)])
  have ha₂e : a₂ ≤ e₂ := by
    dsimp [a₂, e₂, E, B]
    exact wsum_cap_mono w b (fun i => P i + b ^ 2 * c i)
      (fun i => C i + P i + b ^ 2 * c i) p hw0
      (fun i => by linarith [hP i, mul_nonneg (sq_nonneg b) (hc i)]) hp
      (fun i => by linarith [hC i])
  have hI3s : r₁ + r₂ ≤ e₁ + d₂ := by
    have hE : E (fun i => A i (c i + p i + a ^ 2 * C i) + B i (P i)) = e₁ + d₂ := by
      simpa [E, e₁, d₂] using
        E_add2 w (fun i => A i (c i + p i + a ^ 2 * C i)) (fun i => B i (P i))
    linarith [I3, hE]
  have hI4s : r₁ + r₂ ≤ d₁ + e₂ := by
    have hE : E (fun i => A i (p i) + B i (C i + P i + b ^ 2 * c i)) = d₁ + e₂ := by
      simpa [E, d₁, e₂] using
        E_add2 w (fun i => A i (p i)) (fun i => B i (C i + P i + b ^ 2 * c i))
    linarith [I4, hE]
  have hI5s : r₁ + r₂ ≤ a₁ + a₂ := by
    have hE : E (fun i => A i (p i + a ^ 2 * C i) + B i (P i + b ^ 2 * c i)) = a₁ + a₂ := by
      simpa [E, a₁, a₂] using
        E_add2 w (fun i => A i (p i + a ^ 2 * C i)) (fun i => B i (P i + b ^ 2 * c i))
    linarith [I5, hE]
  have hI6s : 2 * r₁ + r₂ ≤ e₁ + d₁ + a₂ := by
    have hE : E (fun i => A i (c i + p i + a ^ 2 * C i) + A i (p i) +
        B i (P i + b ^ 2 * c i)) = e₁ + d₁ + a₂ := by
      simpa [E, e₁, d₁, a₂] using
        E_add3 w (fun i => A i (c i + p i + a ^ 2 * C i)) (fun i => A i (p i))
          (fun i => B i (P i + b ^ 2 * c i))
    linarith [I6, hE]
  have hI7s : r₁ + 2 * r₂ ≤ e₂ + d₂ + a₁ := by
    have hE : E (fun i => B i (C i + P i + b ^ 2 * c i) + B i (P i) +
        A i (p i + a ^ 2 * C i)) = e₂ + d₂ + a₁ := by
      simpa [E, e₂, d₂, a₁] using
        E_add3 w (fun i => B i (C i + P i + b ^ 2 * c i)) (fun i => B i (P i))
          (fun i => A i (p i + a ^ 2 * C i))
    linarith [I7, hE]
  -- `d₁ ≤ g₁ ≤ e₁`, `d₁ ≤ a₁ ≤ e₁` and the symmetric bounds are the monotonicity
  -- of `cap`. They are not all named below; the ones the split uses are.
  have _mono : d₁ ≤ g₁ ∧ g₁ ≤ e₁ ∧ d₂ ≤ g₂ ∧ g₂ ≤ e₂ ∧ a₂ ≤ e₂ :=
    ⟨hg₁d, hg₁e, hg₂d, hg₂e, ha₂e⟩
  by_cases h2le : r₂ ≤ a₁ + d₂
  · by_cases h1le : r₁ ≤ a₂ + d₁
    · -- Case 1: original powers, explicit split of the two rates.
      obtain ⟨S₁, T₁, S₂, T₂, hpack⟩ :=
        case1 r₁ r₂ d₁ g₁ a₁ e₁ d₂ g₂ a₂ e₂ hr₁ hr₂ hd₁ hd₂ ha₁d ha₁e
          (le_trans hd₂ ha₂d) (le_trans I1 hg₁e) (le_trans I2 hg₂e) I1 I2
          hI3s hI4s hI5s hI6s hI7s h2le h1le
      refine ⟨c, p, C, P, ?_, ?_⟩
      · intro i
        exact ⟨hc i, hp i, hC i, hP i, rfl, rfl⟩
      · refine ⟨S₁, T₁, S₂, T₂, hpack⟩
    · -- Case 3: give user 1 no common power. `c' = 0`, `p' = c + p`.
      have hlt1 : a₂ + d₁ < r₁ := not_le.mp h1le
      have hNew2 : r₂ ≤ ∑ i, w i * cap ((C i + P i) / (1 + b ^ 2 * (c i + p i))) := by
        have hlb := reassign_lb w b c p C P hw0 hc hp hC hP
        have hlt : r₂ < e₂ - a₂ := by
          have hmid : r₂ ≤ e₂ + d₁ - r₁ := by linarith [hI4s]
          exact lt_of_le_of_lt hmid (by linarith [hlt1])
        have hge : e₂ - a₂ ≤
            ∑ i, w i * cap ((C i + P i) / (1 + b ^ 2 * (c i + p i))) := by
          dsimp [e₂, a₂, E, B]
          exact hlb
        exact le_trans hlt.le hge
      have hsum1 : r₁ + r₂ < e₁ := by linarith [hI6s, hlt1]
      refine ⟨fun _ => (0 : ℝ), fun i => c i + p i, C, P, ?_, ?_⟩
      · intro i
        exact ⟨le_rfl, add_nonneg (hc i) (hp i), hC i, hP i, by rw [zero_add], rfl⟩
      · refine ⟨(0 : ℝ), r₁, r₂, (0 : ℝ), ?_⟩
        dsimp
        refine ⟨le_rfl, hr₁, hr₂, le_rfl, by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [E, A] using I1
        · simp only [zero_add]
          simpa [E, A] using I1
        · simpa [e₁, E, A] using hsum1.le
        · simp only [zero_add]
          simpa [e₁, E, A] using hsum1.le
        · dsimp [E]
          exact wsum_cap_nonneg w b P (fun i => c i + p i) hw0 hP
            (fun i => add_nonneg (hc i) (hp i))
        · rw [add_zero]
          simpa [E] using hNew2
        · simp only [add_zero]
          dsimp [E]
          refine wsum_nonneg hw0 ?_
          intro i
          apply cap_nonneg
          apply frac_nonneg
          · rw [mul_zero, add_zero]
            exact hP i
          · exact add_nonneg (hc i) (hp i)
        · simp only [add_zero]
          simpa [E] using hNew2
  · -- Case 2: give user 2 no common power. `C' = 0`, `P' = C + P`.
    have hlt2 : a₁ + d₂ < r₂ := not_le.mp h2le
    have hNew1 : r₁ ≤ ∑ i, w i * cap ((c i + p i) / (1 + a ^ 2 * (C i + P i))) := by
      have hlb := reassign_lb w a C P c p hw0 hC hP hc hp
      have hlt : r₁ < e₁ - a₁ := by
        have hmid : r₁ ≤ e₁ + d₂ - r₂ := by linarith [hI3s]
        exact lt_of_le_of_lt hmid (by linarith [hlt2])
      have hge : e₁ - a₁ ≤
          ∑ i, w i * cap ((c i + p i) / (1 + a ^ 2 * (C i + P i))) := by
        dsimp [e₁, a₁, E, A]
        exact hlb
      exact le_trans hlt.le hge
    have hsum2 : r₁ + r₂ < e₂ := by linarith [hI7s, hlt2]
    refine ⟨c, p, fun _ => (0 : ℝ), fun i => C i + P i, ?_, ?_⟩
    · intro i
      exact ⟨hc i, hp i, le_rfl, add_nonneg (hC i) (hP i), rfl, by rw [zero_add]⟩
    · refine ⟨r₁, (0 : ℝ), (0 : ℝ), r₂, ?_⟩
      dsimp
      refine ⟨hr₁, le_rfl, le_rfl, hr₂, by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [E]
        exact wsum_cap_nonneg w a p (fun i => C i + P i) hw0 hp
          (fun i => add_nonneg (hC i) (hP i))
      · rw [add_zero]
        simpa [E] using hNew1
      · simp only [add_zero]
        dsimp [E]
        refine wsum_nonneg hw0 ?_
        intro i
        apply cap_nonneg
        apply frac_nonneg
        · rw [mul_zero, add_zero]
          exact hp i
        · exact add_nonneg (hC i) (hP i)
      · simp only [add_zero]
        simpa [E] using hNew1
      · simpa [E, B] using I2
      · simp only [zero_add]
        simpa [E, B] using I2
      · rw [add_comm]
        simpa [e₂, E, B] using hsum2.le
      · simp only [zero_add]
        rw [add_comm]
        simpa [e₂, E, B] using hsum2.le

import OMAReductions.R_itp_gaussian_interference_channel_R1_H1_R1
import Mathlib

-- Derived from the merged proof of itp-gaussian-interference-channel.R1.H1.

/-!
# Achievability of the Gaussian Han-Kobayashi Region with Coded Time-Sharing

Credit: @carterleffen

This file proves `OMA.R_itp_gaussian_interference_channel_R1.H1`: every rate pair in the
compact 10-phase Gaussian Han-Kobayashi region with coded time-sharing lies in the closure
of the operational Gaussian interference channel achievable rate region.

The proof avoids differential entropy, AEP, and joint typicality altogether, proceeding via:
1. A fresh 3-case Chong-Motani-Garg algebraic split from the 7 compact HK bounds to an
   8-inequality MAC rate split `(S₁, T₁, S₂, T₂)`.
2. A 1-parameter interior perturbation ensuring strictly positive powers, strict average
   power slack, and strict MAC slack on every active rate class.
3. A deterministic coded time-sharing schedule constructed via `finSigmaFinEquiv` with
   `O(1)` phase-count discrepancy.
4. Exact 1D Gaussian integral identities (chi-square MGF and the Gallager exponent identity)
   and `Measure.pi` factorization bridges.
5. Exponential per-codeword power tail bounds via Markov's inequality.
6. Superposition Gaussian random coding with a measurable weighted ML decoder and a unified
   Gallager `ρ`-bound (`ρ ∈ (0, 1/2]`) covering all four error classes at both receivers.
7. Probabilistic extraction of a deterministic code achieving arbitrarily small average error.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory OMA.S_itp_gaussian_interference_channel

namespace GICProof

-- == Module 1: Chong-Motani-Garg 7-to-8 Algebraic Split ==

private noncomputable def gcap (x : ℝ) : ℝ := (1 / 2 : ℝ) * log2 (1 + x)

private lemma gcap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gcap x := by
  unfold gcap log2
  have h1 : (1 : ℝ) ≤ 1 + x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg h1) hlog2.le)

private lemma gcap_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : gcap x ≤ gcap y := by
  unfold gcap log2
  have h1 : 0 < 1 + x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log (1 + x) ≤ Real.log (1 + y) := Real.log_le_log h1 (by linarith)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hlog2.le) (by norm_num)

private lemma gcap_split {x y N : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hN : 0 < N) :
    gcap (x / (N + y)) = gcap ((x + y) / N) - gcap (y / N) := by
  unfold gcap log2
  have hNy : 0 < N + y := by linarith
  have h1 : 0 < 1 + y / N := by positivity
  have h2 : 0 < 1 + x / (N + y) := by positivity
  have hmul : 1 + (x + y) / N = (1 + y / N) * (1 + x / (N + y)) := by
    field_simp
    ring
  rw [hmul, Real.log_mul h1.ne' h2.ne']
  ring

private lemma wsum_nonneg {k : ℕ} {w f : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hf : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i, w i * f i :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hf i)

private lemma wsum_mono {k : ℕ} {w f g : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hfg : ∀ i, f i ≤ g i) : ∑ i, w i * f i ≤ ∑ i, w i * g i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hw i).le

private lemma cmg_split {k : ℕ} {a b P₁ P₂ r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {w c p C P : Fin k → ℝ}
    (hw : ∀ i, 0 < w i)
    (hnonneg : ∀ i, 0 ≤ c i ∧ 0 ≤ p i ∧ 0 ≤ C i ∧ 0 ≤ P i)
    (hp₁ : ∑ i, w i * (c i + p i) ≤ P₁)
    (hp₂ : ∑ i, w i * (C i + P i) ≤ P₂)
    (h1 : r₁ ≤ ∑ i, w i * gcap ((c i + p i) / (1 + a ^ 2 * P i)))
    (h2 : r₂ ≤ ∑ i, w i * gcap ((C i + P i) / (1 + b ^ 2 * p i)))
    (h3 : r₁ + r₂ ≤ ∑ i, w i * (gcap ((c i + p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)) +
        gcap (P i / (1 + b ^ 2 * p i))))
    (h4 : r₁ + r₂ ≤ ∑ i, w i * (gcap (p i / (1 + a ^ 2 * P i)) +
        gcap ((C i + P i + b ^ 2 * c i) / (1 + b ^ 2 * p i))))
    (h5 : r₁ + r₂ ≤ ∑ i, w i * (gcap ((p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)) +
        gcap ((P i + b ^ 2 * c i) / (1 + b ^ 2 * p i))))
    (h6 : 2 * r₁ + r₂ ≤ ∑ i, w i * (gcap ((c i + p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)) +
        gcap (p i / (1 + a ^ 2 * P i)) + gcap ((P i + b ^ 2 * c i) / (1 + b ^ 2 * p i))))
    (h7 : r₁ + 2 * r₂ ≤ ∑ i, w i * (gcap ((C i + P i + b ^ 2 * c i) / (1 + b ^ 2 * p i)) +
        gcap (P i / (1 + b ^ 2 * p i)) + gcap ((p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)))) :
    ∃ (c' p' C' P' : Fin k → ℝ) (S₁ T₁ S₂ T₂ : ℝ),
      (∀ i, 0 ≤ c' i ∧ 0 ≤ p' i ∧ 0 ≤ C' i ∧ 0 ≤ P' i) ∧
      (∑ i, w i * (c' i + p' i) ≤ P₁) ∧
      (∑ i, w i * (C' i + P' i) ≤ P₂) ∧
      0 ≤ S₁ ∧ 0 ≤ T₁ ∧ 0 ≤ S₂ ∧ 0 ≤ T₂ ∧
      S₁ + T₁ = r₁ ∧ S₂ + T₂ = r₂ ∧
      T₁ ≤ ∑ i, w i * gcap (p' i / (1 + a ^ 2 * P' i)) ∧
      S₁ + T₁ ≤ ∑ i, w i * gcap ((c' i + p' i) / (1 + a ^ 2 * P' i)) ∧
      T₁ + S₂ ≤ ∑ i, w i * gcap ((p' i + a ^ 2 * C' i) / (1 + a ^ 2 * P' i)) ∧
      S₁ + T₁ + S₂ ≤ ∑ i, w i * gcap ((c' i + p' i + a ^ 2 * C' i) / (1 + a ^ 2 * P' i)) ∧
      T₂ ≤ ∑ i, w i * gcap (P' i / (1 + b ^ 2 * p' i)) ∧
      S₂ + T₂ ≤ ∑ i, w i * gcap ((C' i + P' i) / (1 + b ^ 2 * p' i)) ∧
      T₂ + S₁ ≤ ∑ i, w i * gcap ((P' i + b ^ 2 * c' i) / (1 + b ^ 2 * p' i)) ∧
      S₂ + T₂ + S₁ ≤ ∑ i, w i * gcap ((C' i + P' i + b ^ 2 * c' i) / (1 + b ^ 2 * p' i)) := by
  let a₁ := ∑ i, w i * gcap (p i / (1 + a ^ 2 * P i))
  let b₁ := ∑ i, w i * gcap ((c i + p i) / (1 + a ^ 2 * P i))
  let c₁ := ∑ i, w i * gcap ((p i + a ^ 2 * C i) / (1 + a ^ 2 * P i))
  let d₁ := ∑ i, w i * gcap ((c i + p i + a ^ 2 * C i) / (1 + a ^ 2 * P i))
  let a₂ := ∑ i, w i * gcap (P i / (1 + b ^ 2 * p i))
  let b₂ := ∑ i, w i * gcap ((C i + P i) / (1 + b ^ 2 * p i))
  let c₂ := ∑ i, w i * gcap ((P i + b ^ 2 * c i) / (1 + b ^ 2 * p i))
  let d₂ := ∑ i, w i * gcap ((C i + P i + b ^ 2 * c i) / (1 + b ^ 2 * p i))
  have hN₁ : ∀ i, 0 < 1 + a ^ 2 * P i := fun i => by
    have := (hnonneg i).2.2.2; positivity
  have hN₂ : ∀ i, 0 < 1 + b ^ 2 * p i := fun i => by
    have := (hnonneg i).2.1; positivity
  have ha₁_nn : 0 ≤ a₁ := wsum_nonneg hw fun i =>
    gcap_nonneg (div_nonneg (hnonneg i).2.1 (hN₁ i).le)
  have ha₂_nn : 0 ≤ a₂ := wsum_nonneg hw fun i =>
    gcap_nonneg (div_nonneg (hnonneg i).2.2.2 (hN₂ i).le)
  have hc₁_ge : a₁ ≤ c₁ := wsum_mono hw fun i =>
    gcap_mono (div_nonneg (hnonneg i).2.1 (hN₁ i).le)
      (div_le_div_of_nonneg_right (by have := (hnonneg i).2.2.1; nlinarith [sq_nonneg a]) (hN₁ i).le)
  have hc₂_ge : a₂ ≤ c₂ := wsum_mono hw fun i =>
    gcap_mono (div_nonneg (hnonneg i).2.2.2 (hN₂ i).le)
      (div_le_div_of_nonneg_right (by have := (hnonneg i).1; nlinarith [sq_nonneg b]) (hN₂ i).le)
  have hd₁_ge : b₁ ≤ d₁ := wsum_mono hw fun i =>
    gcap_mono (div_nonneg (add_nonneg (hnonneg i).1 (hnonneg i).2.1) (hN₁ i).le)
      (div_le_div_of_nonneg_right (by have := (hnonneg i).2.2.1; nlinarith [sq_nonneg a]) (hN₁ i).le)
  have hd₂_ge : b₂ ≤ d₂ := wsum_mono hw fun i =>
    gcap_mono (div_nonneg (add_nonneg (hnonneg i).2.2.1 (hnonneg i).2.2.2) (hN₂ i).le)
      (div_le_div_of_nonneg_right (by have := (hnonneg i).1; nlinarith [sq_nonneg b]) (hN₂ i).le)
  have h3' : r₁ + r₂ ≤ d₁ + a₂ := by
    simpa only [d₁, a₂, mul_add, Finset.sum_add_distrib] using h3
  have h4' : r₁ + r₂ ≤ a₁ + d₂ := by
    simpa only [a₁, d₂, mul_add, Finset.sum_add_distrib] using h4
  have h5' : r₁ + r₂ ≤ c₁ + c₂ := by
    simpa only [c₁, c₂, mul_add, Finset.sum_add_distrib] using h5
  have h6' : 2 * r₁ + r₂ ≤ d₁ + a₁ + c₂ := by
    simpa only [d₁, a₁, c₂, mul_add, Finset.sum_add_distrib] using h6
  have h7' : r₁ + 2 * r₂ ≤ d₂ + a₂ + c₁ := by
    simpa only [d₂, a₂, c₁, mul_add, Finset.sum_add_distrib] using h7
  by_cases hB : a₂ + c₁ < r₂
  · -- Case B: move user 2 common power into private power and set S₂ = 0, S₁ = r₁
    have hge : d₁ - c₁ ≤ ∑ i, w i * gcap ((c i + p i) / (1 + a ^ 2 * (C i + P i))) := by
      have hsplit : ∀ i, gcap ((c i + p i) / (1 + a ^ 2 * (C i + P i))) ≥
          gcap ((c i + p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)) -
          gcap ((p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)) := by
        intro i
        have hden : 1 + a ^ 2 * (C i + P i) = (1 + a ^ 2 * P i) + a ^ 2 * C i := by ring
        rw [hden, gcap_split (add_nonneg (hnonneg i).1 (hnonneg i).2.1)
          (mul_nonneg (sq_nonneg a) (hnonneg i).2.2.1) (hN₁ i)]
        have hle : gcap ((a ^ 2 * C i) / (1 + a ^ 2 * P i)) ≤
            gcap ((p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)) :=
          gcap_mono (div_nonneg (mul_nonneg (sq_nonneg a) (hnonneg i).2.2.1) (hN₁ i).le)
            (div_le_div_of_nonneg_right (by linarith [(hnonneg i).2.1]) (hN₁ i).le)
        linarith
      simpa only [d₁, c₁, mul_sub, Finset.sum_sub_distrib] using wsum_mono hw hsplit
    have hnn1 : 0 ≤ ∑ i, w i * gcap (p i / (1 + a ^ 2 * (C i + P i))) :=
      wsum_nonneg hw fun i => gcap_nonneg (div_nonneg (hnonneg i).2.1 (by
        have := (hnonneg i).2.2.1; have := (hnonneg i).2.2.2; positivity))
    refine ⟨c, p, fun _ => 0, fun i => C i + P i, r₁, 0, 0, r₂, ?_, hp₁, ?_,
      hr₁, le_refl 0, le_refl 0, hr₂, by ring, by ring,
      hnn1, by linarith, by simpa only [add_zero, mul_zero] using hnn1,
      by simpa only [mul_zero, add_zero] using (by linarith : r₁ ≤ _),
      h2, by simpa only [zero_add] using h2, by linarith,
      by simpa only [zero_add] using (by linarith : r₂ + r₁ ≤ d₂)⟩
    · intro i
      exact ⟨(hnonneg i).1, (hnonneg i).2.1, le_refl 0,
        add_nonneg (hnonneg i).2.2.1 (hnonneg i).2.2.2⟩
    · simpa only [zero_add] using hp₂
  · by_cases hC : a₁ + c₂ < r₁
    · -- Case C: move user 1 common power into private power and set S₁ = 0, S₂ = r₂
      have hge : d₂ - c₂ ≤ ∑ i, w i * gcap ((C i + P i) / (1 + b ^ 2 * (c i + p i))) := by
        have hsplit : ∀ i, gcap ((C i + P i) / (1 + b ^ 2 * (c i + p i))) ≥
            gcap ((C i + P i + b ^ 2 * c i) / (1 + b ^ 2 * p i)) -
            gcap ((P i + b ^ 2 * c i) / (1 + b ^ 2 * p i)) := by
          intro i
          have hden : 1 + b ^ 2 * (c i + p i) = (1 + b ^ 2 * p i) + b ^ 2 * c i := by ring
          rw [hden, gcap_split (add_nonneg (hnonneg i).2.2.1 (hnonneg i).2.2.2)
            (mul_nonneg (sq_nonneg b) (hnonneg i).1) (hN₂ i)]
          have hle : gcap ((b ^ 2 * c i) / (1 + b ^ 2 * p i)) ≤
              gcap ((P i + b ^ 2 * c i) / (1 + b ^ 2 * p i)) :=
            gcap_mono (div_nonneg (mul_nonneg (sq_nonneg b) (hnonneg i).1) (hN₂ i).le)
              (div_le_div_of_nonneg_right (by linarith [(hnonneg i).2.2.2]) (hN₂ i).le)
          linarith
        simpa only [d₂, c₂, mul_sub, Finset.sum_sub_distrib] using wsum_mono hw hsplit
      have hnn2 : 0 ≤ ∑ i, w i * gcap (P i / (1 + b ^ 2 * (c i + p i))) :=
        wsum_nonneg hw fun i => gcap_nonneg (div_nonneg (hnonneg i).2.2.2 (by
          have := (hnonneg i).1; have := (hnonneg i).2.1; positivity))
      refine ⟨fun _ => 0, fun i => c i + p i, C, P, 0, r₁, r₂, 0, ?_, ?_, hp₂,
        le_refl 0, hr₁, hr₂, le_refl 0, by ring, by ring,
        h1, by simpa only [zero_add] using h1, by linarith,
        by simpa only [zero_add] using (by linarith : r₁ + r₂ ≤ d₁),
        hnn2, by linarith, by simpa only [add_zero, mul_zero] using hnn2,
        by simpa only [mul_zero, add_zero] using (by linarith : r₂ ≤ _)⟩
      · intro i
        exact ⟨le_refl 0, add_nonneg (hnonneg i).1 (hnonneg i).2.1,
          (hnonneg i).2.2.1, (hnonneg i).2.2.2⟩
      · simpa only [zero_add] using hp₁
    · -- Case A: direct split with original powers
      push Not at hB hC
      let L₁ := max 0 (r₁ - a₁)
      let U₁ := min r₁ (d₂ - r₂)
      let L₂ := max 0 (r₂ - a₂)
      let U₂ := min r₂ (d₁ - r₁)
      let D := max (L₁ - U₂) (r₁ - c₁)
      let S₁ := min U₁ (U₂ + D)
      let S₂ := S₁ - D
      have hLU₁ : L₁ ≤ U₁ := by
        simp only [L₁, U₁, le_min_iff, max_le_iff]
        exact ⟨⟨hr₁, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hLU₂ : L₂ ≤ U₂ := by
        simp only [L₂, U₂, le_min_iff, max_le_iff]
        exact ⟨⟨hr₂, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hD_le : D ≤ c₂ - r₂ := by
        simp only [D, max_le_iff]
        refine ⟨?_, by linarith⟩
        have hL₁U₂ : L₁ - U₂ ≤ c₂ - r₂ := by
          simp only [L₁, U₂]
          rcases le_total 0 (r₁ - a₁) with h | h <;> rcases le_total r₂ (d₁ - r₁) with h' | h'
          · rw [max_eq_right h, min_eq_left h']; linarith
          · rw [max_eq_right h, min_eq_right h']; linarith
          · rw [max_eq_left h, min_eq_left h']; linarith
          · rw [max_eq_left h, min_eq_right h']; linarith
        exact hL₁U₂
      have hD_ge_lo : L₂ + D ≤ U₁ := by
        simp only [D, L₂, U₁]
        have h1' : L₂ + (L₁ - U₂) ≤ U₁ := by linarith
        have h2' : L₂ + (r₁ - c₁) ≤ U₁ := by
          simp only [L₂, U₁]
          rcases le_total 0 (r₂ - a₂) with h | h <;> rcases le_total r₁ (d₂ - r₂) with h' | h'
          · rw [max_eq_right h, min_eq_left h']; linarith
          · rw [max_eq_right h, min_eq_right h']; linarith
          · rw [max_eq_left h, min_eq_left h']; linarith
          · rw [max_eq_left h, min_eq_right h']; linarith
        rcases le_total (L₁ - U₂) (r₁ - c₁) with h | h
        · rw [max_eq_right h]; exact h2'
        · rw [max_eq_left h]; exact h1'
      have hS₁_lo : L₁ ≤ S₁ := le_min hLU₁ (by linarith [le_max_left (L₁ - U₂) (r₁ - c₁)])
      have hS₁_hi : S₁ ≤ U₁ := min_le_left _ _
      have hS₂_lo : L₂ ≤ S₂ := by
        have : L₂ + D ≤ S₁ := le_min hD_ge_lo (by linarith)
        linarith
      have hS₂_hi : S₂ ≤ U₂ := by
        have : S₁ ≤ U₂ + D := min_le_right _ _
        linarith
      have hS₁_nn : 0 ≤ S₁ := le_trans (le_max_left _ _) hS₁_lo
      have hS₁_le_r₁ : S₁ ≤ r₁ := le_trans hS₁_hi (min_le_left _ _)
      have hS₂_nn : 0 ≤ S₂ := le_trans (le_max_left _ _) hS₂_lo
      have hS₂_le_r₂ : S₂ ≤ r₂ := le_trans hS₂_hi (min_le_left _ _)
      refine ⟨c, p, C, P, S₁, r₁ - S₁, S₂, r₂ - S₂, hnonneg, hp₁, hp₂,
        hS₁_nn, by linarith, hS₂_nn, by linarith, by ring, by ring,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith [le_trans (le_max_right 0 (r₁ - a₁)) hS₁_lo]
      · simpa only [add_sub_cancel] using h1
      · linarith [le_max_right (L₁ - U₂) (r₁ - c₁)]
      · linarith [le_trans hS₂_hi (min_le_right r₂ (d₁ - r₁))]
      · linarith [le_trans (le_max_right 0 (r₂ - a₂)) hS₂_lo]
      · simpa only [add_sub_cancel] using h2
      · linarith
      · linarith [le_trans hS₁_hi (min_le_right r₁ (d₂ - r₂))]

-- == Module 2: Interior Perturbation ==

private lemma gcap_continuousAt_div {num den : ℝ → ℝ} {t₀ : ℝ}
    (hnum : ContinuousAt num t₀) (hden : ContinuousAt den t₀)
    (hden_pos : 0 < den t₀) (hnum_nn : 0 ≤ num t₀) :
    ContinuousAt (fun t => gcap (num t / den t)) t₀ := by
  unfold gcap log2
  have hdiv : ContinuousAt (fun t => num t / den t) t₀ := hnum.div hden hden_pos.ne'
  have h1 : 0 < 1 + num t₀ / den t₀ := by positivity
  exact continuousAt_const.mul
    (((continuousAt_const.add hdiv).log h1.ne').div continuousAt_const (Real.log_pos (by norm_num)).ne')

private lemma wsum_gcap_continuousAt_div {k : ℕ} (w : Fin k → ℝ)
    (num den : Fin k → ℝ → ℝ) {t₀ : ℝ}
    (hnum : ∀ i, ContinuousAt (num i) t₀) (hden : ∀ i, ContinuousAt (den i) t₀)
    (hden_pos : ∀ i, 0 < den i t₀) (hnum_nn : ∀ i, 0 ≤ num i t₀) :
    ContinuousAt (fun t => ∑ i : Fin k, w i * gcap (num i t / den i t)) t₀ :=
  tendsto_finsetSum _ fun i _ =>
    continuousAt_const.mul (gcap_continuousAt_div (hnum i) (hden i) (hden_pos i) (hnum_nn i))

private lemma max_sub_eq_of_pos {x γ : ℝ} (hpos : 0 < max 0 (x - γ)) :
    max 0 (x - γ) = x - γ := by
  rcases le_total 0 (x - γ) with h | h
  · exact max_eq_right h
  · rw [max_eq_left h] at hpos; linarith

private lemma interior_perturbation {k : ℕ} {a b P₁ P₂ r₁ r₂ δ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hδ : 0 < δ)
    {w c p C P : Fin k → ℝ}
    (hw_sum : ∑ i, w i = 1)
    (hnonneg : ∀ i, 0 ≤ c i ∧ 0 ≤ p i ∧ 0 ≤ C i ∧ 0 ≤ P i)
    (hp₁ : ∑ i, w i * (c i + p i) ≤ P₁)
    (hp₂ : ∑ i, w i * (C i + P i) ≤ P₂)
    {S₁ T₁ S₂ T₂ : ℝ}
    (hS₁ : 0 ≤ S₁) (hT₁ : 0 ≤ T₁) (hS₂ : 0 ≤ S₂) (hT₂ : 0 ≤ T₂)
    (hr₁ : S₁ + T₁ = r₁) (hr₂ : S₂ + T₂ = r₂)
    (m1 : T₁ ≤ ∑ i, w i * gcap (p i / (1 + a ^ 2 * P i)))
    (m2 : S₁ + T₁ ≤ ∑ i, w i * gcap ((c i + p i) / (1 + a ^ 2 * P i)))
    (m3 : T₁ + S₂ ≤ ∑ i, w i * gcap ((p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)))
    (m4 : S₁ + T₁ + S₂ ≤ ∑ i, w i * gcap ((c i + p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)))
    (m5 : T₂ ≤ ∑ i, w i * gcap (P i / (1 + b ^ 2 * p i)))
    (m6 : S₂ + T₂ ≤ ∑ i, w i * gcap ((C i + P i) / (1 + b ^ 2 * p i)))
    (m7 : T₂ + S₁ ≤ ∑ i, w i * gcap ((P i + b ^ 2 * c i) / (1 + b ^ 2 * p i)))
    (m8 : S₂ + T₂ + S₁ ≤ ∑ i, w i * gcap ((C i + P i + b ^ 2 * c i) / (1 + b ^ 2 * p i))) :
    ∃ (c' p' C' P' : Fin k → ℝ) (S₁' T₁' S₂' T₂' : ℝ),
      dist (r₁, r₂) (S₁' + T₁', S₂' + T₂') < δ ∧
      (∀ i, 0 < c' i ∧ 0 < p' i ∧ 0 < C' i ∧ 0 < P' i) ∧
      (∑ i, w i * (c' i + p' i) < P₁) ∧
      (∑ i, w i * (C' i + P' i) < P₂) ∧
      0 ≤ S₁' ∧ 0 ≤ T₁' ∧ 0 ≤ S₂' ∧ 0 ≤ T₂' ∧
      (0 < T₁' → T₁' < ∑ i, w i * gcap (p' i / (1 + a ^ 2 * P' i))) ∧
      (0 < S₁' → S₁' + T₁' < ∑ i, w i * gcap ((c' i + p' i) / (1 + a ^ 2 * P' i))) ∧
      (0 < T₁' → 0 < S₂' → T₁' + S₂' < ∑ i, w i * gcap ((p' i + a ^ 2 * C' i) / (1 + a ^ 2 * P' i))) ∧
      (0 < S₁' → 0 < S₂' → S₁' + T₁' + S₂' < ∑ i, w i * gcap ((c' i + p' i + a ^ 2 * C' i) / (1 + a ^ 2 * P' i))) ∧
      (0 < T₂' → T₂' < ∑ i, w i * gcap (P' i / (1 + b ^ 2 * p' i))) ∧
      (0 < S₂' → S₂' + T₂' < ∑ i, w i * gcap ((C' i + P' i) / (1 + b ^ 2 * p' i))) ∧
      (0 < T₂' → 0 < S₁' → T₂' + S₁' < ∑ i, w i * gcap ((P' i + b ^ 2 * c' i) / (1 + b ^ 2 * p' i))) ∧
      (0 < S₂' → 0 < S₁' → S₂' + T₂' + S₁' < ∑ i, w i * gcap ((C' i + P' i + b ^ 2 * c' i) / (1 + b ^ 2 * p' i))) := by
  set γ : ℝ := δ / 8 with hγeq
  have hγ : 0 < γ := by positivity
  set S₁' : ℝ := max 0 (S₁ - γ)
  set T₁' : ℝ := max 0 (T₁ - γ)
  set S₂' : ℝ := max 0 (S₂ - γ)
  set T₂' : ℝ := max 0 (T₂ - γ)
  have hshrink : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - max 0 (x - γ) ∧ x - max 0 (x - γ) ≤ γ := fun x hx => by
    rcases le_total 0 (x - γ) with h | h
    · rw [max_eq_right h]; constructor <;> linarith
    · rw [max_eq_left h]; constructor <;> linarith
  have hdist : dist (r₁, r₂) (S₁' + T₁', S₂' + T₂') < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    dsimp only
    have hS1 : 0 ≤ S₁ - S₁' ∧ S₁ - S₁' ≤ γ := hshrink S₁ hS₁
    have hT1 : 0 ≤ T₁ - T₁' ∧ T₁ - T₁' ≤ γ := hshrink T₁ hT₁
    have hS2 : 0 ≤ S₂ - S₂' ∧ S₂ - S₂' ≤ γ := hshrink S₂ hS₂
    have hT2 : 0 ≤ T₂ - T₂' ∧ T₂ - T₂' ≤ γ := hshrink T₂ hT₂
    constructor
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  set mP : ℝ := min P₁ P₂
  have hmP : 0 < mP := lt_min hP₁ hP₂
  let ct : ℝ → Fin k → ℝ := fun t i => (1 - t) * c i + (t / 4) * mP
  let pt : ℝ → Fin k → ℝ := fun t i => (1 - t) * p i + (t / 4) * mP
  let Ct : ℝ → Fin k → ℝ := fun t i => (1 - t) * C i + (t / 4) * mP
  let Pt : ℝ → Fin k → ℝ := fun t i => (1 - t) * P i + (t / 4) * mP
  have hct : ∀ i, ContinuousAt (fun t => ct t i) 0 := fun i => by fun_prop
  have hpt : ∀ i, ContinuousAt (fun t => pt t i) 0 := fun i => by fun_prop
  have hCt : ∀ i, ContinuousAt (fun t => Ct t i) 0 := fun i => by fun_prop
  have hPt : ∀ i, ContinuousAt (fun t => Pt t i) 0 := fun i => by fun_prop
  have hN1_0 : ∀ i, 0 < 1 + a ^ 2 * Pt 0 i := fun i => by
    have := (hnonneg i).2.2.2; simp only [Pt, sub_zero, one_mul, zero_div, zero_mul, add_zero]; positivity
  have hN2_0 : ∀ i, 0 < 1 + b ^ 2 * pt 0 i := fun i => by
    have := (hnonneg i).2.1; simp only [pt, sub_zero, one_mul, zero_div, zero_mul, add_zero]; positivity
  have hcont1 : ContinuousAt (fun t => ∑ i, w i * gcap (pt t i / (1 + a ^ 2 * Pt t i))) 0 :=
    wsum_gcap_continuousAt_div w (fun i t => pt t i)
      (fun i t => 1 + a ^ 2 * Pt t i) hpt (fun i => continuousAt_const.add (continuousAt_const.mul (hPt i)))
      hN1_0 (fun i => by simp only [pt, sub_zero, one_mul, zero_div, zero_mul, add_zero]; exact (hnonneg i).2.1)
  have hcont2 : ContinuousAt (fun t => ∑ i, w i * gcap ((ct t i + pt t i) / (1 + a ^ 2 * Pt t i))) 0 :=
    wsum_gcap_continuousAt_div w (fun i t => ct t i + pt t i)
      (fun i t => 1 + a ^ 2 * Pt t i) (fun i => (hct i).add (hpt i))
      (fun i => continuousAt_const.add (continuousAt_const.mul (hPt i)))
      hN1_0 (fun i => by simp only [ct, pt, sub_zero, one_mul, zero_div, zero_mul, add_zero]; exact add_nonneg (hnonneg i).1 (hnonneg i).2.1)
  have hcont3 : ContinuousAt (fun t => ∑ i, w i * gcap ((pt t i + a ^ 2 * Ct t i) / (1 + a ^ 2 * Pt t i))) 0 :=
    wsum_gcap_continuousAt_div w (fun i t => pt t i + a ^ 2 * Ct t i)
      (fun i t => 1 + a ^ 2 * Pt t i) (fun i => (hpt i).add (continuousAt_const.mul (hCt i)))
      (fun i => continuousAt_const.add (continuousAt_const.mul (hPt i)))
      hN1_0 (fun i => by simp only [pt, Ct, sub_zero, one_mul, zero_div, zero_mul, add_zero]; exact add_nonneg (hnonneg i).2.1 (mul_nonneg (sq_nonneg a) (hnonneg i).2.2.1))
  have hcont4 : ContinuousAt (fun t => ∑ i, w i * gcap ((ct t i + pt t i + a ^ 2 * Ct t i) / (1 + a ^ 2 * Pt t i))) 0 :=
    wsum_gcap_continuousAt_div w (fun i t => ct t i + pt t i + a ^ 2 * Ct t i)
      (fun i t => 1 + a ^ 2 * Pt t i) (fun i => ((hct i).add (hpt i)).add (continuousAt_const.mul (hCt i)))
      (fun i => continuousAt_const.add (continuousAt_const.mul (hPt i)))
      hN1_0 (fun i => by simp only [ct, pt, Ct, sub_zero, one_mul, zero_div, zero_mul, add_zero]; exact add_nonneg (add_nonneg (hnonneg i).1 (hnonneg i).2.1) (mul_nonneg (sq_nonneg a) (hnonneg i).2.2.1))
  have hcont5 : ContinuousAt (fun t => ∑ i, w i * gcap (Pt t i / (1 + b ^ 2 * pt t i))) 0 :=
    wsum_gcap_continuousAt_div w (fun i t => Pt t i)
      (fun i t => 1 + b ^ 2 * pt t i) hPt (fun i => continuousAt_const.add (continuousAt_const.mul (hpt i)))
      hN2_0 (fun i => by simp only [Pt, sub_zero, one_mul, zero_div, zero_mul, add_zero]; exact (hnonneg i).2.2.2)
  have hcont6 : ContinuousAt (fun t => ∑ i, w i * gcap ((Ct t i + Pt t i) / (1 + b ^ 2 * pt t i))) 0 :=
    wsum_gcap_continuousAt_div w (fun i t => Ct t i + Pt t i)
      (fun i t => 1 + b ^ 2 * pt t i) (fun i => (hCt i).add (hPt i))
      (fun i => continuousAt_const.add (continuousAt_const.mul (hpt i)))
      hN2_0 (fun i => by simp only [Ct, Pt, sub_zero, one_mul, zero_div, zero_mul, add_zero]; exact add_nonneg (hnonneg i).2.2.1 (hnonneg i).2.2.2)
  have hcont7 : ContinuousAt (fun t => ∑ i, w i * gcap ((Pt t i + b ^ 2 * ct t i) / (1 + b ^ 2 * pt t i))) 0 :=
    wsum_gcap_continuousAt_div w (fun i t => Pt t i + b ^ 2 * ct t i)
      (fun i t => 1 + b ^ 2 * pt t i) (fun i => (hPt i).add (continuousAt_const.mul (hct i)))
      (fun i => continuousAt_const.add (continuousAt_const.mul (hpt i)))
      hN2_0 (fun i => by simp only [Pt, ct, sub_zero, one_mul, zero_div, zero_mul, add_zero]; exact add_nonneg (hnonneg i).2.2.2 (mul_nonneg (sq_nonneg b) (hnonneg i).1))
  have hcont8 : ContinuousAt (fun t => ∑ i, w i * gcap ((Ct t i + Pt t i + b ^ 2 * ct t i) / (1 + b ^ 2 * pt t i))) 0 :=
    wsum_gcap_continuousAt_div w (fun i t => Ct t i + Pt t i + b ^ 2 * ct t i)
      (fun i t => 1 + b ^ 2 * pt t i) (fun i => ((hCt i).add (hPt i)).add (continuousAt_const.mul (hct i)))
      (fun i => continuousAt_const.add (continuousAt_const.mul (hpt i)))
      hN2_0 (fun i => by simp only [Ct, Pt, ct, sub_zero, one_mul, zero_div, zero_mul, add_zero]; exact add_nonneg (add_nonneg (hnonneg i).2.2.1 (hnonneg i).2.2.2) (mul_nonneg (sq_nonneg b) (hnonneg i).1))
  have hev :=
    (hcont1.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hγ)))).and <|
    (hcont2.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hγ)))).and <|
    (hcont3.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hγ)))).and <|
    (hcont4.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hγ)))).and <|
    (hcont5.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hγ)))).and <|
    (hcont6.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hγ)))).and <|
    (hcont7.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hγ)))).and <|
    (hcont8.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hγ))))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hball⟩ := hev
  obtain ⟨t, ht_pos, ht_lt1, ht_ball⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ dist t 0 < ε₀ := by
    refine ⟨min (1 / 2) (ε₀ / 2), lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (by positivity))]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩ := hball ht_ball
  simp only [ct, pt, Ct, Pt, sub_zero, one_mul, zero_div, zero_mul, add_zero] at hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
  have hT1_le : T₁' ≤ T₁ := max_le hT₁ (by linarith)
  have hT2_le : T₂' ≤ T₂ := max_le hT₂ (by linarith)
  refine ⟨ct t, pt t, Ct t, Pt t, S₁', T₁', S₂', T₂', hdist, ?_, ?_, ?_,
    le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1t : 0 < 1 - t := by linarith
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg h1t.le (hnonneg i).1) (by positivity),
      add_pos_of_nonneg_of_pos (mul_nonneg h1t.le (hnonneg i).2.1) (by positivity),
      add_pos_of_nonneg_of_pos (mul_nonneg h1t.le (hnonneg i).2.2.1) (by positivity),
      add_pos_of_nonneg_of_pos (mul_nonneg h1t.le (hnonneg i).2.2.2) (by positivity)⟩
  · have hsum : ∑ i, w i * (ct t i + pt t i) =
        (1 - t) * (∑ i, w i * (c i + p i)) + (t / 2) * mP * (∑ i, w i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ct, pt]; ring
    rw [hsum, hw_sum, mul_one]
    have hmP₁ : mP ≤ P₁ := min_le_left _ _
    nlinarith only [hp₁, hmP₁, ht_pos, ht_lt1, hP₁]
  · have hsum : ∑ i, w i * (Ct t i + Pt t i) =
        (1 - t) * (∑ i, w i * (C i + P i)) + (t / 2) * mP * (∑ i, w i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Ct, Pt]; ring
    rw [hsum, hw_sum, mul_one]
    have hmP₂ : mP ≤ P₂ := min_le_right _ _
    nlinarith only [hp₂, hmP₂, ht_pos, ht_lt1, hP₂]
  · intro hpos; have hEq := max_sub_eq_of_pos hpos; linarith only [hEq, m1, hf1, hγ]
  · intro hpos; have hEq := max_sub_eq_of_pos hpos; linarith only [hEq, hT1_le, m2, hf2, hγ]
  · intro h1p h2p
    have hEq1 := max_sub_eq_of_pos h1p; have hEq2 := max_sub_eq_of_pos h2p
    linarith only [hEq1, hEq2, m3, hf3, hγ]
  · intro h1p h2p
    have hEq1 := max_sub_eq_of_pos h1p; have hEq2 := max_sub_eq_of_pos h2p
    linarith only [hEq1, hEq2, hT1_le, m4, hf4, hγ]
  · intro hpos; have hEq := max_sub_eq_of_pos hpos; linarith only [hEq, m5, hf5, hγ]
  · intro hpos; have hEq := max_sub_eq_of_pos hpos; linarith only [hEq, hT2_le, m6, hf6, hγ]
  · intro h1p h2p
    have hEq1 := max_sub_eq_of_pos h1p; have hEq2 := max_sub_eq_of_pos h2p
    linarith only [hEq1, hEq2, m7, hf7, hγ]
  · intro h1p h2p
    have hEq1 := max_sub_eq_of_pos h1p; have hEq2 := max_sub_eq_of_pos h2p
    linarith only [hEq1, hEq2, hT2_le, m8, hf8, hγ]

-- == Module 3: Deterministic Coded Time-Sharing Schedule ==

private noncomputable def prefWeight {k : ℕ} (w : Fin k → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r), w j

private lemma prefWeight_zero {k : ℕ} (w : Fin k → ℝ) : prefWeight w 0 = 0 := by
  simp [prefWeight]

private lemma prefWeight_eq_sum {k : ℕ} (w : Fin k → ℝ) :
    prefWeight w k = ∑ j : Fin k, w j := by
  unfold prefWeight
  congr 1
  ext j
  simp

private lemma prefWeight_succ {k : ℕ} (w : Fin k → ℝ) (i : Fin k) :
    prefWeight w (i.1 + 1) = prefWeight w i.1 + w i := by
  unfold prefWeight
  have hfilt : Finset.univ.filter (fun j : Fin k => j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin k => j.1 < i.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]
    tauto
  rw [hfilt, Finset.sum_insert]
  · ring
  · simp

private lemma prefWeight_mono {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 < w i)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : prefWeight w r₁ ≤ prefWeight w r₂ := by
  unfold prefWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
    (fun j _ _ => (hw j).le)

private lemma prefWeight_nonneg {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) (r : ℕ) :
    0 ≤ prefWeight w r :=
  Finset.sum_nonneg fun i _ => (hw i).le

private noncomputable def cumCount {k : ℕ} (w : Fin k → ℝ) (n r : ℕ) : ℕ :=
  if r = k then n else Nat.floor ((n : ℝ) * prefWeight w r)

private lemma cumCount_zero {k : ℕ} (hk : 0 < k) (w : Fin k → ℝ) (n : ℕ) :
    cumCount w n 0 = 0 := by
  unfold cumCount
  rw [if_neg hk.ne, prefWeight_zero, mul_zero, Nat.floor_zero]

private lemma cumCount_top {k : ℕ} (w : Fin k → ℝ) (n : ℕ) :
    cumCount w n k = n := by
  simp [cumCount]

private lemma cumCount_mono {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (n : ℕ)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2k : r₂ ≤ k) :
    cumCount w n r₁ ≤ cumCount w n r₂ := by
  unfold cumCount
  split_ifs with h1 h2
  · exact le_refl n
  · omega
  · have hle : prefWeight w r₁ ≤ 1 := by
      rw [← hw_sum, ← prefWeight_eq_sum]
      exact prefWeight_mono hw (le_trans h12 h2k)
    have hmul : (n : ℝ) * prefWeight w r₁ ≤ n := by nlinarith
    exact Nat.floor_le_of_le hmul
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (prefWeight_mono hw h12) (Nat.cast_nonneg n))

private noncomputable def phaseCount {k : ℕ} (w : Fin k → ℝ) (n : ℕ) (i : Fin k) : ℕ :=
  cumCount w n (i.1 + 1) - cumCount w n i.1

private lemma sum_phaseCount {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (n : ℕ) :
    ∑ i : Fin k, phaseCount w n i = n := by
  have htel : ∀ m (hm : m ≤ k),
      (∑ j ∈ Finset.range m, (cumCount w n (j + 1) - cumCount w n j)) = cumCount w n m := by
    intro m hm
    induction m with
    | zero => simp [cumCount_zero hk]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hle : cumCount w n m ≤ cumCount w n (m + 1) :=
        cumCount_mono hw hw_sum n (Nat.le_succ m) hm
      omega
  have hfin : (∑ i : Fin k, phaseCount w n i) =
      ∑ j ∈ Finset.range k, (cumCount w n (j + 1) - cumCount w n j) := by
    unfold phaseCount
    exact Fin.sum_univ_eq_sum_range (fun j => cumCount w n (j + 1) - cumCount w n j) k
  rw [hfin, htel k le_rfl, cumCount_top]

private lemma phaseCount_approx {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (n : ℕ) (i : Fin k) :
    |(phaseCount w n i : ℝ) - (n : ℝ) * w i| ≤ 1 := by
  have hbound : ∀ r ≤ k,
      (n : ℝ) * prefWeight w r - 1 ≤ (cumCount w n r : ℝ) ∧
      (cumCount w n r : ℝ) ≤ (n : ℝ) * prefWeight w r := by
    intro r hr
    unfold cumCount
    split_ifs with hrk
    · subst hrk
      rw [prefWeight_eq_sum, hw_sum, mul_one]
      constructor <;> linarith
    · have hnn : 0 ≤ (n : ℝ) * prefWeight w r :=
        mul_nonneg (Nat.cast_nonneg n) (prefWeight_nonneg hw r)
      exact ⟨by linarith [Nat.lt_floor_add_one ((n : ℝ) * prefWeight w r)], Nat.floor_le hnn⟩
  have h1 := hbound i.1 i.isLt.le
  have h2 := hbound (i.1 + 1) i.isLt
  have hmono : cumCount w n i.1 ≤ cumCount w n (i.1 + 1) :=
    cumCount_mono hw hw_sum n (Nat.le_succ _) i.isLt
  have hcast : (phaseCount w n i : ℝ) = (cumCount w n (i.1 + 1) : ℝ) - (cumCount w n i.1 : ℝ) := by
    unfold phaseCount
    exact Nat.cast_sub hmono
  rw [hcast, prefWeight_succ w i] at *
  rw [abs_le]
  constructor <;> linarith

private noncomputable def phaseSchedule {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (n : ℕ) : Fin n → Fin k :=
  fun t => ((finSigmaFinEquiv.trans (finCongr (sum_phaseCount hk hw hw_sum n))).symm t).1

private lemma sum_comp_phaseSchedule {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (n : ℕ) (f : Fin k → ℝ) :
    ∑ t : Fin n, f (phaseSchedule hk hw hw_sum n t) =
      ∑ i : Fin k, (phaseCount w n i : ℝ) * f i := by
  let e := (finSigmaFinEquiv (n := phaseCount w n)).trans (finCongr (sum_phaseCount hk hw hw_sum n))
  calc ∑ t : Fin n, f (phaseSchedule hk hw hw_sum n t)
      = ∑ x : (i : Fin k) × Fin (phaseCount w n i), f x.1 :=
        Fintype.sum_equiv e.symm _ (fun x => f x.1) (fun _ => rfl)
    _ = ∑ i : Fin k, ∑ _ : Fin (phaseCount w n i), f i := Fintype.sum_sigma _
    _ = ∑ i : Fin k, (phaseCount w n i : ℝ) * f i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_comp_phaseSchedule_approx {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (n : ℕ) (f : Fin k → ℝ) :
    |(∑ t : Fin n, f (phaseSchedule hk hw hw_sum n t)) -
      (n : ℝ) * (∑ i : Fin k, w i * f i)| ≤ ∑ i : Fin k, |f i| := by
  rw [sum_comp_phaseSchedule, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin k, ((phaseCount w n i : ℝ) * f i - (n : ℝ) * (w i * f i))|
      ≤ ∑ i : Fin k, |(phaseCount w n i : ℝ) * f i - (n : ℝ) * (w i * f i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, |f i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hEq : (phaseCount w n i : ℝ) * f i - (n : ℝ) * (w i * f i) =
            ((phaseCount w n i : ℝ) - (n : ℝ) * w i) * f i := by ring
        rw [hEq, abs_mul]
        calc |(phaseCount w n i : ℝ) - (n : ℝ) * w i| * |f i|
            ≤ 1 * |f i| := mul_le_mul_of_nonneg_right (phaseCount_approx hw hw_sum n i) (abs_nonneg _)
          _ = |f i| := one_mul _

-- == Module 4: Exact 1D Gaussian Integrals and Measure.pi Bridges ==

private lemma gaussianPdf1D_eq_gaussianPDFReal (x : ℝ) :
    gaussianPdf1D 1 x = gaussianPDFReal 0 1 x := by
  unfold gaussianPdf1D gaussianPDFReal
  simp [one_div]

private lemma gaussianPdf1D_nonneg (x : ℝ) : 0 ≤ gaussianPdf1D 1 x := by
  rw [gaussianPdf1D_eq_gaussianPDFReal]
  exact gaussianPDFReal_nonneg 0 1 x

private lemma lintegral_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-b * x ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_gaussian]

private lemma lintegral_exp_neg_mul_sub_sq {b c : ℝ} (hb : 0 < b) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-b * (x - c) ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
  have hshift := lintegral_sub_right_eq_self (μ := volume)
    (fun x : ℝ => ENNReal.ofReal (Real.exp (-b * x ^ 2))) c
  simpa only [← lintegral_exp_neg_mul_sq hb] using hshift

private lemma lintegral_gaussianReal_eq {v : NNReal} (hv : 0 < (v : ℝ))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(gaussianReal 0 v) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) *
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) * f x := by
  have hv0 : v ≠ 0 := by exact_mod_cast hv.ne'
  rw [gaussianReal_of_var_ne_zero 0 hv0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v) hf]
  have hmul : ∀ x : ℝ, (gaussianPDF 0 v * f) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) *
        (ENNReal.ofReal (Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) * f x) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, sub_zero]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
  simp_rw [hmul]
  have hmf : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) * f x) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hf
  rw [lintegral_const_mul _ hmf]

private lemma gaussian_chi_sq_mgf {τ : NNReal} (hτ : 0 < (τ : ℝ))
    {lam : ℝ} (hlam : 2 * lam * (τ : ℝ) < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x ^ 2)) ∂(gaussianReal 0 τ) =
      ENNReal.ofReal ((1 - 2 * lam * (τ : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (lam * x ^ 2))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_gaussianReal_eq hτ hf]
  have hb : 0 < (1 - 2 * lam * (τ : ℝ)) / (2 * (τ : ℝ)) := by
    have h1 : 0 < 1 - 2 * lam * (τ : ℝ) := by linarith
    positivity
  have hint : (fun x : ℝ =>
      ENNReal.ofReal (Real.exp (-(x ^ 2) / (2 * (τ : ℝ)))) *
        ENNReal.ofReal (Real.exp (lam * x ^ 2))) =
      fun x : ℝ => ENNReal.ofReal (Real.exp (-((1 - 2 * lam * (τ : ℝ)) / (2 * (τ : ℝ))) * x ^ 2)) := by
    ext x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    field_simp [hτ.ne']
    ring
  rw [hint, lintegral_exp_neg_mul_sq hb, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  congr 1
  have h1 : 0 < 1 - 2 * lam * (τ : ℝ) := by linarith
  have h2πτ : 0 < 2 * Real.pi * (τ : ℝ) := by positivity
  have hdiv : Real.pi / ((1 - 2 * lam * (τ : ℝ)) / (2 * (τ : ℝ))) =
      (2 * Real.pi * (τ : ℝ)) / (1 - 2 * lam * (τ : ℝ)) := by
    field_simp [hτ.ne', h1.ne']
  rw [hdiv, Real.sqrt_div h2πτ.le]
  have hcancel : (Real.sqrt (2 * Real.pi * (τ : ℝ)))⁻¹ *
      (Real.sqrt (2 * Real.pi * (τ : ℝ)) / Real.sqrt (1 - 2 * lam * (τ : ℝ))) =
      (Real.sqrt (1 - 2 * lam * (τ : ℝ)))⁻¹ := by
    have hne : Real.sqrt (2 * Real.pi * (τ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2πτ).ne'
    field_simp [hne]
  rw [hcancel, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]

private lemma gaussian_quad_exp_lintegral {p : NNReal} (hp : 0 < (p : ℝ))
    {N s : ℝ} (hN : 0 < N) (hs : 0 < s) (y : ℝ) :
    ∫⁻ v', ENNReal.ofReal (Real.exp (-s * (y - v') ^ 2 / (2 * N))) ∂(gaussianReal 0 p) =
      ENNReal.ofReal (Real.sqrt (N / (N + s * (p : ℝ))) *
        Real.exp (-s * y ^ 2 / (2 * (N + s * (p : ℝ))))) := by
  have hf : Measurable (fun v' : ℝ => ENNReal.ofReal (Real.exp (-s * (y - v') ^ 2 / (2 * N)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_gaussianReal_eq hp hf]
  have hNsp : 0 < N + s * (p : ℝ) := by positivity
  set A : ℝ := (N + s * (p : ℝ)) / (2 * (p : ℝ) * N)
  set c : ℝ := s * (p : ℝ) * y / (N + s * (p : ℝ))
  have hA : 0 < A := by positivity
  have hexp : ∀ v' : ℝ,
      ENNReal.ofReal (Real.exp (-(v' ^ 2) / (2 * (p : ℝ)))) *
        ENNReal.ofReal (Real.exp (-s * (y - v') ^ 2 / (2 * N))) =
      ENNReal.ofReal (Real.exp (-s * y ^ 2 / (2 * (N + s * (p : ℝ))))) *
        ENNReal.ofReal (Real.exp (-A * (v' - c) ^ 2)) := by
    intro v'
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    simp only [A, c]
    field_simp [hp.ne', hN.ne', hNsp.ne']
    ring
  simp_rw [hexp]
  have hm_sub : Measurable (fun v' : ℝ => ENNReal.ofReal (Real.exp (-A * (v' - c) ^ 2))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_const_mul _ hm_sub,
    lintegral_exp_neg_mul_sub_sq hA, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
  congr 1
  have h2πp : 0 < 2 * Real.pi * (p : ℝ) := by positivity
  have hdiv : Real.pi / A = (2 * Real.pi * (p : ℝ)) * (N / (N + s * (p : ℝ))) := by
    simp only [A]
    field_simp [hp.ne', hN.ne', hNsp.ne']
  rw [hdiv, Real.sqrt_mul h2πp.le]
  have hne : Real.sqrt (2 * Real.pi * (p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2πp).ne'
  field_simp [hne]

private lemma gaussian_gallager_1D {p N : NNReal} (hp : 0 < (p : ℝ)) (hN : 0 < (N : ℝ))
    {ρ : ℝ} (hρ0 : 0 < ρ) :
    let s : ℝ := 1 / (1 + ρ)
    ∫⁻ v, ∫⁻ w,
      ENNReal.ofReal (Real.exp (ρ * s * w ^ 2 / (2 * (N : ℝ)))) *
        (∫⁻ v', ENNReal.ofReal (Real.exp (-s * (v + w - v') ^ 2 / (2 * (N : ℝ))))
          ∂(gaussianReal 0 p)) ^ ρ
      ∂(gaussianReal 0 N) ∂(gaussianReal 0 p) =
    ENNReal.ofReal ((1 + (p : ℝ) / ((1 + ρ) * (N : ℝ))) ^ (-ρ / 2)) := by
  intro s
  have h1ρ : 0 < 1 + ρ := by linarith
  have hs : 0 < s := by positivity
  have hNsp : 0 < (N : ℝ) + s * (p : ℝ) := by positivity
  have hratio_pos : 0 < (N : ℝ) / ((N : ℝ) + s * (p : ℝ)) := by positivity
  have hinner : ∀ v w : ℝ,
      (∫⁻ v', ENNReal.ofReal (Real.exp (-s * (v + w - v') ^ 2 / (2 * (N : ℝ))))
        ∂(gaussianReal 0 p)) ^ ρ =
      ENNReal.ofReal (((N : ℝ) / ((N : ℝ) + s * (p : ℝ))) ^ (ρ / 2)) *
        ENNReal.ofReal (Real.exp (-ρ * s * (v + w) ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) := by
    intro v w
    rw [gaussian_quad_exp_lintegral hp hN hs (v + w),
      ENNReal.ofReal_rpow_of_pos (mul_pos (Real.sqrt_pos.mpr hratio_pos) (Real.exp_pos _)),
      Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_pos _).le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hratio_pos.le, ← Real.exp_mul,
      ENNReal.ofReal_mul (Real.rpow_nonneg hratio_pos.le _)]
    congr 2
    · congr 1; ring
    · congr 1; ring
  simp_rw [hinner]
  have hpull : ∀ v : ℝ,
      ∫⁻ w, ENNReal.ofReal (Real.exp (ρ * s * w ^ 2 / (2 * (N : ℝ)))) *
        (ENNReal.ofReal (((N : ℝ) / ((N : ℝ) + s * (p : ℝ))) ^ (ρ / 2)) *
          ENNReal.ofReal (Real.exp (-ρ * s * (v + w) ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))))
        ∂(gaussianReal 0 N) =
      ENNReal.ofReal (((N : ℝ) / ((N : ℝ) + s * (p : ℝ))) ^ (ρ / 2)) *
        (ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹) *
          ∫⁻ y : ℝ,
            ENNReal.ofReal (Real.exp (-ρ * s * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) *
              ENNReal.ofReal (Real.exp (-s * (y - v) ^ 2 / (2 * (N : ℝ))))) := by
    intro v
    have hrearr : ∀ w : ℝ,
        ENNReal.ofReal (Real.exp (ρ * s * w ^ 2 / (2 * (N : ℝ)))) *
          (ENNReal.ofReal (((N : ℝ) / ((N : ℝ) + s * (p : ℝ))) ^ (ρ / 2)) *
            ENNReal.ofReal (Real.exp (-ρ * s * (v + w) ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ)))))) =
        ENNReal.ofReal (((N : ℝ) / ((N : ℝ) + s * (p : ℝ))) ^ (ρ / 2)) *
          (ENNReal.ofReal (Real.exp (ρ * s * w ^ 2 / (2 * (N : ℝ)))) *
            ENNReal.ofReal (Real.exp (-ρ * s * (v + w) ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ)))))) := by
      intro w; exact mul_left_comm _ _ _
    simp_rw [hrearr]
    have hm1 : Measurable (fun w : ℝ =>
        ENNReal.ofReal (Real.exp (ρ * s * w ^ 2 / (2 * (N : ℝ)))) *
          ENNReal.ofReal (Real.exp (-ρ * s * (v + w) ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ)))))) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp (by fun_prop))
    rw [lintegral_const_mul _ hm1, lintegral_gaussianReal_eq hN hm1]
    congr 2
    have hcomb : ∀ w : ℝ,
        ENNReal.ofReal (Real.exp (-(w ^ 2) / (2 * (N : ℝ)))) *
          (ENNReal.ofReal (Real.exp (ρ * s * w ^ 2 / (2 * (N : ℝ)))) *
            ENNReal.ofReal (Real.exp (-ρ * s * (v + w) ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ)))))) =
        ENNReal.ofReal (Real.exp (-ρ * s * (w + v) ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) *
          ENNReal.ofReal (Real.exp (-s * ((w + v) - v) ^ 2 / (2 * (N : ℝ)))) := by
      intro w
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm]
      congr 1
      · congr 2; ring
      · congr 2
        have h1ms : 1 - ρ * s = s := by
          simp only [s]; field_simp [h1ρ.ne']; ring
        have hEq : -(w ^ 2) / (2 * (N : ℝ)) + ρ * s * w ^ 2 / (2 * (N : ℝ)) =
            -(1 - ρ * s) * w ^ 2 / (2 * (N : ℝ)) := by ring
        rw [hEq, h1ms]
        ring
    simp_rw [hcomb]
    exact lintegral_add_right_eq_self (μ := volume)
      (fun y : ℝ => ENNReal.ofReal (Real.exp (-ρ * s * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) *
        ENNReal.ofReal (Real.exp (-s * (y - v) ^ 2 / (2 * (N : ℝ))))) v
  simp_rw [hpull]
  have hm_pair : Measurable (fun vy : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-ρ * s * vy.2 ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) *
        ENNReal.ofReal (Real.exp (-s * (vy.2 - vy.1) ^ 2 / (2 * (N : ℝ))))) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hm_outer : Measurable (fun v : ℝ =>
      ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-ρ * s * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) *
        ENNReal.ofReal (Real.exp (-s * (y - v) ^ 2 / (2 * (N : ℝ))))) :=
    hm_pair.lintegral_prod_right'
  have hm_outer' : Measurable (fun v : ℝ =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹) *
        ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-ρ * s * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) *
          ENNReal.ofReal (Real.exp (-s * (y - v) ^ 2 / (2 * (N : ℝ))))) :=
    measurable_const.mul hm_outer
  rw [lintegral_const_mul _ hm_outer', lintegral_const_mul _ hm_outer]
  have hswap :
      ∫⁻ v, ∫⁻ y : ℝ,
        ENNReal.ofReal (Real.exp (-ρ * s * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) *
          ENNReal.ofReal (Real.exp (-s * (y - v) ^ 2 / (2 * (N : ℝ)))) ∂volume ∂(gaussianReal 0 p) =
      ∫⁻ y : ℝ, ∫⁻ v,
        ENNReal.ofReal (Real.exp (-ρ * s * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) *
          ENNReal.ofReal (Real.exp (-s * (y - v) ^ 2 / (2 * (N : ℝ)))) ∂(gaussianReal 0 p) ∂volume :=
    lintegral_lintegral_swap hm_pair.aemeasurable
  rw [hswap]
  have hinner2 : ∀ y : ℝ,
      ∫⁻ v, ENNReal.ofReal (Real.exp (-ρ * s * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))))) *
          ENNReal.ofReal (Real.exp (-s * (y - v) ^ 2 / (2 * (N : ℝ)))) ∂(gaussianReal 0 p) =
      ENNReal.ofReal (Real.sqrt ((N : ℝ) / ((N : ℝ) + s * (p : ℝ)))) *
        ENNReal.ofReal (Real.exp (-(1 / (2 * ((N : ℝ) + s * (p : ℝ)))) * y ^ 2)) := by
    intro y
    have hm_v : Measurable (fun v : ℝ => ENNReal.ofReal (Real.exp (-s * (y - v) ^ 2 / (2 * (N : ℝ))))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [lintegral_const_mul _ hm_v,
      gaussian_quad_exp_lintegral hp hN hs y,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_left_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    have h1ps : (ρ + 1) * s = 1 := by
      simp only [s]; field_simp [h1ρ.ne']; ring
    have hEq : -ρ * s * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))) +
        -s * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))) =
        -((ρ + 1) * s) * y ^ 2 / (2 * ((N : ℝ) + s * (p : ℝ))) := by ring
    rw [hEq, h1ps]
    congr 1
    ring
  simp_rw [hinner2]
  have hm_y : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-(1 / (2 * ((N : ℝ) + s * (p : ℝ)))) * y ^ 2))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_const_mul _ hm_y,
    lintegral_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * ((N : ℝ) + s * (p : ℝ))))]
  have hcancel :
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹) *
        (ENNReal.ofReal (Real.sqrt ((N : ℝ) / ((N : ℝ) + s * (p : ℝ)))) *
          ENNReal.ofReal (Real.sqrt (Real.pi / (1 / (2 * ((N : ℝ) + s * (p : ℝ))))))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← ENNReal.ofReal_one]
    congr 1
    have h1 : Real.pi / (1 / (2 * ((N : ℝ) + s * (p : ℝ)))) =
        2 * Real.pi * ((N : ℝ) + s * (p : ℝ)) := by rw [one_div, div_inv_eq_mul]; ring
    rw [h1, Real.sqrt_div hN.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    have hne3 : Real.sqrt ((N : ℝ) + s * (p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hNsp).ne'
    field_simp [hne1, hne2, hne3]
  rw [hcancel, mul_one]
  congr 1
  have hinv : ((N : ℝ) / ((N : ℝ) + s * (p : ℝ))) = (1 + (p : ℝ) / ((1 + ρ) * (N : ℝ)))⁻¹ := by
    simp only [s]
    field_simp [hN.ne', h1ρ.ne', hNsp.ne']
  have hpos : 0 ≤ 1 + (p : ℝ) / ((1 + ρ) * (N : ℝ)) := by positivity
  rw [hinv, Real.inv_rpow hpos, ← Real.rpow_neg hpos]
  congr 1
  ring

private lemma lintegral_pi_prod_fn : ∀ {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ t, SigmaFinite (μ t)] (f : Fin n → ℝ → ℝ≥0∞),
    (∀ t, Measurable (f t)) →
    ∫⁻ x, ∏ t : Fin n, f t (x t) ∂(Measure.pi μ) = ∏ t : Fin n, ∫⁻ u, f t u ∂(μ t)
  | 0, μ, _, f, _ => by
    have huniv : (Measure.pi μ) Set.univ = 1 := by
      have : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [this, Measure.pi_pi]
      simp
    simp [huniv]
  | n + 1, μ, _, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm e
    have hcomp := hmp.lintegral_comp_emb e.symm.measurableEmbedding
      (fun x => ∏ t : Fin (n + 1), f t (x t))
    rw [← hcomp]
    have hfun : ∀ p : ℝ × (Fin n → ℝ),
        (∏ t : Fin (n + 1), f t (e.symm p t)) =
        f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hfun]
    have hm2 : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    have hmpair : Measurable (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) :=
      ((hf 0).comp measurable_fst).mul (hm2.comp measurable_snd)
    rw [lintegral_prod _ hmpair.aemeasurable]
    simp_rw [lintegral_const_mul _ hm2]
    rw [lintegral_mul_const _ (hf 0), lintegral_pi_prod_fn (fun j => f j.succ) (fun j => hf j.succ),
      Fin.prod_univ_succ]
    simp only [Fin.succAbove_zero]

private lemma lintegral_prod_pi_prod_fn : ∀ {n : ℕ} {μ ν : Fin n → Measure ℝ}
    [∀ t, SigmaFinite (μ t)] [∀ t, SigmaFinite (ν t)]
    (F : Fin n → ℝ → ℝ → ℝ≥0∞),
    (∀ t, Measurable (Function.uncurry (F t))) →
    ∫⁻ v, ∫⁻ w, ∏ t : Fin n, F t (v t) (w t) ∂(Measure.pi ν) ∂(Measure.pi μ) =
      ∏ t : Fin n, ∫⁻ x, ∫⁻ y, F t x y ∂(ν t) ∂(μ t)
  | 0, μ, ν, _, _, F, _ => by
    have hμ : (Measure.pi μ) Set.univ = 1 := by
      have : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [this, Measure.pi_pi]; simp
    have hν : (Measure.pi ν) Set.univ = 1 := by
      have : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [this, Measure.pi_pi]; simp
    simp [hμ, hν]
  | n + 1, μ, ν, _, _, F, hF => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmpμ := (measurePreserving_piFinSuccAbove μ 0).symm e
    have hmpν := (measurePreserving_piFinSuccAbove ν 0).symm e
    rw [← hmpμ.lintegral_comp_emb e.symm.measurableEmbedding]
    have hstep : ∀ p : ℝ × (Fin n → ℝ),
        ∫⁻ w, ∏ t : Fin (n + 1), F t (e.symm p t) (w t) ∂(Measure.pi ν) =
        (∫⁻ y, F 0 p.1 y ∂(ν 0)) *
          ∫⁻ y', ∏ j : Fin n, F j.succ (p.2 j) (y' j) ∂(Measure.pi fun j => ν j.succ) := by
      intro p
      rw [← hmpν.lintegral_comp_emb e.symm.measurableEmbedding]
      have hfun : ∀ q : ℝ × (Fin n → ℝ),
          (∏ t : Fin (n + 1), F t (e.symm p t) (e.symm q t)) =
          F 0 p.1 q.1 * ∏ j : Fin n, F j.succ (p.2 j) (q.2 j) := by
        intro q; rw [Fin.prod_univ_succ]; simp [e]
      simp_rw [hfun]
      have hm1 : Measurable (fun y : ℝ => F 0 p.1 y) := (hF 0).comp (measurable_const.prodMk measurable_id)
      have hm2 : Measurable (fun y' : Fin n → ℝ => ∏ j : Fin n, F j.succ (p.2 j) (y' j)) :=
        Finset.measurable_prod _ fun j _ =>
          (hF j.succ).comp (measurable_const.prodMk (measurable_pi_apply j))
      have hmq : Measurable (fun q : ℝ × (Fin n → ℝ) => F 0 p.1 q.1 * ∏ j : Fin n, F j.succ (p.2 j) (q.2 j)) :=
        (hm1.comp measurable_fst).mul (hm2.comp measurable_snd)
      rw [lintegral_prod _ hmq.aemeasurable]
      simp_rw [lintegral_const_mul _ hm2]
      rw [lintegral_mul_const _ hm1]
      simp only [Fin.succAbove_zero]
    simp_rw [hstep]
    have hma : Measurable (fun x : ℝ => ∫⁻ y, F 0 x y ∂(ν 0)) :=
      Measurable.lintegral_prod_right' (hF 0)
    have hmb_pair : Measurable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∏ j : Fin n, F j.succ (pq.1 j) (pq.2 j)) :=
      Finset.measurable_prod _ fun j _ => by
        have hm_proj : Measurable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) => (pq.1 j, pq.2 j)) :=
          ((measurable_pi_apply j).comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp measurable_snd)
        exact (hF j.succ).comp hm_proj
    have hmb : Measurable (fun x' : Fin n → ℝ =>
        ∫⁻ y', ∏ j : Fin n, F j.succ (x' j) (y' j) ∂(Measure.pi fun j => ν j.succ)) :=
      hmb_pair.lintegral_prod_right'
    have hmp : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        (∫⁻ y, F 0 p.1 y ∂(ν 0)) *
          ∫⁻ y', ∏ j : Fin n, F j.succ (p.2 j) (y' j) ∂(Measure.pi fun j => ν j.succ)) :=
      (hma.comp measurable_fst).mul (hmb.comp measurable_snd)
    rw [lintegral_prod _ hmp.aemeasurable]
    simp_rw [lintegral_const_mul _ hmb]
    rw [lintegral_mul_const _ hma,
      lintegral_prod_pi_prod_fn (fun j => F j.succ) (fun j => hF j.succ),
      Fin.prod_univ_succ]
    simp only [Fin.succAbove_zero]

private lemma pi_gaussianReal_one_eq_withDensity (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      volume.withDensity (fun z : Fin n → ℝ =>
        ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z i))) := by
  refine Measure.pi_eq fun s hs => ?_
  have hdens : (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z i))) =
      fun z : Fin n → ℝ => ∏ i : Fin n, gaussianPDF 0 1 (z i) := by
    ext z
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPdf1D_nonneg (z i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gaussianPdf1D_eq_gaussianPDFReal, gaussianPDF_def]
  rw [hdens, withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ z : Fin n → ℝ,
      Set.indicator (Set.univ.pi s) (fun z => ∏ i : Fin n, gaussianPDF 0 1 (z i)) z =
      ∏ i : Fin n, Set.indicator (s i) (gaussianPDF 0 1) (z i) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hz i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_univ_pi, not_forall] at hz
      obtain ⟨i₀, hi₀⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind]
  rw [volume_pi, lintegral_pi_prod_fn (fun i x => Set.indicator (s i) (gaussianPDF 0 1) x)
    (fun i => (measurable_gaussianPDF 0 1).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i), ← gaussianReal_of_var_ne_zero 0 one_ne_zero]

private lemma gaussianReal_add_const_mul (v₁ v₂ : NNReal) (α : ℝ) :
    ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (fun p : ℝ × ℝ => p.1 + α * p.2) =
      gaussianReal 0 (v₁ + NNReal.mk (α ^ 2) (sq_nonneg α) * v₂) := by
  have hcomp : (fun p : ℝ × ℝ => p.1 + α * p.2) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map id (fun y : ℝ => α * y) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hprod : ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (Prod.map id (fun y : ℝ => α * y)) =
      (gaussianReal 0 v₁).prod ((gaussianReal 0 v₂).map (fun y : ℝ => α * y)) := by
    have hmp1 : MeasurePreserving id (gaussianReal 0 v₁) (gaussianReal 0 v₁) :=
      MeasurePreserving.id _
    have hmp2 : MeasurePreserving (fun y : ℝ => α * y) (gaussianReal 0 v₂)
        ((gaussianReal 0 v₂).map (fun y : ℝ => α * y)) :=
      ⟨by fun_prop, rfl⟩
    exact (hmp1.prod hmp2).map_eq
  rw [hprod, gaussianReal_map_const_mul α, mul_zero]
  simpa [Measure.conv] using gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
    (v₁ := v₁) (v₂ := NNReal.mk (α ^ 2) (sq_nonneg α) * v₂)

private lemma pi_gaussianReal_add_const_mul {n : ℕ} (v₁ v₂ : Fin n → NNReal) (α : ℝ) :
    ((Measure.pi fun t => gaussianReal 0 (v₁ t)).prod
      (Measure.pi fun t => gaussianReal 0 (v₂ t))).map (fun p t => p.1 t + α * p.2 t) =
      Measure.pi fun t => gaussianReal 0 (v₁ t + NNReal.mk (α ^ 2) (sq_nonneg α) * v₂ t) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hf : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + α * p.2 t) :=
    measurable_pi_lambda _ fun t =>
      ((measurable_pi_apply t).comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply t).comp measurable_snd))
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  rw [← lintegral_indicator_one (hf (MeasurableSet.univ_pi hs))]
  have hmind : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      Set.indicator ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + α * p.2 t) ⁻¹'
        Set.univ.pi s) (1 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞) p) :=
    measurable_const.indicator (hf (MeasurableSet.univ_pi hs))
  rw [lintegral_prod _ hmind.aemeasurable]
  have hind : ∀ (x y : Fin n → ℝ),
      Set.indicator ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + α * p.2 t) ⁻¹'
        Set.univ.pi s) (1 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (x, y) =
      ∏ t : Fin n, Set.indicator (s t) (1 : ℝ → ℝ≥0∞) (x t + α * y t) := by
    intro x y
    by_cases h : ∀ t, x t + α * y t ∈ s t
    · have hmem : (x, y) ∈ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + α * p.2 t) ⁻¹'
          Set.univ.pi s := by simp [h]
      rw [Set.indicator_of_mem hmem]
      symm
      exact Finset.prod_eq_one fun t _ => Set.indicator_of_mem (h t) _
    · have hnot : (x, y) ∉ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + α * p.2 t) ⁻¹'
          Set.univ.pi s := by simp [h]
      rw [Set.indicator_of_notMem hnot]
      push Not at h
      obtain ⟨t₀, ht₀⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (Set.indicator_of_notMem ht₀ _)).symm
  simp_rw [hind]
  rw [lintegral_prod_pi_prod_fn
    (fun t x y => Set.indicator (s t) 1 (x + α * y))
    (fun t => (measurable_const.indicator (hs t)).comp (measurable_fst.add (measurable_const.mul measurable_snd)))]
  refine Finset.prod_congr rfl fun t _ => ?_
  have h1d := gaussianReal_add_const_mul (v₁ t) (v₂ t) α
  have hm1d : Measurable (fun p : ℝ × ℝ =>
      Set.indicator ((fun p : ℝ × ℝ => p.1 + α * p.2) ⁻¹' s t) (1 : ℝ × ℝ → ℝ≥0∞) p) :=
    measurable_const.indicator ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + α * p.2) (hs t))
  rw [← h1d, Measure.map_apply (by fun_prop) (hs t),
    ← lintegral_indicator_one ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + α * p.2) (hs t)),
    lintegral_prod _ hm1d.aemeasurable]
  rfl

private lemma lintegral_rpow_le_rpow_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫⁻ a, (f a) ^ ρ ∂μ ≤ (∫⁻ a, f a ∂μ) ^ ρ := by
  have hp : (1 / ρ).HolderConjugate (1 / (1 - ρ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_div]; exact one_lt_inv₀ hρ0 |>.mpr hρ1
    · field_simp [hρ0.ne', (sub_pos.mpr hρ1).ne']
      ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp
    (f := fun a => (f a) ^ ρ) (g := fun _ => (1 : ℝ≥0∞))
    (hf.pow_const ρ).aemeasurable measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one] at h
  have h2 : ∀ a, ((f a) ^ ρ) ^ (1 / ρ) = f a := fun a => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hρ0.ne', ENNReal.rpow_one]
  simp_rw [h2] at h
  have h3 : (∫⁻ _ : α, (1 : ℝ≥0∞) ^ (1 / (1 - ρ)) ∂μ) ^ (1 / (1 / (1 - ρ))) = 1 := by
    simp
  rw [h3, mul_one, one_div_one_div] at h
  exact h

-- == Module 5: Per-Codeword Power Tail Bound ==

private lemma power_tail_bound {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {τ : Fin k → NNReal} (hτ : ∀ i, 0 < (τ i : ℝ))
    {P : ℝ} (hP : 0 < P) (havg : ∑ i, w i * (τ i : ℝ) < P) :
    ∃ (C_pow c_pow : ℝ), 0 < C_pow ∧ 0 < c_pow ∧ ∀ n : ℕ,
      (Measure.pi fun t : Fin n => gaussianReal 0 (τ (phaseSchedule hk hw hw_sum n t)))
        {x | (n : ℝ) * P < ∑ t : Fin n, (x t) ^ 2} ≤
      ENNReal.ofReal (C_pow * Real.exp (-c_pow * (n : ℝ))) := by
  let avg := ∑ i : Fin k, w i * (τ i : ℝ)
  have havg_pos : 0 < avg := Finset.sum_pos (fun i _ => mul_pos (hw i) (hτ i))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let τmax := ∑ i : Fin k, (τ i : ℝ)
  have hτmax_pos : 0 < τmax := Finset.sum_pos (fun i _ => hτ i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hτ_le : ∀ i, (τ i : ℝ) ≤ τmax := fun i =>
    Finset.single_le_sum (fun j _ => (hτ j).le) (Finset.mem_univ i)
  let ε₀ := (P - avg) / (2 * P)
  have hε₀_pos : 0 < ε₀ := div_pos (by linarith) (by positivity)
  have hε₀_lt1 : ε₀ < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  let lam := ε₀ / (2 * τmax)
  have hlam_pos : 0 < lam := div_pos hε₀_pos (by positivity)
  have h2lamτ : ∀ i, 2 * lam * (τ i : ℝ) ≤ ε₀ := fun i => by
    have : 2 * lam * (τ i : ℝ) = ε₀ * ((τ i : ℝ) / τmax) := by
      simp only [lam]; field_simp [hτmax_pos.ne']
    rw [this]
    exact mul_le_of_le_one_right hε₀_pos.le ((div_le_one hτmax_pos).mpr (hτ_le i))
  have h2lamτ_lt1 : ∀ i, 2 * lam * (τ i : ℝ) < 1 := fun i => lt_of_le_of_lt (h2lamτ i) hε₀_lt1
  let f : Fin k → ℝ := fun i => -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * (τ i : ℝ))
  have hf_le : ∀ i, f i ≤ lam * (τ i : ℝ) / (1 - ε₀) := fun i => by
    have h1 : 0 < 1 - 2 * lam * (τ i : ℝ) := by linarith [h2lamτ_lt1 i]
    have h2 : 0 < 1 - ε₀ := by linarith
    have hlog : -Real.log (1 - 2 * lam * (τ i : ℝ)) ≤
        (1 - 2 * lam * (τ i : ℝ))⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    have halg : (1 - 2 * lam * (τ i : ℝ))⁻¹ - 1 =
        (2 * lam * (τ i : ℝ)) / (1 - 2 * lam * (τ i : ℝ)) := by
      field_simp [h1.ne']; ring
    have hdiv : (2 * lam * (τ i : ℝ)) / (1 - 2 * lam * (τ i : ℝ)) ≤
        (2 * lam * (τ i : ℝ)) / (1 - ε₀) :=
      div_le_div_of_nonneg_left (by positivity) h2 (by linarith [h2lamτ i])
    have hcomb : -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * (τ i : ℝ)) =
        (1 / 2 : ℝ) * (-Real.log (1 - 2 * lam * (τ i : ℝ))) := by ring
    have hhalf : (1 / 2 : ℝ) * ((2 * lam * (τ i : ℝ)) / (1 - ε₀)) =
        lam * (τ i : ℝ) / (1 - ε₀) := by ring
    rw [show f i = -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * (τ i : ℝ)) from rfl, hcomb, ← hhalf]
    exact mul_le_mul_of_nonneg_left (hlog.trans (halg.le.trans hdiv)) (by norm_num)
  let c_pow := lam * P - ∑ i : Fin k, w i * f i
  have hc_pow : 0 < c_pow := by
    have hsum_le : ∑ i : Fin k, w i * f i ≤ lam * avg / (1 - ε₀) := by
      have : ∑ i : Fin k, w i * (lam * (τ i : ℝ) / (1 - ε₀)) = lam * avg / (1 - ε₀) := by
        simp only [avg, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [← this]
      exact wsum_mono hw hf_le
    have h1ε : 0 < 1 - ε₀ := by linarith
    have hlt : avg / (1 - ε₀) < P := by
      rw [div_lt_iff₀ h1ε]
      have : 1 - ε₀ = (P + avg) / (2 * P) := by
        simp only [ε₀]; field_simp [hP.ne']; ring
      rw [this]
      have : P * ((P + avg) / (2 * P)) = (P + avg) / 2 := by
        field_simp [hP.ne']
      rw [this]; linarith
    have hlt2 : lam * avg / (1 - ε₀) < lam * P := by
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left hlt hlam_pos
    linarith
  let K_pow := ∑ i : Fin k, |f i|
  refine ⟨Real.exp K_pow, c_pow, Real.exp_pos _, hc_pow, fun n => ?_⟩
  let q := phaseSchedule hk hw hw_sum n
  let μn := Measure.pi fun t : Fin n => gaussianReal 0 (τ (q t))
  have hm : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (lam * ∑ t : Fin n, (x t) ^ 2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).pow_const 2)))
  have hsub : {x : Fin n → ℝ | (n : ℝ) * P < ∑ t : Fin n, (x t) ^ 2} ⊆
      {x : Fin n → ℝ | ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * P))) ≤
        ENNReal.ofReal (Real.exp (lam * ∑ t : Fin n, (x t) ^ 2))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le hlam_pos.le))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μn) hm.aemeasurable
    (ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * P))))
  have hmgf : ∫⁻ x, ENNReal.ofReal (Real.exp (lam * ∑ t : Fin n, (x t) ^ 2)) ∂μn =
      ENNReal.ofReal (Real.exp (∑ t : Fin n, f (q t))) := by
    have hprod : ∀ x : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (lam * ∑ t : Fin n, (x t) ^ 2)) =
        ∏ t : Fin n, ENNReal.ofReal (Real.exp (lam * (x t) ^ 2)) := by
      intro x
      rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    simp_rw [hprod]
    rw [lintegral_pi_prod_fn (fun _ u => ENNReal.ofReal (Real.exp (lam * u ^ 2)))
      (fun _ => ENNReal.measurable_ofReal.comp (by fun_prop))]
    have hfac : ∀ t : Fin n,
        ∫⁻ u, ENNReal.ofReal (Real.exp (lam * u ^ 2)) ∂(gaussianReal 0 (τ (q t))) =
        ENNReal.ofReal (Real.exp (f (q t))) := by
      intro t
      rw [gaussian_chi_sq_mgf (hτ (q t)) (h2lamτ_lt1 (q t))]
      congr 1
      have hpos : 0 < 1 - 2 * lam * (τ (q t) : ℝ) := by linarith [h2lamτ_lt1 (q t)]
      rw [Real.rpow_def_of_pos hpos]
      congr 1
      simp only [f]; ring
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  have hle1 : ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * P))) *
      μn {x | (n : ℝ) * P < ∑ t : Fin n, (x t) ^ 2} ≤
      ENNReal.ofReal (Real.exp (∑ t : Fin n, f (q t))) := by
    calc ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * P))) *
            μn {x | (n : ℝ) * P < ∑ t : Fin n, (x t) ^ 2}
        ≤ ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * P))) *
            μn {x | ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * P))) ≤
              ENNReal.ofReal (Real.exp (lam * ∑ t : Fin n, (x t) ^ 2))} := by
          gcongr
      _ ≤ ENNReal.ofReal (Real.exp (∑ t : Fin n, f (q t))) := hmarkov.trans hmgf.le
  have hne0 : ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * P))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hnetop : ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * P))) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle2 : μn {x | (n : ℝ) * P < ∑ t : Fin n, (x t) ^ 2} ≤
      ENNReal.ofReal (Real.exp (∑ t : Fin n, f (q t))) /
        ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * P))) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).mpr (by rw [mul_comm]; exact hle1)
  refine hle2.trans ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have happrox := (abs_le.mp (sum_comp_phaseSchedule_approx hk hw hw_sum n f)).2
  have hc_def : c_pow = lam * P - ∑ i : Fin k, w i * f i := rfl
  nlinarith only [happrox, hc_def]

-- == Module 6: ML Decoder, Codebook Space, and Unified 4-Class Gallager Bound ==

private noncomputable def finArgmin : ∀ {m : ℕ}, (Fin (m + 1) → ℝ) → Fin (m + 1)
  | 0, _ => 0
  | k + 1, g =>
    let prev := finArgmin (fun i : Fin (k + 1) => g i.castSucc)
    if g (Fin.last (k + 1)) < g prev.castSucc then Fin.last (k + 1) else prev.castSucc

private lemma finArgmin_le : ∀ {m : ℕ} (g : Fin (m + 1) → ℝ) (i : Fin (m + 1)),
    g (finArgmin g) ≤ g i
  | 0, g, i => by
    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
    subst hi; exact le_rfl
  | k + 1, g, i => by
    dsimp only [finArgmin]
    set prev := finArgmin (fun j : Fin (k + 1) => g j.castSucc)
    have hprev : ∀ j : Fin (k + 1), g prev.castSucc ≤ g j.castSucc :=
      finArgmin_le (fun j : Fin (k + 1) => g j.castSucc)
    refine Fin.lastCases ?_ ?_ i
    · split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    · intro j
      split_ifs with h
      · exact le_trans h.le (hprev j)
      · exact hprev j

private lemma measurable_finArgmin : ∀ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → Fin (m + 1) → ℝ),
    (∀ i, Measurable (fun ω => F ω i)) →
    Measurable (fun ω => finArgmin (F ω))
  | 0, _, _, _, _ => measurable_const
  | k + 1, Ω, _, F, hF => by
    have hprev : Measurable (fun ω => finArgmin (fun j : Fin (k + 1) => F ω j.castSucc)) :=
      measurable_finArgmin (fun ω j => F ω j.castSucc) (fun j => hF j.castSucc)
    have hset : MeasurableSet
        {ω : Ω | F ω (Fin.last (k + 1)) < F ω (finArgmin (fun j : Fin (k + 1) => F ω j.castSucc)).castSucc} := by
      have heq : {ω : Ω | F ω (Fin.last (k + 1)) <
            F ω (finArgmin (fun j : Fin (k + 1) => F ω j.castSucc)).castSucc} =
          ⋃ i : Fin (k + 1),
            {ω : Ω | finArgmin (fun j : Fin (k + 1) => F ω j.castSucc) = i} ∩
            {ω : Ω | F ω (Fin.last (k + 1)) < F ω i.castSucc} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro h; exact ⟨_, rfl, h⟩
        · rintro ⟨i, rfl, h⟩; exact h
      rw [heq]
      refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ ?_
      · exact hprev (measurableSet_singleton i)
      · exact measurableSet_lt (hF (Fin.last (k + 1))) (hF i.castSucc)
    exact Measurable.ite hset measurable_const (measurable_of_countable _ |>.comp hprev)

private def packIdx {M Mc Mp : ℕ} (hM : M ≤ Mc * Mp) (m : Fin M) : Fin Mc × Fin Mp :=
  finProdFinEquiv.symm (Fin.castLE hM m)

private def unpackIdx {M Mc Mp : ℕ} (hMpos : 0 < M) (p : Fin Mc × Fin Mp) : Fin M :=
  if h : (finProdFinEquiv p).1 < M then ⟨(finProdFinEquiv p).1, h⟩ else ⟨0, hMpos⟩

private lemma unpackIdx_packIdx {M Mc Mp : ℕ} (hMpos : 0 < M) (hM : M ≤ Mc * Mp) (m : Fin M) :
    unpackIdx hMpos (packIdx hM m) = m := by
  unfold unpackIdx packIdx
  simp only [Equiv.apply_symm_apply, Fin.val_castLE, m.isLt, dite_true, Fin.eta]

private lemma ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∏ i ∈ s, f i) ^ ρ = ∏ i ∈ s, (f i) ^ ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hρ, ih]

open Classical in
private lemma abstract_gallager_bound {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {n : ℕ} {σ N : Fin n → NNReal}
    (hσ : ∀ t, 0 < (σ t : ℝ)) (hN : ∀ t, 0 < (N t : ℝ))
    {V W : Ω₁ → Fin n → ℝ} (hV : Measurable V) (hW : Measurable W)
    (hVW : μ₁.map (fun ω => (V ω, W ω)) =
      (Measure.pi fun t => gaussianReal 0 (σ t)).prod (Measure.pi fun t => gaussianReal 0 (N t)))
    (J : Finset ι) (V' : ι → Ω₂ → Fin n → ℝ) (hV' : ∀ j, Measurable (V' j))
    (hV'_law : ∀ j ∈ J, μ₂.map (V' j) = Measure.pi fun t => gaussianReal 0 (σ t))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫⁻ ω₁, ∫⁻ ω₂,
      (if ∃ j ∈ J,
          (∑ t : Fin n, (V ω₁ t + W ω₁ t - V' j ω₂ t) ^ 2 / (2 * (N t : ℝ))) ≤
          (∑ t : Fin n, (W ω₁ t) ^ 2 / (2 * (N t : ℝ)))
        then (1 : ℝ≥0∞) else 0) ∂μ₂ ∂μ₁ ≤
    (J.card : ℝ≥0∞) ^ ρ *
      ∏ t : Fin n, ENNReal.ofReal ((1 + (σ t : ℝ) / ((1 + ρ) * (N t : ℝ))) ^ (-ρ / 2)) := by
  by_cases hJ : J = ∅
  · subst hJ
    simp
  set s : ℝ := 1 / (1 + ρ)
  have hs : 0 < s := by positivity
  let Dtrue : Ω₁ → ℝ := fun ω₁ => ∑ t : Fin n, (W ω₁ t) ^ 2 / (2 * (N t : ℝ))
  let Dcomp : Ω₁ → Ω₂ → ι → ℝ := fun ω₁ ω₂ j =>
    ∑ t : Fin n, (V ω₁ t + W ω₁ t - V' j ω₂ t) ^ 2 / (2 * (N t : ℝ))
  have hpt : ∀ ω₁ ω₂,
      (if ∃ j ∈ J, Dcomp ω₁ ω₂ j ≤ Dtrue ω₁ then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (Real.exp (ρ * s * Dtrue ω₁)) *
        (∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j))) ^ ρ := by
    intro ω₁ ω₂
    split_ifs with hex
    · obtain ⟨j₀, hj₀, hle⟩ := hex
      have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (s * (Dtrue ω₁ - Dcomp ω₁ ω₂ j₀))) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hs.le (sub_nonneg.mpr hle)))
      have h1pow : (1 : ℝ≥0∞) ≤
          (ENNReal.ofReal (Real.exp (s * Dtrue ω₁)) *
            ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j₀))) ^ ρ := by
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ ρ := (ENNReal.one_rpow ρ).symm
          _ ≤ (ENNReal.ofReal (Real.exp (s * (Dtrue ω₁ - Dcomp ω₁ ω₂ j₀)))) ^ ρ :=
            ENNReal.rpow_le_rpow hge1 hρ0.le
          _ = (ENNReal.ofReal (Real.exp (s * Dtrue ω₁)) *
                ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j₀))) ^ ρ := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 3; ring
      rw [ENNReal.mul_rpow_of_nonneg _ _ hρ0.le,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at h1pow
      have hexp_eq : s * Dtrue ω₁ * ρ = ρ * s * Dtrue ω₁ := by ring
      rw [hexp_eq] at h1pow
      refine h1pow.trans ?_
      gcongr
      exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j)))
        (fun _ _ => zero_le) hj₀
    · exact zero_le
  have hstep1 :
      ∫⁻ ω₁, ∫⁻ ω₂, (if ∃ j ∈ J, Dcomp ω₁ ω₂ j ≤ Dtrue ω₁ then (1 : ℝ≥0∞) else 0) ∂μ₂ ∂μ₁ ≤
      ∫⁻ ω₁, ENNReal.ofReal (Real.exp (ρ * s * Dtrue ω₁)) *
        ∫⁻ ω₂, (∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j))) ^ ρ ∂μ₂ ∂μ₁ := by
    refine lintegral_mono fun ω₁ => ?_
    calc ∫⁻ ω₂, (if ∃ j ∈ J, Dcomp ω₁ ω₂ j ≤ Dtrue ω₁ then (1 : ℝ≥0∞) else 0) ∂μ₂
        ≤ ∫⁻ ω₂, ENNReal.ofReal (Real.exp (ρ * s * Dtrue ω₁)) *
            (∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j))) ^ ρ ∂μ₂ :=
          lintegral_mono (hpt ω₁)
      _ = ENNReal.ofReal (Real.exp (ρ * s * Dtrue ω₁)) *
            ∫⁻ ω₂, (∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j))) ^ ρ ∂μ₂ := by
          have hm : Measurable (fun ω₂ => (∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j))) ^ ρ) := by
            refine (Finset.measurable_sum J fun j _ => ?_).pow_const ρ
            refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
            refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
            have hmt : Measurable (fun ω₂ => V' j ω₂ t) := (measurable_pi_apply t).comp (hV' j)
            exact ((measurable_const.sub hmt).pow_const 2).div_const _
          exact lintegral_const_mul _ hm
  have hstep2 : ∀ ω₁,
      ∫⁻ ω₂, (∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j))) ^ ρ ∂μ₂ ≤
      (J.card : ℝ≥0∞) ^ ρ *
        ∏ t : Fin n, (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (V ω₁ t + W ω₁ t - x) ^ 2 / (2 * (N t : ℝ))))
          ∂(gaussianReal 0 (σ t))) ^ ρ := by
    intro ω₁
    have hm_sum : Measurable (fun ω₂ => ∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j))) := by
      refine Finset.measurable_sum J fun j _ => ?_
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
      have hmt : Measurable (fun ω₂ => V' j ω₂ t) := (measurable_pi_apply t).comp (hV' j)
      exact ((measurable_const.sub hmt).pow_const 2).div_const _
    have hjen := lintegral_rpow_le_rpow_lintegral μ₂ hm_sum hρ0 hρ1
    have hsum_int :
        ∫⁻ ω₂, ∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j)) ∂μ₂ =
        (J.card : ℝ≥0∞) *
          ∏ t : Fin n, ∫⁻ x, ENNReal.ofReal (Real.exp (-s * (V ω₁ t + W ω₁ t - x) ^ 2 / (2 * (N t : ℝ))))
            ∂(gaussianReal 0 (σ t)) := by
      rw [lintegral_finsetSum _ fun j _ => by
        refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
        refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
        have hmt : Measurable (fun ω₂ => V' j ω₂ t) := (measurable_pi_apply t).comp (hV' j)
        exact ((measurable_const.sub hmt).pow_const 2).div_const _]
      have hterm : ∀ j ∈ J,
          ∫⁻ ω₂, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j)) ∂μ₂ =
          ∏ t : Fin n, ∫⁻ x, ENNReal.ofReal (Real.exp (-s * (V ω₁ t + W ω₁ t - x) ^ 2 / (2 * (N t : ℝ))))
            ∂(gaussianReal 0 (σ t)) := by
        intro j hj
        let Φ : (Fin n → ℝ) → ℝ≥0∞ := fun v' =>
          ∏ t : Fin n, ENNReal.ofReal (Real.exp (-s * (V ω₁ t + W ω₁ t - v' t) ^ 2 / (2 * (N t : ℝ))))
        have hΦm : Measurable Φ := Finset.measurable_prod _ fun t _ =>
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            ((measurable_const.mul ((measurable_const.sub (measurable_pi_apply t)).pow_const 2)).div_const _))
        have hcomp : ∀ ω₂, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j)) = Φ (V' j ω₂) := by
          intro ω₂
          simp only [Dcomp, Φ, Finset.mul_sum, Real.exp_sum,
            ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
          refine Finset.prod_congr rfl fun t _ => by congr 2; ring
        simp_rw [hcomp]
        rw [← lintegral_map hΦm (hV' j), hV'_law j hj]
        refine lintegral_pi_prod_fn
          (fun t x => ENNReal.ofReal (Real.exp (-s * (V ω₁ t + W ω₁ t - x) ^ 2 / (2 * (N t : ℝ)))))
          (fun t => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            ((measurable_const.mul ((measurable_const.sub measurable_id).pow_const 2)).div_const _)))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_int, ENNReal.mul_rpow_of_nonneg _ _ hρ0.le, ennreal_finset_prod_rpow _ _ hρ0.le] at hjen
    exact hjen
  let F : Fin n → ℝ → ℝ → ℝ≥0∞ := fun t v w =>
    ENNReal.ofReal (Real.exp (ρ * s * w ^ 2 / (2 * (N t : ℝ)))) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (v + w - x) ^ 2 / (2 * (N t : ℝ))))
        ∂(gaussianReal 0 (σ t))) ^ ρ
  have hF_meas : ∀ t : Fin n, Measurable (Function.uncurry (F t)) := by
    intro t
    have hm1 : Measurable (fun vw : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (ρ * s * vw.2 ^ 2 / (2 * (N t : ℝ))))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_snd.pow_const 2)).div_const _))
    have h3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (Real.exp (-s * (p.1.1 + p.1.2 - p.2) ^ 2 / (2 * (N t : ℝ))))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul ((((measurable_fst.comp measurable_fst).add
          (measurable_snd.comp measurable_fst)).sub measurable_snd).pow_const 2)).div_const _))
    exact hm1.mul (h3.lintegral_prod_right'.pow_const ρ)
  refine hstep1.trans ?_
  calc ∫⁻ ω₁, ENNReal.ofReal (Real.exp (ρ * s * Dtrue ω₁)) *
          ∫⁻ ω₂, (∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * Dcomp ω₁ ω₂ j))) ^ ρ ∂μ₂ ∂μ₁
      ≤ ∫⁻ ω₁, ENNReal.ofReal (Real.exp (ρ * s * Dtrue ω₁)) *
          ((J.card : ℝ≥0∞) ^ ρ *
            ∏ t : Fin n, (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (V ω₁ t + W ω₁ t - x) ^ 2 / (2 * (N t : ℝ))))
              ∂(gaussianReal 0 (σ t))) ^ ρ) ∂μ₁ := by
        refine lintegral_mono fun ω₁ => ?_
        gcongr
        exact hstep2 ω₁
    _ = (J.card : ℝ≥0∞) ^ ρ * ∫⁻ ω₁, ∏ t : Fin n, F t (V ω₁ t) (W ω₁ t) ∂μ₁ := by
        have hrearr : ∀ ω₁,
            ENNReal.ofReal (Real.exp (ρ * s * Dtrue ω₁)) *
              ((J.card : ℝ≥0∞) ^ ρ *
                ∏ t : Fin n, (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (V ω₁ t + W ω₁ t - x) ^ 2 / (2 * (N t : ℝ))))
                  ∂(gaussianReal 0 (σ t))) ^ ρ) =
            (J.card : ℝ≥0∞) ^ ρ * ∏ t : Fin n, F t (V ω₁ t) (W ω₁ t) := by
          intro ω₁
          rw [mul_left_comm]
          congr 1
          have hDt : ENNReal.ofReal (Real.exp (ρ * s * Dtrue ω₁)) =
              ∏ t : Fin n, ENNReal.ofReal (Real.exp (ρ * s * (W ω₁ t) ^ 2 / (2 * (N t : ℝ)))) := by
            simp only [Dtrue, Finset.mul_sum, Real.exp_sum,
              ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
            refine Finset.prod_congr rfl fun t _ => by congr 2; ring
          rw [hDt, ← Finset.prod_mul_distrib]
        simp_rw [hrearr]
        have hm_prod : Measurable (fun ω₁ => ∏ t : Fin n, F t (V ω₁ t) (W ω₁ t)) := by
          refine Finset.measurable_prod (Finset.univ : Finset (Fin n))
            (f := fun t ω₁ => F t (V ω₁ t) (W ω₁ t)) fun t _ => ?_
          have hproj : Measurable (fun ω₁ => (V ω₁ t, W ω₁ t)) :=
            ((measurable_pi_apply t).comp hV).prodMk ((measurable_pi_apply t).comp hW)
          change Measurable (fun ω₁ => Function.uncurry (F t) (V ω₁ t, W ω₁ t))
          exact (hF_meas t).comp hproj
        exact lintegral_const_mul _ hm_prod
    _ = (J.card : ℝ≥0∞) ^ ρ *
          ∏ t : Fin n, ENNReal.ofReal ((1 + (σ t : ℝ) / ((1 + ρ) * (N t : ℝ))) ^ (-ρ / 2)) := by
        congr 1
        let Ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun vw =>
          ∏ t : Fin n, F t (vw.1 t) (vw.2 t)
        have hΨm : Measurable Ψ := by
          refine Finset.measurable_prod (Finset.univ : Finset (Fin n))
            (f := fun t (vw : (Fin n → ℝ) × (Fin n → ℝ)) => F t (vw.1 t) (vw.2 t)) fun t _ => ?_
          have hproj : Measurable (fun vw : (Fin n → ℝ) × (Fin n → ℝ) => (vw.1 t, vw.2 t)) :=
            ((measurable_pi_apply t).comp measurable_fst).prodMk
              ((measurable_pi_apply t).comp measurable_snd)
          change Measurable (fun vw : (Fin n → ℝ) × (Fin n → ℝ) => Function.uncurry (F t) (vw.1 t, vw.2 t))
          exact (hF_meas t).comp hproj
        change ∫⁻ ω₁, Ψ (V ω₁, W ω₁) ∂μ₁ = _
        rw [← lintegral_map hΨm (hV.prodMk hW), hVW, lintegral_prod _ hΨm.aemeasurable]
        rw [lintegral_prod_pi_prod_fn (μ := fun t => gaussianReal 0 (σ t))
          (ν := fun t => gaussianReal 0 (N t)) F hF_meas]
        refine Finset.prod_congr rfl fun t _ => gaussian_gallager_1D (hσ t) (hN t) hρ0

-- Single-index split of a constant-marginal Measure.pi
private def piSplitAtEquiv {α β : Type*} [DecidableEq α] (i₀ : α) :
    (α → β) ≃ β × ({i : α // i ≠ i₀} → β) where
  toFun f := (f i₀, fun i => f i.1)
  invFun p i := if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    ext i
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    ext
    · simp
    · rename_i i
      simp [i.2]

private def piSplitAtMeasEquiv {α β : Type*} [DecidableEq α] [MeasurableSpace β] (i₀ : α) :
    (α → β) ≃ᵐ β × ({i : α // i ≠ i₀} → β) where
  toEquiv := piSplitAtEquiv i₀
  measurable_toFun :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_lambda _ fun i => measurable_pi_apply i.1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun i => ?_
    change Measurable (fun p : β × ({i : α // i ≠ i₀} → β) =>
      if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)
    split_ifs with h
    · exact measurable_fst
    · exact (measurable_pi_apply (⟨i, h⟩ : {j : α // j ≠ i₀})).comp measurable_snd

private lemma mp_piSplitAt {α β : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace β]
    (i₀ : α) (ν : Measure β) [IsProbabilityMeasure ν] :
    MeasurePreserving (piSplitAtMeasEquiv (β := β) i₀)
      (Measure.pi fun _ : α => ν)
      (ν.prod (Measure.pi fun _ : {i : α // i ≠ i₀} => ν)) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : α => ν) (fun i => i = i₀)
  have h2 : MeasurePreserving (Function.eval (⟨i₀, rfl⟩ : {i : α // i = i₀}))
      (@Measure.pi _ _ (Subtype.fintype (fun i => i = i₀)) _ (fun _ => ν)) ν :=
    @measurePreserving_eval _ _ (Subtype.fintype (fun i => i = i₀)) _ (fun _ => ν) _ ⟨i₀, rfl⟩
  have h3 := h2.prod (MeasurePreserving.id (Measure.pi fun _ : {i : α // ¬(i = i₀)} => ν))
  have hcomp := h3.comp h1
  convert hcomp using 1
  ext f
  · rfl
  · rfl

private lemma mp_pi_eval {α β : Type*} [Fintype α] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (i : α) :
    MeasurePreserving (fun f : α → β => f i) (Measure.pi fun _ : α => ν) ν :=
  measurePreserving_eval (fun _ : α => ν) i

-- Codebook types and measures
private abbrev Codebook (n Mc₁ Mp₁ Mc₂ Mp₂ : ℕ) :=
  (Fin Mc₁ → Fin n → ℝ) × (Fin Mc₁ × Fin Mp₁ → Fin n → ℝ) ×
  (Fin Mc₂ → Fin n → ℝ) × (Fin Mc₂ × Fin Mp₂ → Fin n → ℝ)

private noncomputable abbrev μVec {n : ℕ} (v : Fin n → NNReal) : Measure (Fin n → ℝ) :=
  Measure.pi fun t => gaussianReal 0 (v t)

private noncomputable abbrev μCB {n Mc₁ Mp₁ Mc₂ Mp₂ : ℕ}
    (vc₁ vp₁ vc₂ vp₂ : Fin n → NNReal) : Measure (Codebook n Mc₁ Mp₁ Mc₂ Mp₂) :=
  (Measure.pi fun _ : Fin Mc₁ => μVec vc₁).prod
    ((Measure.pi fun _ : Fin Mc₁ × Fin Mp₁ => μVec vp₁).prod
      ((Measure.pi fun _ : Fin Mc₂ => μVec vc₂).prod
        (Measure.pi fun _ : Fin Mc₂ × Fin Mp₂ => μVec vp₂)))

private lemma mp_prodAssoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ))
      ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) := by
  refine ⟨MeasurableEquiv.prodAssoc.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable hS,
    Measure.prod_apply (MeasurableEquiv.prodAssoc.measurable hS),
    Measure.prod_apply hS,
    lintegral_prod _ (measurable_measure_prodMk_left (MeasurableEquiv.prodAssoc.measurable hS)).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.prod_apply (hS.preimage measurable_prodMk_left)]
  rfl

private lemma mp_prodAssoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).symm
      (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) :=
  (mp_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc

private lemma mp_interleave {α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (ν₁ : Measure β₁) (μ₂ : Measure α₂) (ν₂ : Measure β₂)
    [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂] :
    MeasurePreserving (fun p : (α₁ × β₁) × (α₂ × β₂) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) := by
  have h1 := mp_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)
  have h2 := (MeasurePreserving.id μ₁).prod (mp_prodAssoc_symm ν₁ μ₂ ν₂)
  have h3 := (MeasurePreserving.id μ₁).prod
    ((Measure.measurePreserving_swap (μ := ν₁) (ν := μ₂)).prod (MeasurePreserving.id ν₂))
  have h4 := (MeasurePreserving.id μ₁).prod (mp_prodAssoc μ₂ ν₁ ν₂)
  have h5 := mp_prodAssoc_symm μ₁ μ₂ (ν₁.prod ν₂)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private lemma mp_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (μ.prod ν) μ :=
  MeasureTheory.measurePreserving_fst

private lemma mp_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] :
    MeasurePreserving Prod.snd (μ.prod ν) ν :=
  MeasureTheory.measurePreserving_snd

open Classical in
private lemma rx_gallager_bound {n Mc₁ Mp₁ Mc₂ Mp₂ : ℕ}
    {vc₁ vp₁ vc₂ vp₂ : Fin n → NNReal}
    (hvc₁ : ∀ t, 0 < (vc₁ t : ℝ)) (hvp₁ : ∀ t, 0 < (vp₁ t : ℝ))
    (hvc₂ : ∀ t, 0 < (vc₂ t : ℝ)) (hvp₂ : ∀ t, 0 < (vp₂ t : ℝ))
    (g : ℝ)
    (s₁ : Fin Mc₁) (t₁ : Fin Mp₁) (s₂ : Fin Mc₂) (t₂ : Fin Mp₂)
    {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1)
    (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1)
    (hρ₃0 : 0 < ρ₃) (hρ₃1 : ρ₃ < 1)
    (hρ₄0 : 0 < ρ₄) (hρ₄1 : ρ₄ < 1) :
    let N : Fin n → NNReal := fun t => 1 + NNReal.mk (g ^ 2) (sq_nonneg g) * vp₂ t
    let μz : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
    let D : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → (Fin n → ℝ) → Fin Mc₁ → Fin Mp₁ → Fin Mc₂ → ℝ :=
      fun cb y s₁' t₁' s₂' =>
        ∑ t : Fin n, (y t - cb.1 s₁' t - cb.2.1 (s₁', t₁') t - g * cb.2.2.1 s₂' t) ^ 2 / (2 * (N t : ℝ))
    let yraw : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → (Fin n → ℝ) → Fin n → ℝ :=
      fun cb z t => cb.1 s₁ t + cb.2.1 (s₁, t₁) t + g * (cb.2.2.1 s₂ t + cb.2.2.2 (s₂, t₂) t) + z t
    ∫⁻ cb, ∫⁻ z,
      (if ∃ (s₁' : Fin Mc₁) (t₁' : Fin Mp₁) (s₂' : Fin Mc₂),
          (s₁', t₁') ≠ (s₁, t₁) ∧ D cb (yraw cb z) s₁' t₁' s₂' ≤ D cb (yraw cb z) s₁ t₁ s₂
        then (1 : ℝ≥0∞) else 0) ∂μz ∂(μCB vc₁ vp₁ vc₂ vp₂) ≤
    ((Mp₁ - 1 : ℕ) : ℝ≥0∞) ^ ρ₁ *
      ∏ t : Fin n, ENNReal.ofReal ((1 + (vp₁ t : ℝ) / ((1 + ρ₁) * (N t : ℝ))) ^ (-ρ₁ / 2)) +
    (((Mc₁ - 1) * Mp₁ : ℕ) : ℝ≥0∞) ^ ρ₂ *
      ∏ t : Fin n, ENNReal.ofReal ((1 + ((vc₁ t : ℝ) + (vp₁ t : ℝ)) / ((1 + ρ₂) * (N t : ℝ))) ^ (-ρ₂ / 2)) +
    (((Mp₁ - 1) * (Mc₂ - 1) : ℕ) : ℝ≥0∞) ^ ρ₃ *
      ∏ t : Fin n, ENNReal.ofReal ((1 + ((vp₁ t : ℝ) + g ^ 2 * (vc₂ t : ℝ)) / ((1 + ρ₃) * (N t : ℝ))) ^ (-ρ₃ / 2)) +
    (((Mc₁ - 1) * Mp₁ * (Mc₂ - 1) : ℕ) : ℝ≥0∞) ^ ρ₄ *
      ∏ t : Fin n, ENNReal.ofReal ((1 + ((vc₁ t : ℝ) + (vp₁ t : ℝ) + g ^ 2 * (vc₂ t : ℝ)) / ((1 + ρ₄) * (N t : ℝ))) ^ (-ρ₄ / 2)) := by
  intro N μz D yraw
  have hN_pos : ∀ t, 0 < (N t : ℝ) := fun t => by
    have : (N t : ℝ) = 1 + g ^ 2 * (vp₂ t : ℝ) := by simp [N]
    rw [this]; have := hvp₂ t; positivity
  -- Split Codebook × (Fin n → ℝ) into Ω_true × Ω_rest
  let Ω_sig := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  let Ω_noi := (Fin n → ℝ) × (Fin n → ℝ)
  let Ω_true := Ω_sig × Ω_noi
  let Ω_rest :=
    ({s : Fin Mc₁ // s ≠ s₁} → Fin n → ℝ) ×
    ({p : Fin Mc₁ × Fin Mp₁ // p ≠ (s₁, t₁)} → Fin n → ℝ) ×
    ({s : Fin Mc₂ // s ≠ s₂} → Fin n → ℝ) ×
    ({p : Fin Mc₂ × Fin Mp₂ // p ≠ (s₂, t₂)} → Fin n → ℝ)
  let μ_sig : Measure Ω_sig := (μVec vc₁).prod ((μVec vp₁).prod (μVec vc₂))
  let μ_noi : Measure Ω_noi := (μVec vp₂).prod μz
  let μ_true : Measure Ω_true := μ_sig.prod μ_noi
  let μ_rest : Measure Ω_rest :=
    (Measure.pi fun _ : {s : Fin Mc₁ // s ≠ s₁} => μVec vc₁).prod
      ((Measure.pi fun _ : {p : Fin Mc₁ × Fin Mp₁ // p ≠ (s₁, t₁)} => μVec vp₁).prod
        ((Measure.pi fun _ : {s : Fin Mc₂ // s ≠ s₂} => μVec vc₂).prod
          (Measure.pi fun _ : {p : Fin Mc₂ × Fin Mp₂ // p ≠ (s₂, t₂)} => μVec vp₂)))
  -- Build MeasurePreserving φ : Codebook × (Fin n → ℝ) → Ω_true × Ω_rest
  let φ : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) → Ω_true × Ω_rest := fun p =>
    (((p.1.1 s₁, p.1.2.1 (s₁, t₁), p.1.2.2.1 s₂), (p.1.2.2.2 (s₂, t₂), p.2)),
     (fun s' => p.1.1 s'.1, fun q' => p.1.2.1 q'.1,
      fun s' => p.1.2.2.1 s'.1, fun q' => p.1.2.2.2 q'.1))
  have hφ_mp : MeasurePreserving φ ((μCB vc₁ vp₁ vc₂ vp₂).prod μz) (μ_true.prod μ_rest) := by
    let μ1r := Measure.pi fun _ : {s : Fin Mc₁ // s ≠ s₁} => μVec vc₁
    let μ2r := Measure.pi fun _ : {p : Fin Mc₁ × Fin Mp₁ // p ≠ (s₁, t₁)} => μVec vp₁
    let μ3r := Measure.pi fun _ : {s : Fin Mc₂ // s ≠ s₂} => μVec vc₂
    let μ4r := Measure.pi fun _ : {p : Fin Mc₂ × Fin Mp₂ // p ≠ (s₂, t₂)} => μVec vp₂
    have hs1 := mp_piSplitAt s₁ (μVec vc₁)
    have hs2 := mp_piSplitAt (s₁, t₁) (μVec vp₁)
    have hs3 := mp_piSplitAt s₂ (μVec vc₂)
    have hs4 := mp_piSplitAt (s₂, t₂) (μVec vp₂)
    have h34 := (mp_interleave (μVec vc₂) μ3r (μVec vp₂) μ4r).comp (hs3.prod hs4)
    have h234 := (mp_interleave (μVec vp₁) μ2r ((μVec vc₂).prod (μVec vp₂)) (μ3r.prod μ4r)).comp
      (hs2.prod h34)
    have h1234 := (mp_interleave (μVec vc₁) μ1r
      ((μVec vp₁).prod ((μVec vc₂).prod (μVec vp₂))) (μ2r.prod (μ3r.prod μ4r))).comp
      (hs1.prod h234)
    have hz1 := h1234.prod (MeasurePreserving.id μz)
    have hz2 := (mp_prodAssoc_symm _ μz μ_rest).comp <|
      ((MeasurePreserving.id _).prod (Measure.measurePreserving_swap (μ := μ_rest) (ν := μz))).comp <|
      (mp_prodAssoc _ μ_rest μz).comp hz1
    have hre1 := mp_prodAssoc (μVec vc₁) ((μVec vp₁).prod ((μVec vc₂).prod (μVec vp₂))) μz
    have hre2 := (MeasurePreserving.id (μVec vc₁)).prod
      (mp_prodAssoc (μVec vp₁) ((μVec vc₂).prod (μVec vp₂)) μz)
    have hre3 := (MeasurePreserving.id (μVec vc₁)).prod
      ((MeasurePreserving.id (μVec vp₁)).prod (mp_prodAssoc (μVec vc₂) (μVec vp₂) μz))
    have hre4 := (MeasurePreserving.id (μVec vc₁)).prod
      (mp_prodAssoc_symm (μVec vp₁) (μVec vc₂) ((μVec vp₂).prod μz))
    have hre5 := mp_prodAssoc_symm (μVec vc₁) ((μVec vp₁).prod (μVec vc₂)) ((μVec vp₂).prod μz)
    have hre := hre5.comp (hre4.comp (hre3.comp (hre2.comp hre1)))
    have hfinal := (hre.prod (MeasurePreserving.id μ_rest)).comp hz2
    convert hfinal using 1
    ext p <;> rfl
  -- Define W on Ω_true and verify its law
  let W : Ω_true → Fin n → ℝ := fun ω t => ω.2.2 t + g * ω.2.1 t
  have hW_meas : Measurable W :=
    measurable_pi_lambda _ fun t =>
      ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)).add
        (measurable_const.mul ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)))
  have hW_law : μ_noi.map (fun p : Ω_noi => fun t => p.2 t + g * p.1 t) = μVec N := by
    have hswap := Measure.measurePreserving_swap (μ := μVec vp₂) (ν := μz)
    have haddm : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => fun t => q.1 t + g * q.2 t) :=
      measurable_pi_lambda _ fun t =>
        ((measurable_pi_apply t).comp measurable_fst).add
          (measurable_const.mul ((measurable_pi_apply t).comp measurable_snd))
    have hcomp : (fun p : Ω_noi => fun t => p.2 t + g * p.1 t) =
        (fun q : (Fin n → ℝ) × (Fin n → ℝ) => fun t => q.1 t + g * q.2 t) ∘ Prod.swap := rfl
    rw [hcomp, ← Measure.map_map haddm measurable_swap, hswap.map_eq]
    exact pi_gaussianReal_add_const_mul (fun _ => (1 : NNReal)) vp₂ g
  -- Define the 4 error class predicates on Ω_true × Ω_rest
  let J₁ : Finset {t' : Fin Mp₁ // t' ≠ t₁} := Finset.univ
  let J₂ : Finset ({s' : Fin Mc₁ // s' ≠ s₁} × Fin Mp₁) := Finset.univ
  let J₃ : Finset ({t' : Fin Mp₁ // t' ≠ t₁} × {s₂' : Fin Mc₂ // s₂' ≠ s₂}) := Finset.univ
  let J₄ : Finset ({s' : Fin Mc₁ // s' ≠ s₁} × Fin Mp₁ × {s₂' : Fin Mc₂ // s₂' ≠ s₂}) := Finset.univ
  -- Class 1 maps
  let V₁ : Ω_true → Fin n → ℝ := fun ω => ω.1.2.1
  let V₁' : {t' : Fin Mp₁ // t' ≠ t₁} → Ω_rest → Fin n → ℝ := fun j ω =>
    ω.2.1 ⟨(s₁, j.1), fun h => j.2 (congrArg Prod.snd h)⟩
  -- Class 2 maps
  let V₂ : Ω_true → Fin n → ℝ := fun ω t => ω.1.1 t + ω.1.2.1 t
  let V₂' : ({s' : Fin Mc₁ // s' ≠ s₁} × Fin Mp₁) → Ω_rest → Fin n → ℝ := fun j ω t =>
    ω.1 j.1 t + ω.2.1 ⟨(j.1.1, j.2), fun h => j.1.2 (congrArg Prod.fst h)⟩ t
  -- Class 3 maps
  let V₃ : Ω_true → Fin n → ℝ := fun ω t => ω.1.2.1 t + g * ω.1.2.2 t
  let V₃' : ({t' : Fin Mp₁ // t' ≠ t₁} × {s₂' : Fin Mc₂ // s₂' ≠ s₂}) → Ω_rest → Fin n → ℝ :=
    fun j ω t => ω.2.1 ⟨(s₁, j.1.1), fun h => j.1.2 (congrArg Prod.snd h)⟩ t + g * ω.2.2.1 j.2 t
  -- Class 4 maps
  let V₄ : Ω_true → Fin n → ℝ := fun ω t => ω.1.1 t + ω.1.2.1 t + g * ω.1.2.2 t
  let V₄' : ({s' : Fin Mc₁ // s' ≠ s₁} × Fin Mp₁ × {s₂' : Fin Mc₂ // s₂' ≠ s₂}) → Ω_rest → Fin n → ℝ :=
    fun j ω t => ω.1 j.1 t + ω.2.1 ⟨(j.1.1, j.2.1), fun h => j.1.2 (congrArg Prod.fst h)⟩ t +
      g * ω.2.2.1 j.2.2 t
  -- Indicator function for each class on Ω_true × Ω_rest
  let I₁ : Ω_true × Ω_rest → ℝ≥0∞ := fun p =>
    if ∃ j ∈ J₁, (∑ t : Fin n, (V₁ p.1 t + W p.1 t - V₁' j p.2 t) ^ 2 / (2 * (N t : ℝ))) ≤
      (∑ t : Fin n, (W p.1 t) ^ 2 / (2 * (N t : ℝ))) then 1 else 0
  let I₂ : Ω_true × Ω_rest → ℝ≥0∞ := fun p =>
    if ∃ j ∈ J₂, (∑ t : Fin n, (V₂ p.1 t + W p.1 t - V₂' j p.2 t) ^ 2 / (2 * (N t : ℝ))) ≤
      (∑ t : Fin n, (W p.1 t) ^ 2 / (2 * (N t : ℝ))) then 1 else 0
  let I₃ : Ω_true × Ω_rest → ℝ≥0∞ := fun p =>
    if ∃ j ∈ J₃, (∑ t : Fin n, (V₃ p.1 t + W p.1 t - V₃' j p.2 t) ^ 2 / (2 * (N t : ℝ))) ≤
      (∑ t : Fin n, (W p.1 t) ^ 2 / (2 * (N t : ℝ))) then 1 else 0
  let I₄ : Ω_true × Ω_rest → ℝ≥0∞ := fun p =>
    if ∃ j ∈ J₄, (∑ t : Fin n, (V₄ p.1 t + W p.1 t - V₄' j p.2 t) ^ 2 / (2 * (N t : ℝ))) ≤
      (∑ t : Fin n, (W p.1 t) ^ 2 / (2 * (N t : ℝ))) then 1 else 0
  -- Pointwise union bound over the 4 error classes
  have hunion : ∀ p : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ),
      (if ∃ (s₁' : Fin Mc₁) (t₁' : Fin Mp₁) (s₂' : Fin Mc₂),
          (s₁', t₁') ≠ (s₁, t₁) ∧ D p.1 (yraw p.1 p.2) s₁' t₁' s₂' ≤ D p.1 (yraw p.1 p.2) s₁ t₁ s₂
        then (1 : ℝ≥0∞) else 0) ≤
      I₁ (φ p) + I₂ (φ p) + I₃ (φ p) + I₄ (φ p) := by
    intro p
    split_ifs with hex
    · obtain ⟨s₁', t₁', s₂', hne, hle⟩ := hex
      have hDtrue : D p.1 (yraw p.1 p.2) s₁ t₁ s₂ = ∑ t : Fin n, (W (φ p).1 t) ^ 2 / (2 * (N t : ℝ)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1; simp only [yraw, W, φ]; ring_nf
      by_cases hs1 : s₁' = s₁
      · subst hs1
        have ht1 : t₁' ≠ t₁ := fun h => hne (by rw [h])
        by_cases hs2 : s₂' = s₂
        · subst hs2
          have h1 : I₁ (φ p) = 1 := by
            simp only [I₁, ite_eq_left_iff, not_exists, not_and]
            intro hfalse
            exfalso
            apply hfalse ⟨t₁', ht1⟩ (Finset.mem_univ _)
            rw [← hDtrue]
            refine le_trans (le_of_eq ?_) hle
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1; simp only [V₁, V₁', W, yraw, φ]; ring_nf
          rw [h1]; exact le_add_right (le_add_right (le_add_right le_rfl))
        · have h3 : I₃ (φ p) = 1 := by
            simp only [I₃, ite_eq_left_iff, not_exists, not_and]
            intro hfalse
            exfalso
            apply hfalse (⟨t₁', ht1⟩, ⟨s₂', hs2⟩) (Finset.mem_univ _)
            rw [← hDtrue]
            refine le_trans (le_of_eq ?_) hle
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1; simp only [V₃, V₃', W, yraw, φ]; ring_nf
          rw [h3]; exact le_add_right (le_add_left le_rfl)
      · by_cases hs2 : s₂' = s₂
        · subst hs2
          have h2 : I₂ (φ p) = 1 := by
            simp only [I₂, ite_eq_left_iff, not_exists, not_and]
            intro hfalse
            exfalso
            apply hfalse (⟨s₁', hs1⟩, t₁') (Finset.mem_univ _)
            rw [← hDtrue]
            refine le_trans (le_of_eq ?_) hle
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1; simp only [V₂, V₂', W, yraw, φ]; ring_nf
          rw [h2]; exact le_add_right (le_add_right (le_add_left le_rfl))
        · have h4 : I₄ (φ p) = 1 := by
            simp only [I₄, ite_eq_left_iff, not_exists, not_and]
            intro hfalse
            exfalso
            apply hfalse (⟨s₁', hs1⟩, t₁', ⟨s₂', hs2⟩) (Finset.mem_univ _)
            rw [← hDtrue]
            refine le_trans (le_of_eq ?_) hle
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1; simp only [V₄, V₄', W, yraw, φ]; ring_nf
          rw [h4]; exact le_add_left le_rfl
    · exact zero_le
  -- Helper measurability for each I_k
  have hmeas_I : ∀ {ι : Type} (J : Finset ι)
      (V : Ω_true → Fin n → ℝ) (V' : ι → Ω_rest → Fin n → ℝ),
      Measurable V → (∀ j, Measurable (V' j)) →
      Measurable (fun p : Ω_true × Ω_rest =>
        if ∃ j ∈ J, (∑ t : Fin n, (V p.1 t + W p.1 t - V' j p.2 t) ^ 2 / (2 * (N t : ℝ))) ≤
          (∑ t : Fin n, (W p.1 t) ^ 2 / (2 * (N t : ℝ))) then (1 : ℝ≥0∞) else 0) := by
    intro ι J V V' hV hV'
    have hset : MeasurableSet {p : Ω_true × Ω_rest |
        ∃ j ∈ J, (∑ t : Fin n, (V p.1 t + W p.1 t - V' j p.2 t) ^ 2 / (2 * (N t : ℝ))) ≤
          (∑ t : Fin n, (W p.1 t) ^ 2 / (2 * (N t : ℝ)))} := by
      have heq : {p : Ω_true × Ω_rest |
          ∃ j ∈ J, (∑ t : Fin n, (V p.1 t + W p.1 t - V' j p.2 t) ^ 2 / (2 * (N t : ℝ))) ≤
            (∑ t : Fin n, (W p.1 t) ^ 2 / (2 * (N t : ℝ)))} =
          ⋃ j ∈ J, {p : Ω_true × Ω_rest |
            (∑ t : Fin n, (V p.1 t + W p.1 t - V' j p.2 t) ^ 2 / (2 * (N t : ℝ))) ≤
              (∑ t : Fin n, (W p.1 t) ^ 2 / (2 * (N t : ℝ)))} := by
        ext p; simp
      rw [heq]
      refine Finset.measurableSet_biUnion J fun j _ => measurableSet_le ?_ ?_
      · refine Finset.measurable_sum _ fun t _ => ?_
        have hm1 : Measurable (fun p : Ω_true × Ω_rest => V p.1 t) :=
          (measurable_pi_apply t).comp (hV.comp measurable_fst)
        have hm2 : Measurable (fun p : Ω_true × Ω_rest => W p.1 t) :=
          (measurable_pi_apply t).comp (hW_meas.comp measurable_fst)
        have hm3 : Measurable (fun p : Ω_true × Ω_rest => V' j p.2 t) :=
          (measurable_pi_apply t).comp ((hV' j).comp measurable_snd)
        exact (((hm1.add hm2).sub hm3).pow_const 2).div_const _
      · refine Finset.measurable_sum _ fun t _ => ?_
        have hm2 : Measurable (fun p : Ω_true × Ω_rest => W p.1 t) :=
          (measurable_pi_apply t).comp (hW_meas.comp measurable_fst)
        exact (hm2.pow_const 2).div_const _
    exact Measurable.ite hset measurable_const measurable_const
  have hV₁m : Measurable V₁ := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hV₂m : Measurable V₂ := measurable_pi_lambda _ fun t =>
    ((measurable_pi_apply t).comp (measurable_fst.comp measurable_fst)).add
      ((measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hV₃m : Measurable V₃ := measurable_pi_lambda _ fun t =>
    ((measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).add
      (measurable_const.mul ((measurable_pi_apply t).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hV₄m : Measurable V₄ := measurable_pi_lambda _ fun t =>
    (((measurable_pi_apply t).comp (measurable_fst.comp measurable_fst)).add
      ((measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))).add
      (measurable_const.mul ((measurable_pi_apply t).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hproj_u1 : ∀ s', Measurable (fun ω : Ω_rest => ω.1 s') := fun s' =>
    (measurable_pi_apply s').comp measurable_fst
  have hproj_v1 : ∀ p', Measurable (fun ω : Ω_rest => ω.2.1 p') := fun p' =>
    (measurable_pi_apply p').comp (measurable_fst.comp measurable_snd)
  have hproj_u2 : ∀ s', Measurable (fun ω : Ω_rest => ω.2.2.1 s') := fun s' =>
    (measurable_pi_apply s').comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hV₁'m : ∀ j, Measurable (V₁' j) := fun j =>
    hproj_v1 ⟨(s₁, j.1), fun h => j.2 (congrArg Prod.snd h)⟩
  have hV₂'m : ∀ j, Measurable (V₂' j) := fun j => measurable_pi_lambda _ fun t =>
    ((measurable_pi_apply t).comp (hproj_u1 j.1)).add
      ((measurable_pi_apply t).comp (hproj_v1 ⟨(j.1.1, j.2), fun h => j.1.2 (congrArg Prod.fst h)⟩))
  have hV₃'m : ∀ j, Measurable (V₃' j) := fun j => measurable_pi_lambda _ fun t =>
    ((measurable_pi_apply t).comp (hproj_v1 ⟨(s₁, j.1.1), fun h => j.1.2 (congrArg Prod.snd h)⟩)).add
      (measurable_const.mul ((measurable_pi_apply t).comp (hproj_u2 j.2)))
  have hV₄'m : ∀ j, Measurable (V₄' j) := fun j => measurable_pi_lambda _ fun t =>
    (((measurable_pi_apply t).comp (hproj_u1 j.1)).add
      ((measurable_pi_apply t).comp (hproj_v1 ⟨(j.1.1, j.2.1), fun h => j.1.2 (congrArg Prod.fst h)⟩))).add
      (measurable_const.mul ((measurable_pi_apply t).comp (hproj_u2 j.2.2)))
  have hI₁m : Measurable I₁ := hmeas_I J₁ V₁ V₁' hV₁m hV₁'m
  have hI₂m : Measurable I₂ := hmeas_I J₂ V₂ V₂' hV₂m hV₂'m
  have hI₃m : Measurable I₃ := hmeas_I J₃ V₃ V₃' hV₃m hV₃'m
  have hI₄m : Measurable I₄ := hmeas_I J₄ V₄ V₄' hV₄m hV₄'m
  -- Move the integral to μ_true.prod μ_rest via hφ_mp
  have hpush :
      ∫⁻ cb, ∫⁻ z,
        (if ∃ (s₁' : Fin Mc₁) (t₁' : Fin Mp₁) (s₂' : Fin Mc₂),
            (s₁', t₁') ≠ (s₁, t₁) ∧ D cb (yraw cb z) s₁' t₁' s₂' ≤ D cb (yraw cb z) s₁ t₁ s₂
          then (1 : ℝ≥0∞) else 0) ∂μz ∂(μCB vc₁ vp₁ vc₂ vp₂) ≤
      (∫⁻ ω₁, ∫⁻ ω₂, I₁ (ω₁, ω₂) ∂μ_rest ∂μ_true) +
      (∫⁻ ω₁, ∫⁻ ω₂, I₂ (ω₁, ω₂) ∂μ_rest ∂μ_true) +
      (∫⁻ ω₁, ∫⁻ ω₂, I₃ (ω₁, ω₂) ∂μ_rest ∂μ_true) +
      (∫⁻ ω₁, ∫⁻ ω₂, I₄ (ω₁, ω₂) ∂μ_rest ∂μ_true) := by
    have h1 : ∫⁻ cb, ∫⁻ z,
          (if ∃ (s₁' : Fin Mc₁) (t₁' : Fin Mp₁) (s₂' : Fin Mc₂),
              (s₁', t₁') ≠ (s₁, t₁) ∧ D cb (yraw cb z) s₁' t₁' s₂' ≤ D cb (yraw cb z) s₁ t₁ s₂
            then (1 : ℝ≥0∞) else 0) ∂μz ∂(μCB vc₁ vp₁ vc₂ vp₂) ≤
        ∫⁻ cb, ∫⁻ z, (I₁ (φ (cb, z)) + I₂ (φ (cb, z)) + I₃ (φ (cb, z)) + I₄ (φ (cb, z)))
          ∂μz ∂(μCB vc₁ vp₁ vc₂ vp₂) :=
      lintegral_mono fun cb => lintegral_mono fun z => hunion (cb, z)
    refine h1.trans (le_of_eq ?_)
    have hI12 : Measurable (fun q : Ω_true × Ω_rest => I₁ q + I₂ q) := hI₁m.add hI₂m
    have hI123 : Measurable (fun q : Ω_true × Ω_rest => I₁ q + I₂ q + I₃ q) := hI12.add hI₃m
    have hsum_meas : Measurable (fun q : Ω_true × Ω_rest => I₁ q + I₂ q + I₃ q + I₄ q) :=
      hI123.add hI₄m
    have hsum_comp : Measurable (fun p : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) =>
        I₁ (φ p) + I₂ (φ p) + I₃ (φ p) + I₄ (φ p)) := hsum_meas.comp hφ_mp.measurable
    rw [← lintegral_prod _ hsum_comp.aemeasurable,
      hφ_mp.lintegral_comp hsum_meas,
      lintegral_add_left hI123 I₄,
      lintegral_add_left hI12 I₃,
      lintegral_add_left hI₁m I₂,
      lintegral_prod _ hI₁m.aemeasurable,
      lintegral_prod _ hI₂m.aemeasurable,
      lintegral_prod _ hI₃m.aemeasurable,
      lintegral_prod _ hI₄m.aemeasurable]
  -- Helper: marginal laws on Ω_sig and Ω_rest
  have hadd_m : ∀ α : ℝ, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + α * p.2 t) :=
    fun α => measurable_pi_lambda _ fun t =>
      ((measurable_pi_apply t).comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply t).comp measurable_snd))
  have hsig1 : μ_sig.map (fun x : Ω_sig => x.2.1) = μVec vp₁ :=
    ((mp_fst (μVec vp₁) (μVec vc₂)).comp (mp_snd (μVec vc₁) ((μVec vp₁).prod (μVec vc₂)))).map_eq
  have hsig2 : μ_sig.map (fun x : Ω_sig => fun t => x.1 t + x.2.1 t) =
      μVec (fun t => vc₁ t + vp₁ t) := by
    have hproj : MeasurePreserving (fun x : Ω_sig => (x.1, x.2.1)) μ_sig ((μVec vc₁).prod (μVec vp₁)) :=
      (MeasurePreserving.id (μVec vc₁)).prod (mp_fst (μVec vp₁) (μVec vc₂))
    have hcomp : (fun x : Ω_sig => fun t => x.1 t + x.2.1 t) =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + 1 * p.2 t) ∘
          (fun x : Ω_sig => (x.1, x.2.1)) := by ext x t; simp
    rw [hcomp, ← Measure.map_map (hadd_m 1) hproj.measurable, hproj.map_eq]
    simpa [μVec] using pi_gaussianReal_add_const_mul vc₁ vp₁ 1
  have hsig3 : μ_sig.map (fun x : Ω_sig => fun t => x.2.1 t + g * x.2.2 t) =
      μVec (fun t => vp₁ t + NNReal.mk (g ^ 2) (sq_nonneg g) * vc₂ t) := by
    have hproj : MeasurePreserving (fun x : Ω_sig => x.2) μ_sig ((μVec vp₁).prod (μVec vc₂)) :=
      mp_snd (μVec vc₁) ((μVec vp₁).prod (μVec vc₂))
    have hcomp : (fun x : Ω_sig => fun t => x.2.1 t + g * x.2.2 t) =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + g * p.2 t) ∘
          (fun x : Ω_sig => x.2) := rfl
    rw [hcomp, ← Measure.map_map (hadd_m g) hproj.measurable, hproj.map_eq]
    exact pi_gaussianReal_add_const_mul vp₁ vc₂ g
  have hsig4 : μ_sig.map (fun x : Ω_sig => fun t => x.1 t + x.2.1 t + g * x.2.2 t) =
      μVec (fun t => vc₁ t + vp₁ t + NNReal.mk (g ^ 2) (sq_nonneg g) * vc₂ t) := by
    have hproj1 : MeasurePreserving (fun x : Ω_sig => ((x.1, x.2.1), x.2.2))
        μ_sig (((μVec vc₁).prod (μVec vp₁)).prod (μVec vc₂)) :=
      mp_prodAssoc_symm (μVec vc₁) (μVec vp₁) (μVec vc₂)
    have hadd1 : MeasurePreserving
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + 1 * p.2 t)
        ((μVec vc₁).prod (μVec vp₁)) (μVec (fun t => vc₁ t + vp₁ t)) := by
      refine ⟨hadd_m 1, ?_⟩
      simpa [μVec] using pi_gaussianReal_add_const_mul vc₁ vp₁ 1
    have hstep : MeasurePreserving
        (fun x : Ω_sig => ((fun t => x.1 t + 1 * x.2.1 t), x.2.2))
        μ_sig ((μVec (fun t => vc₁ t + vp₁ t)).prod (μVec vc₂)) :=
      (hadd1.prod (MeasurePreserving.id (μVec vc₂))).comp hproj1
    have hcomp : (fun x : Ω_sig => fun t => x.1 t + x.2.1 t + g * x.2.2 t) =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + g * p.2 t) ∘
          (fun x : Ω_sig => ((fun t => x.1 t + 1 * x.2.1 t), x.2.2)) := by
      ext x t; simp
    rw [hcomp, ← Measure.map_map (hadd_m g) hstep.measurable, hstep.map_eq]
    exact pi_gaussianReal_add_const_mul (fun t => vc₁ t + vp₁ t) vc₂ g
  -- Pair with W on μ_true = μ_sig.prod μ_noi
  have hpair_law : ∀ {σ : Fin n → NNReal} (f : Ω_sig → Fin n → ℝ),
      Measurable f → μ_sig.map f = μVec σ →
      μ_true.map (fun ω => (f ω.1, W ω)) = (μVec σ).prod (μVec N) := by
    intro σ f hf hflaw
    have hm1 : MeasurePreserving f μ_sig (μVec σ) := ⟨hf, hflaw⟩
    have hm2 : MeasurePreserving (fun p : Ω_noi => fun t => p.2 t + g * p.1 t) μ_noi (μVec N) :=
      ⟨measurable_pi_lambda _ fun t =>
        ((measurable_pi_apply t).comp measurable_snd).add
          (measurable_const.mul ((measurable_pi_apply t).comp measurable_fst)),
       hW_law⟩
    exact (hm1.prod hm2).map_eq
  -- Competing laws on Ω_rest
  have hrest_proj3 : ∀ (a : {s : Fin Mc₁ // s ≠ s₁})
      (b : {p : Fin Mc₁ × Fin Mp₁ // p ≠ (s₁, t₁)}) (c : {s : Fin Mc₂ // s ≠ s₂}),
      MeasurePreserving (fun ω : Ω_rest => (ω.1 a, ω.2.1 b, ω.2.2.1 c)) μ_rest μ_sig := by
    intro a b c
    have h1 := mp_pi_eval (μVec vc₁) a
    have h2 := mp_pi_eval (μVec vp₁) b
    have h3 := (mp_pi_eval (μVec vc₂) c).comp
      (mp_fst (Measure.pi fun _ : {s : Fin Mc₂ // s ≠ s₂} => μVec vc₂)
        (Measure.pi fun _ : {p : Fin Mc₂ × Fin Mp₂ // p ≠ (s₂, t₂)} => μVec vp₂))
    exact h1.prod (h2.prod h3)
  -- Apply abstract_gallager_bound to each of the 4 classes!
  have hb1 : ∫⁻ ω₁, ∫⁻ ω₂, I₁ (ω₁, ω₂) ∂μ_rest ∂μ_true ≤
      ((Mp₁ - 1 : ℕ) : ℝ≥0∞) ^ ρ₁ *
        ∏ t : Fin n, ENNReal.ofReal ((1 + (vp₁ t : ℝ) / ((1 + ρ₁) * (N t : ℝ))) ^ (-ρ₁ / 2)) := by
    have hcard : J₁.card = Mp₁ - 1 := by
      simp [J₁, Fintype.card_subtype_compl, Fintype.card_unique]
    rw [← hcard]
    refine abstract_gallager_bound μ_true μ_rest hvp₁ hN_pos hV₁m hW_meas
      (hpair_law (fun x : Ω_sig => x.2.1) (measurable_fst.comp measurable_snd) hsig1)
      J₁ V₁' hV₁'m ?_ hρ₁0 hρ₁1
    intro j _
    let qj : {p : Fin Mc₁ × Fin Mp₁ // p ≠ (s₁, t₁)} :=
      ⟨(s₁, j.1), fun h => j.2 (congrArg Prod.snd h)⟩
    have hmp : MeasurePreserving (V₁' j) μ_rest (μVec vp₁) :=
      (mp_pi_eval (μVec vp₁) qj).comp
        ((mp_fst (Measure.pi fun _ : {p : Fin Mc₁ × Fin Mp₁ // p ≠ (s₁, t₁)} => μVec vp₁)
          ((Measure.pi fun _ : {s : Fin Mc₂ // s ≠ s₂} => μVec vc₂).prod
            (Measure.pi fun _ : {p : Fin Mc₂ × Fin Mp₂ // p ≠ (s₂, t₂)} => μVec vp₂))).comp
          (mp_snd (Measure.pi fun _ : {s : Fin Mc₁ // s ≠ s₁} => μVec vc₁) _))
    exact hmp.map_eq
  have hb2 : ∫⁻ ω₁, ∫⁻ ω₂, I₂ (ω₁, ω₂) ∂μ_rest ∂μ_true ≤
      (((Mc₁ - 1) * Mp₁ : ℕ) : ℝ≥0∞) ^ ρ₂ *
        ∏ t : Fin n, ENNReal.ofReal ((1 + ((vc₁ t : ℝ) + (vp₁ t : ℝ)) / ((1 + ρ₂) * (N t : ℝ))) ^ (-ρ₂ / 2)) := by
    have hcard : J₂.card = (Mc₁ - 1) * Mp₁ := by
      simp [J₂, Fintype.card_subtype_compl, Fintype.card_unique]
    rw [← hcard]
    have hσ₂ : ∀ t, 0 < ((vc₁ t + vp₁ t : NNReal) : ℝ) := fun t => by
      push_cast; linarith [hvc₁ t, hvp₁ t]
    have h := abstract_gallager_bound μ_true μ_rest hσ₂ hN_pos hV₂m hW_meas
      (hpair_law (fun x : Ω_sig => fun t => x.1 t + x.2.1 t)
        (measurable_pi_lambda _ fun t =>
          ((measurable_pi_apply t).comp measurable_fst).add
            ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)))
        hsig2)
      J₂ V₂' hV₂'m ?_ hρ₂0 hρ₂1
    · simpa only [NNReal.coe_add] using h
    · intro j _
      let qj : {p : Fin Mc₁ × Fin Mp₁ // p ≠ (s₁, t₁)} :=
        ⟨(j.1.1, j.2), fun h => j.1.2 (congrArg Prod.fst h)⟩
      have hproj : MeasurePreserving
          (fun ω : Ω_rest => (ω.1 j.1, ω.2.1 qj))
          μ_rest ((μVec vc₁).prod (μVec vp₁)) :=
        (mp_pi_eval (μVec vc₁) j.1).prod ((mp_pi_eval (μVec vp₁) qj).comp (mp_fst _ _))
      have hcomp : V₂' j = (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + 1 * p.2 t) ∘
          (fun ω : Ω_rest => (ω.1 j.1, ω.2.1 qj)) := by
        ext ω t; simp [V₂', qj]
      rw [hcomp, ← Measure.map_map (hadd_m 1) hproj.measurable, hproj.map_eq]
      simpa [μVec] using pi_gaussianReal_add_const_mul vc₁ vp₁ 1
  have hb3 : ∫⁻ ω₁, ∫⁻ ω₂, I₃ (ω₁, ω₂) ∂μ_rest ∂μ_true ≤
      (((Mp₁ - 1) * (Mc₂ - 1) : ℕ) : ℝ≥0∞) ^ ρ₃ *
        ∏ t : Fin n, ENNReal.ofReal ((1 + ((vp₁ t : ℝ) + g ^ 2 * (vc₂ t : ℝ)) / ((1 + ρ₃) * (N t : ℝ))) ^ (-ρ₃ / 2)) := by
    have hcard : J₃.card = (Mp₁ - 1) * (Mc₂ - 1) := by
      simp [J₃, Fintype.card_subtype_compl, Fintype.card_unique]
    rw [← hcard]
    have hσ₃ : ∀ t, 0 < ((vp₁ t + NNReal.mk (g ^ 2) (sq_nonneg g) * vc₂ t : NNReal) : ℝ) := fun t => by
      push_cast; have := hvp₁ t; have := hvc₂ t; positivity
    have h := abstract_gallager_bound μ_true μ_rest hσ₃ hN_pos hV₃m hW_meas
      (hpair_law (fun x : Ω_sig => fun t => x.2.1 t + g * x.2.2 t)
        (measurable_pi_lambda _ fun t =>
          ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)).add
            (measurable_const.mul ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))))
        hsig3)
      J₃ V₃' hV₃'m ?_ hρ₃0 hρ₃1
    · simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk] using h
    · intro j _
      let qj : {p : Fin Mc₁ × Fin Mp₁ // p ≠ (s₁, t₁)} :=
        ⟨(s₁, j.1.1), fun h => j.1.2 (congrArg Prod.snd h)⟩
      have hproj : MeasurePreserving
          (fun ω : Ω_rest => (ω.2.1 qj, ω.2.2.1 j.2))
          μ_rest ((μVec vp₁).prod (μVec vc₂)) :=
        ((mp_pi_eval (μVec vp₁) qj).prod
          ((mp_pi_eval (μVec vc₂) j.2).comp (mp_fst _ _))).comp (mp_snd _ _)
      have hcomp : V₃' j = (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + g * p.2 t) ∘
          (fun ω : Ω_rest => (ω.2.1 qj, ω.2.2.1 j.2)) := rfl
      rw [hcomp, ← Measure.map_map (hadd_m g) hproj.measurable, hproj.map_eq]
      exact pi_gaussianReal_add_const_mul vp₁ vc₂ g
  have hb4 : ∫⁻ ω₁, ∫⁻ ω₂, I₄ (ω₁, ω₂) ∂μ_rest ∂μ_true ≤
      (((Mc₁ - 1) * Mp₁ * (Mc₂ - 1) : ℕ) : ℝ≥0∞) ^ ρ₄ *
        ∏ t : Fin n, ENNReal.ofReal ((1 + ((vc₁ t : ℝ) + (vp₁ t : ℝ) + g ^ 2 * (vc₂ t : ℝ)) / ((1 + ρ₄) * (N t : ℝ))) ^ (-ρ₄ / 2)) := by
    have hcard : J₄.card = (Mc₁ - 1) * Mp₁ * (Mc₂ - 1) := by
      simp [J₄, Fintype.card_subtype_compl, Fintype.card_unique, mul_assoc]
    rw [← hcard]
    have hσ₄ : ∀ t, 0 < ((vc₁ t + vp₁ t + NNReal.mk (g ^ 2) (sq_nonneg g) * vc₂ t : NNReal) : ℝ) := fun t => by
      push_cast; have := hvc₁ t; have := hvp₁ t; have := hvc₂ t; positivity
    have hsig4m : Measurable (fun x : Ω_sig => fun t => x.1 t + x.2.1 t + g * x.2.2 t) :=
      measurable_pi_lambda _ fun t =>
        (((measurable_pi_apply t).comp measurable_fst).add
          ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd))).add
          (measurable_const.mul ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)))
    have h := abstract_gallager_bound μ_true μ_rest hσ₄ hN_pos hV₄m hW_meas
      (hpair_law (fun x : Ω_sig => fun t => x.1 t + x.2.1 t + g * x.2.2 t) hsig4m hsig4)
      J₄ V₄' hV₄'m ?_ hρ₄0 hρ₄1
    · simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk] using h
    · intro j _
      let qj : {p : Fin Mc₁ × Fin Mp₁ // p ≠ (s₁, t₁)} :=
        ⟨(j.1.1, j.2.1), fun h => j.1.2 (congrArg Prod.fst h)⟩
      have hproj := hrest_proj3 j.1 qj j.2.2
      have hcomp : V₄' j = (fun x : Ω_sig => fun t => x.1 t + x.2.1 t + g * x.2.2 t) ∘
          (fun ω : Ω_rest => (ω.1 j.1, ω.2.1 qj, ω.2.2.1 j.2.2)) := rfl
      rw [hcomp, ← Measure.map_map hsig4m hproj.measurable, hproj.map_eq]
      exact hsig4
  exact hpush.trans (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4)

-- Exponential decay of a single Gallager bound term when R < ∑ w_i gcap(σ_i / N_i)
private lemma gallager_term_decay {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {σ N : Fin k → ℝ} (hσ : ∀ i, 0 < σ i) (hN : ∀ i, 0 < N i)
    {R C_mult : ℝ} (hC_mult : 0 < C_mult)
    (hstrict : R < ∑ i : Fin k, w i * gcap (σ i / N i)) :
    ∃ (ρ C_err c_err : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < C_err ∧ 0 < c_err ∧
      ∀ (n M : ℕ), (M : ℝ) ≤ C_mult * (2 : ℝ) ^ ((n : ℝ) * R) →
        (M : ℝ≥0∞) ^ ρ *
          ∏ t : Fin n, ENNReal.ofReal
            ((1 + σ (phaseSchedule hk hw hw_sum n t) /
              ((1 + ρ) * N (phaseSchedule hk hw hw_sum n t))) ^ (-ρ / 2)) ≤
        ENNReal.ofReal (C_err * Real.exp (-c_err * (n : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let G : ℝ → ℝ := fun ρ => ∑ i : Fin k, w i * ((1 / 2 : ℝ) * Real.log (1 + σ i / ((1 + ρ) * N i)))
  have hG0 : R * Real.log 2 < G 0 := by
    have hmul := mul_lt_mul_of_pos_right hstrict hlog2
    have hEq : (∑ i : Fin k, w i * gcap (σ i / N i)) * Real.log 2 = G 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [gcap, log2, add_zero, one_mul]
      field_simp [hlog2.ne']
    linarith
  have hGcont : ContinuousAt G 0 := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hden_pos : 0 < (1 + (0 : ℝ)) * N i := by simpa using hN i
    have h1_pos : 0 < 1 + σ i / ((1 + (0 : ℝ)) * N i) := by
      have := hσ i; have := hN i; positivity
    have hdiv : ContinuousAt (fun ρ : ℝ => σ i / ((1 + ρ) * N i)) 0 :=
      continuousAt_const.div ((continuousAt_const.add continuousAt_id).mul continuousAt_const) hden_pos.ne'
    exact continuousAt_const.mul (continuousAt_const.mul ((continuousAt_const.add hdiv).log h1_pos.ne'))
  have hev := hGcont.eventually (Ioi_mem_nhds hG0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hball⟩ := hev
  obtain ⟨ρ, hρ0, hρ1, hρ_lt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ R * Real.log 2 < G ρ := by
    refine ⟨min (1 / 2) (ε₀ / 2), lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (by positivity))]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let f : Fin k → ℝ := fun i => (1 / 2 : ℝ) * Real.log (1 + σ i / ((1 + ρ) * N i))
  let Δ : ℝ := G ρ - R * Real.log 2
  have hΔ : 0 < Δ := sub_pos.mpr hρ_lt
  let K : ℝ := ∑ i : Fin k, |f i|
  refine ⟨ρ, C_mult ^ ρ * Real.exp (ρ * K), ρ * Δ, hρ0, hρ1,
    mul_pos (Real.rpow_pos_of_pos hC_mult _) (Real.exp_pos _), mul_pos hρ0 hΔ, fun n M hM => ?_⟩
  set q := phaseSchedule hk hw hw_sum n
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1ρ : 0 < 1 + ρ := by linarith
  have hfac_eq : ∀ t : Fin n,
      ENNReal.ofReal ((1 + σ (q t) / ((1 + ρ) * N (q t))) ^ (-ρ / 2)) =
      ENNReal.ofReal (Real.exp (-ρ * f (q t))) := by
    intro t
    congr 1
    have hpos : 0 < 1 + σ (q t) / ((1 + ρ) * N (q t)) := by
      have := hσ (q t); have := hN (q t); positivity
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    simp only [f]; ring
  simp_rw [hfac_eq]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  have hMcast : (M : ℝ≥0∞) ^ ρ = ENNReal.ofReal ((M : ℝ) ^ ρ) := by
    rw [← ENNReal.ofReal_natCast M, ENNReal.ofReal_rpow_of_nonneg hM_nn hρ0.le]
  rw [hMcast, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hMpow : (M : ℝ) ^ ρ ≤ C_mult ^ ρ * Real.exp (ρ * ((n : ℝ) * (R * Real.log 2))) := by
    calc (M : ℝ) ^ ρ ≤ (C_mult * (2 : ℝ) ^ ((n : ℝ) * R)) ^ ρ :=
          Real.rpow_le_rpow hM_nn hM hρ0.le
      _ = C_mult ^ ρ * ((2 : ℝ) ^ ((n : ℝ) * R)) ^ ρ :=
          Real.mul_rpow hC_mult.le (Real.rpow_nonneg (by norm_num) _)
      _ = C_mult ^ ρ * Real.exp (ρ * ((n : ℝ) * (R * Real.log 2))) := by
          congr 1
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_mul]
          congr 1; ring
  calc (M : ℝ) ^ ρ * Real.exp (∑ t : Fin n, -ρ * f (q t))
      ≤ (C_mult ^ ρ * Real.exp (ρ * ((n : ℝ) * (R * Real.log 2)))) *
          Real.exp (∑ t : Fin n, -ρ * f (q t)) :=
        mul_le_mul_of_nonneg_right hMpow (Real.exp_pos _).le
    _ = C_mult ^ ρ * Real.exp (ρ * ((n : ℝ) * (R * Real.log 2) - ∑ t : Fin n, f (q t))) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        rw [← Finset.mul_sum]; ring
    _ ≤ C_mult ^ ρ * Real.exp (ρ * K + -(ρ * Δ) * (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hC_mult.le _)
        have happrox := (abs_le.mp (sum_comp_phaseSchedule_approx hk hw hw_sum n f)).1
        have hGρ : G ρ = ∑ i : Fin k, w i * f i := rfl
        have hΔeq : Δ = G ρ - R * Real.log 2 := rfl
        nlinarith only [happrox, hGρ, hΔeq, hρ0]
    _ = C_mult ^ ρ * Real.exp (ρ * K) * Real.exp (-(ρ * Δ) * (n : ℝ)) := by
        rw [Real.exp_add, mul_assoc]

-- == Module 7: Probabilistic Existence and Closure Assembly ==

private def cbSwap {n Mc₁ Mp₁ Mc₂ Mp₂ : ℕ} :
    Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Codebook n Mc₂ Mp₂ Mc₁ Mp₁ :=
  fun cb => (cb.2.2.1, cb.2.2.2, cb.1, cb.2.1)

private lemma mp_cbSwap {n Mc₁ Mp₁ Mc₂ Mp₂ : ℕ} (vc₁ vp₁ vc₂ vp₂ : Fin n → NNReal) :
    MeasurePreserving (cbSwap (n := n) (Mc₁ := Mc₁) (Mp₁ := Mp₁) (Mc₂ := Mc₂) (Mp₂ := Mp₂))
      (μCB vc₁ vp₁ vc₂ vp₂) (μCB vc₂ vp₂ vc₁ vp₁) := by
  let μU1 := Measure.pi fun _ : Fin Mc₁ => μVec vc₁
  let μV1 := Measure.pi fun _ : Fin Mc₁ × Fin Mp₁ => μVec vp₁
  let μU2 := Measure.pi fun _ : Fin Mc₂ => μVec vc₂
  let μV2 := Measure.pi fun _ : Fin Mc₂ × Fin Mp₂ => μVec vp₂
  have h1 := mp_prodAssoc_symm μU1 μV1 (μU2.prod μV2)
  have h2 := Measure.measurePreserving_swap (μ := μU1.prod μV1) (ν := μU2.prod μV2)
  have h3 := mp_prodAssoc μU2 μV2 (μU1.prod μV1)
  have hcomp := h3.comp (h2.comp h1)
  convert hcomp using 1
  ext cb <;> rfl

private lemma cb_powFail1_lintegral {n Mc₁ Mp₁ Mc₂ Mp₂ : ℕ}
    (vc₁ vp₁ vc₂ vp₂ : Fin n → NNReal) (s₁ : Fin Mc₁) (t₁ : Fin Mp₁) (P₁ : ℝ) :
    ∫⁻ cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂,
      (if (n : ℝ) * P₁ < ∑ t : Fin n, (cb.1 s₁ t + cb.2.1 (s₁, t₁) t) ^ 2
        then (1 : ℝ≥0∞) else 0) ∂(μCB vc₁ vp₁ vc₂ vp₂) =
    (μVec (fun t => vc₁ t + vp₁ t)) {x : Fin n → ℝ | (n : ℝ) * P₁ < ∑ t : Fin n, (x t) ^ 2} := by
  let μU1 := Measure.pi fun _ : Fin Mc₁ => μVec vc₁
  let μV1 := Measure.pi fun _ : Fin Mc₁ × Fin Mp₁ => μVec vp₁
  let μU2 := Measure.pi fun _ : Fin Mc₂ => μVec vc₂
  let μV2 := Measure.pi fun _ : Fin Mc₂ × Fin Mp₂ => μVec vp₂
  have hproj : MeasurePreserving
      (fun cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ => (cb.1 s₁, cb.2.1 (s₁, t₁)))
      (μCB vc₁ vp₁ vc₂ vp₂) ((μVec vc₁).prod (μVec vp₁)) :=
    (mp_pi_eval (μVec vc₁) s₁).prod
      ((mp_pi_eval (μVec vp₁) (s₁, t₁)).comp (mp_fst μV1 (μU2.prod μV2)))
  have hadd_m : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + 1 * p.2 t) :=
    measurable_pi_lambda _ fun t =>
      ((measurable_pi_apply t).comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply t).comp measurable_snd))
  have hadd_mp : MeasurePreserving
      (fun cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ => fun t => cb.1 s₁ t + cb.2.1 (s₁, t₁) t)
      (μCB vc₁ vp₁ vc₂ vp₂) (μVec (fun t => vc₁ t + vp₁ t)) := by
    have hcomp : (fun cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ => fun t => cb.1 s₁ t + cb.2.1 (s₁, t₁) t) =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun t => p.1 t + 1 * p.2 t) ∘
          (fun cb => (cb.1 s₁, cb.2.1 (s₁, t₁))) := by ext cb t; simp
    refine ⟨by rw [hcomp]; exact hadd_m.comp hproj.measurable, ?_⟩
    rw [hcomp, ← Measure.map_map hadd_m hproj.measurable, hproj.map_eq]
    simpa [μVec] using pi_gaussianReal_add_const_mul vc₁ vp₁ 1
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | (n : ℝ) * P₁ < ∑ t : Fin n, (x t) ^ 2}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).pow_const 2)
  have hite : ∀ x : Fin n → ℝ,
      (if (n : ℝ) * P₁ < ∑ t : Fin n, (x t) ^ 2 then (1 : ℝ≥0∞) else 0) =
      Set.indicator S (1 : (Fin n → ℝ) → ℝ≥0∞) x := by
    intro x
    by_cases hx : (n : ℝ) * P₁ < ∑ t : Fin n, (x t) ^ 2 <;> simp [S, hx]
  have hstep := hadd_mp.lintegral_comp (f := Set.indicator S (1 : (Fin n → ℝ) → ℝ≥0∞))
    (measurable_const.indicator hSm)
  simpa only [hite, lintegral_indicator_one hSm] using hstep

private lemma cb_powFail2_lintegral {n Mc₁ Mp₁ Mc₂ Mp₂ : ℕ}
    (vc₁ vp₁ vc₂ vp₂ : Fin n → NNReal) (s₂ : Fin Mc₂) (t₂ : Fin Mp₂) (P₂ : ℝ) :
    ∫⁻ cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂,
      (if (n : ℝ) * P₂ < ∑ t : Fin n, (cb.2.2.1 s₂ t + cb.2.2.2 (s₂, t₂) t) ^ 2
        then (1 : ℝ≥0∞) else 0) ∂(μCB vc₁ vp₁ vc₂ vp₂) =
    (μVec (fun t => vc₂ t + vp₂ t)) {x : Fin n → ℝ | (n : ℝ) * P₂ < ∑ t : Fin n, (x t) ^ 2} := by
  have hmeas : Measurable (fun cb : Codebook n Mc₂ Mp₂ Mc₁ Mp₁ =>
      if (n : ℝ) * P₂ < ∑ t : Fin n, (cb.1 s₂ t + cb.2.1 (s₂, t₂) t) ^ 2
        then (1 : ℝ≥0∞) else 0) := by
    refine Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
    refine Finset.measurable_sum _ fun t _ => ?_
    have hm1 : Measurable (fun cb : Codebook n Mc₂ Mp₂ Mc₁ Mp₁ => cb.1 s₂ t) :=
      (measurable_pi_apply t).comp ((measurable_pi_apply s₂).comp measurable_fst)
    have hm2 : Measurable (fun cb : Codebook n Mc₂ Mp₂ Mc₁ Mp₁ => cb.2.1 (s₂, t₂) t) :=
      (measurable_pi_apply t).comp ((measurable_pi_apply (s₂, t₂)).comp (measurable_fst.comp measurable_snd))
    exact (hm1.add hm2).pow_const 2
  have hswap := (mp_cbSwap (Mc₁ := Mc₁) (Mp₁ := Mp₁) (Mc₂ := Mc₂) (Mp₂ := Mp₂) vc₁ vp₁ vc₂ vp₂).lintegral_comp hmeas
  rw [← cb_powFail1_lintegral vc₂ vp₂ vc₁ vp₁ s₂ t₂ P₂]
  exact hswap

private noncomputable def codeSize (R : ℝ) (n : ℕ) : ℕ :=
  if R = 0 then 1 else Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))

private lemma codeSize_pos {R : ℝ} (n : ℕ) : 0 < codeSize R n := by
  unfold codeSize
  split_ifs
  · exact Nat.zero_lt_one
  · exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

private lemma rpow_le_codeSize {R : ℝ} (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) * R) ≤ (codeSize R n : ℝ) := by
  unfold codeSize
  split_ifs with h
  · subst h; simp
  · exact Nat.le_ceil _

private lemma codeSize_le_two_rpow {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (codeSize R n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
  unfold codeSize
  split_ifs with h
  · subst h; norm_num
  · have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR)
    have hlt := Nat.ceil_lt_add_one (a := (2 : ℝ) ^ ((n : ℝ) * R))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((n : ℝ) * R)).le
    linarith

private lemma codeSize_sub_one_eq_zero {R : ℝ} (hR : 0 ≤ R) (hnot : ¬ 0 < R) (n : ℕ) :
    codeSize R n - 1 = 0 := by
  have h0 : R = 0 := le_antisymm (not_lt.mp hnot) hR
  simp [codeSize, h0]

private lemma choose_gallager_params {k : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {σ N : Fin k → ℝ} (hσ : ∀ i, 0 < σ i) (hN : ∀ i, 0 < N i)
    (P : Prop) {R : ℝ} (hactive : P → R < ∑ i : Fin k, w i * gcap (σ i / N i)) :
    ∃ (ρ C c : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 < c ∧
      ∀ (n M : ℕ), (P → (M : ℝ) ≤ 8 * (2 : ℝ) ^ ((n : ℝ) * R)) → (¬ P → M = 0) →
        (M : ℝ≥0∞) ^ ρ *
          ∏ t : Fin n, ENNReal.ofReal
            ((1 + σ (phaseSchedule hk hw hw_sum n t) /
              ((1 + ρ) * N (phaseSchedule hk hw hw_sum n t))) ^ (-ρ / 2)) ≤
        ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))) := by
  by_cases hP : P
  · obtain ⟨ρ, C, c, hρ0, hρ1, hC, hc, hb⟩ :=
      gallager_term_decay hk hw hw_sum hσ hN (by norm_num : (0 : ℝ) < 8) (hactive hP)
    exact ⟨ρ, C, c, hρ0, hρ1, hC, hc, fun n M hM _ => hb n M (hM hP)⟩
  · refine ⟨1 / 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, fun n M _ h0 => ?_⟩
    rw [h0 hP, Nat.cast_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
    exact zero_le

private lemma tendsto_mul_exp_neg (C c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => C * Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => -c * (n : ℝ)) Filter.atTop Filter.atBot := by
    have := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop
    exact this
  have h2 : Filter.Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h1
  simpa only [mul_zero] using h2.const_mul C

private noncomputable def mlTriple {Mc₁ Mp₁ Mc₂ : ℕ}
    (hMc₁ : 0 < Mc₁) (hMp₁ : 0 < Mp₁) (hMc₂ : 0 < Mc₂)
    (D : Fin Mc₁ → Fin Mp₁ → Fin Mc₂ → ℝ) : Fin Mc₁ × Fin Mp₁ × Fin Mc₂ :=
  let m := Mc₁ * (Mp₁ * Mc₂)
  have hm : 0 < m := Nat.mul_pos hMc₁ (Nat.mul_pos hMp₁ hMc₂)
  let e : Fin Mc₁ × Fin Mp₁ × Fin Mc₂ ≃ Fin (m - 1 + 1) :=
    ((Equiv.prodCongr (Equiv.refl (Fin Mc₁)) finProdFinEquiv).trans finProdFinEquiv).trans
      (finCongr (Nat.sub_add_cancel hm).symm)
  e.symm (finArgmin (fun idx => let p := e.symm idx; D p.1 p.2.1 p.2.2))

private lemma mlTriple_le {Mc₁ Mp₁ Mc₂ : ℕ}
    (hMc₁ : 0 < Mc₁) (hMp₁ : 0 < Mp₁) (hMc₂ : 0 < Mc₂)
    (D : Fin Mc₁ → Fin Mp₁ → Fin Mc₂ → ℝ)
    (s₁ : Fin Mc₁) (t₁ : Fin Mp₁) (s₂ : Fin Mc₂) :
    let res := mlTriple hMc₁ hMp₁ hMc₂ D
    D res.1 res.2.1 res.2.2 ≤ D s₁ t₁ s₂ := by
  dsimp only [mlTriple]
  set m := Mc₁ * (Mp₁ * Mc₂)
  have hm : 0 < m := Nat.mul_pos hMc₁ (Nat.mul_pos hMp₁ hMc₂)
  let e : Fin Mc₁ × Fin Mp₁ × Fin Mc₂ ≃ Fin (m - 1 + 1) :=
    ((Equiv.prodCongr (Equiv.refl (Fin Mc₁)) finProdFinEquiv).trans finProdFinEquiv).trans
      (finCongr (Nat.sub_add_cancel hm).symm)
  have h := finArgmin_le (fun idx => let p := e.symm idx; D p.1 p.2.1 p.2.2) (e (s₁, t₁, s₂))
  simpa only [Equiv.symm_apply_apply] using h

private lemma measurable_mlTriple {Mc₁ Mp₁ Mc₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hMc₁ : 0 < Mc₁) (hMp₁ : 0 < Mp₁) (hMc₂ : 0 < Mc₂)
    (D : Ω → Fin Mc₁ → Fin Mp₁ → Fin Mc₂ → ℝ)
    (hD : ∀ s₁ t₁ s₂, Measurable (fun ω => D ω s₁ t₁ s₂)) :
    Measurable (fun ω => mlTriple hMc₁ hMp₁ hMc₂ (D ω)) := by
  unfold mlTriple
  refine (measurable_of_countable _).comp ?_
  exact measurable_finArgmin _ fun idx => hD _ _ _

open Classical in
private noncomputable def rxRawErr {n Mc₁ Mp₁ Mc₂ Mp₂ : ℕ}
    (g : ℝ) (N : Fin n → NNReal) (p₁ : Fin Mc₁ × Fin Mp₁) (p₂ : Fin Mc₂ × Fin Mp₂)
    (cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂) : ℝ≥0∞ :=
  let μz : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let D : (Fin n → ℝ) → Fin Mc₁ → Fin Mp₁ → Fin Mc₂ → ℝ := fun y s₁' t₁' s₂' =>
    ∑ t : Fin n, (y t - cb.1 s₁' t - cb.2.1 (s₁', t₁') t - g * cb.2.2.1 s₂' t) ^ 2 / (2 * (N t : ℝ))
  let yraw : (Fin n → ℝ) → Fin n → ℝ := fun z t =>
    cb.1 p₁.1 t + cb.2.1 p₁ t + g * (cb.2.2.1 p₂.1 t + cb.2.2.2 p₂ t) + z t
  ∫⁻ z : Fin n → ℝ,
    (if ∃ (s₁' : Fin Mc₁) (t₁' : Fin Mp₁) (s₂' : Fin Mc₂),
        (s₁', t₁') ≠ p₁ ∧ D (yraw z) s₁' t₁' s₂' ≤ D (yraw z) p₁.1 p₁.2 p₂.1
      then (1 : ℝ≥0∞) else 0) ∂μz

private lemma measurable_rxRawErr {n Mc₁ Mp₁ Mc₂ Mp₂ : ℕ}
    (g : ℝ) (N : Fin n → NNReal) (p₁ : Fin Mc₁ × Fin Mp₁) (p₂ : Fin Mc₂ × Fin Mp₂) :
    Measurable (rxRawErr g N p₁ p₂) := by
  classical
  let D : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → (Fin n → ℝ) → Fin Mc₁ → Fin Mp₁ → Fin Mc₂ → ℝ :=
    fun cb y s₁' t₁' s₂' =>
      ∑ t : Fin n, (y t - cb.1 s₁' t - cb.2.1 (s₁', t₁') t - g * cb.2.2.1 s₂' t) ^ 2 / (2 * (N t : ℝ))
  let yraw : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → (Fin n → ℝ) → Fin n → ℝ := fun cb z t =>
    cb.1 p₁.1 t + cb.2.1 p₁ t + g * (cb.2.2.1 p₂.1 t + cb.2.2.2 p₂ t) + z t
  have hDm : ∀ s₁' t₁' s₂', Measurable (fun q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) =>
      D q.1 (yraw q.1 q.2) s₁' t₁' s₂') := by
    intro s₁' t₁' s₂'
    refine Finset.measurable_sum _ fun t _ => ?_
    have mu1 : ∀ s, Measurable (fun q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) => q.1.1 s t) :=
      fun s => (measurable_pi_apply t).comp ((measurable_pi_apply s).comp (measurable_fst.comp measurable_fst))
    have mv1 : ∀ r, Measurable (fun q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) => q.1.2.1 r t) :=
      fun r => (measurable_pi_apply t).comp ((measurable_pi_apply r).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    have mu2 : ∀ s, Measurable (fun q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) => q.1.2.2.1 s t) :=
      fun s => (measurable_pi_apply t).comp ((measurable_pi_apply s).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have mv2 : ∀ r, Measurable (fun q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) => q.1.2.2.2 r t) :=
      fun r => (measurable_pi_apply t).comp ((measurable_pi_apply r).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have mz : Measurable (fun q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) => q.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have my : Measurable (fun q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) => yraw q.1 q.2 t) :=
      (((mu1 p₁.1).add (mv1 p₁)).add (measurable_const.mul ((mu2 p₂.1).add (mv2 p₂)))).add mz
    exact ((((my.sub (mu1 s₁')).sub (mv1 (s₁', t₁'))).sub
      (measurable_const.mul (mu2 s₂'))).pow_const 2).div_const _
  have hset : MeasurableSet {q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) |
      ∃ (s₁' : Fin Mc₁) (t₁' : Fin Mp₁) (s₂' : Fin Mc₂),
        (s₁', t₁') ≠ p₁ ∧ D q.1 (yraw q.1 q.2) s₁' t₁' s₂' ≤ D q.1 (yraw q.1 q.2) p₁.1 p₁.2 p₂.1} := by
    have heq : {q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) |
        ∃ (s₁' : Fin Mc₁) (t₁' : Fin Mp₁) (s₂' : Fin Mc₂),
          (s₁', t₁') ≠ p₁ ∧ D q.1 (yraw q.1 q.2) s₁' t₁' s₂' ≤ D q.1 (yraw q.1 q.2) p₁.1 p₁.2 p₂.1} =
        ⋃ (s₁' : Fin Mc₁) (t₁' : Fin Mp₁) (s₂' : Fin Mc₂),
          {q | (s₁', t₁') ≠ p₁} ∩
          {q | D q.1 (yraw q.1 q.2) s₁' t₁' s₂' ≤ D q.1 (yraw q.1 q.2) p₁.1 p₁.2 p₂.1} := by
      ext q; simp
    rw [heq]
    exact MeasurableSet.iUnion fun s₁' => MeasurableSet.iUnion fun t₁' => MeasurableSet.iUnion fun s₂' =>
      MeasurableSet.inter (MeasurableSet.const _) (measurableSet_le (hDm s₁' t₁' s₂') (hDm p₁.1 p₁.2 p₂.1))
  have hpair : Measurable (fun q : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ × (Fin n → ℝ) =>
      if ∃ (s₁' : Fin Mc₁) (t₁' : Fin Mp₁) (s₂' : Fin Mc₂),
          (s₁', t₁') ≠ p₁ ∧ D q.1 (yraw q.1 q.2) s₁' t₁' s₂' ≤ D q.1 (yraw q.1 q.2) p₁.1 p₁.2 p₂.1
        then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite hset measurable_const measurable_const
  exact hpair.lintegral_prod_right'

private lemma rx_four_class_decay {k n : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {c p C P : Fin k → NNReal}
    (hc : ∀ i, 0 < (c i : ℝ)) (hp : ∀ i, 0 < (p i : ℝ))
    (hC : ∀ i, 0 < (C i : ℝ)) (hP : ∀ i, 0 < (P i : ℝ))
    (g : ℝ) {S₁ T₁ S₂ T₂ : ℝ}
    (hS₁ : 0 ≤ S₁) (hT₁ : 0 ≤ T₁) (hS₂ : 0 ≤ S₂)
    (p₁ : Fin (codeSize S₁ n) × Fin (codeSize T₁ n))
    (p₂ : Fin (codeSize S₂ n) × Fin (codeSize T₂ n))
    {ρ₁ C₁ c₁ ρ₂ C₂ c₂ ρ₃ C₃ c₃ ρ₄ C₄ c₄ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1)
    (hρ₃0 : 0 < ρ₃) (hρ₃1 : ρ₃ < 1) (hρ₄0 : 0 < ρ₄) (hρ₄1 : ρ₄ < 1)
    (hG₁ : ∀ (M : ℕ), (0 < T₁ → (M : ℝ) ≤ 8 * (2 : ℝ) ^ ((n : ℝ) * T₁)) → (¬ 0 < T₁ → M = 0) →
      (M : ℝ≥0∞) ^ ρ₁ * ∏ t : Fin n, ENNReal.ofReal
        ((1 + (p (phaseSchedule hk hw hw_sum n t) : ℝ) /
          ((1 + ρ₁) * (1 + g ^ 2 * (P (phaseSchedule hk hw hw_sum n t) : ℝ)))) ^ (-ρ₁ / 2)) ≤
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * (n : ℝ))))
    (hG₂ : ∀ (M : ℕ), (0 < S₁ → (M : ℝ) ≤ 8 * (2 : ℝ) ^ ((n : ℝ) * (S₁ + T₁))) → (¬ 0 < S₁ → M = 0) →
      (M : ℝ≥0∞) ^ ρ₂ * ∏ t : Fin n, ENNReal.ofReal
        ((1 + ((c (phaseSchedule hk hw hw_sum n t) : ℝ) + (p (phaseSchedule hk hw hw_sum n t) : ℝ)) /
          ((1 + ρ₂) * (1 + g ^ 2 * (P (phaseSchedule hk hw hw_sum n t) : ℝ)))) ^ (-ρ₂ / 2)) ≤
      ENNReal.ofReal (C₂ * Real.exp (-c₂ * (n : ℝ))))
    (hG₃ : ∀ (M : ℕ), (0 < T₁ ∧ 0 < S₂ → (M : ℝ) ≤ 8 * (2 : ℝ) ^ ((n : ℝ) * (T₁ + S₂))) →
      (¬ (0 < T₁ ∧ 0 < S₂) → M = 0) →
      (M : ℝ≥0∞) ^ ρ₃ * ∏ t : Fin n, ENNReal.ofReal
        ((1 + ((p (phaseSchedule hk hw hw_sum n t) : ℝ) + g ^ 2 * (C (phaseSchedule hk hw hw_sum n t) : ℝ)) /
          ((1 + ρ₃) * (1 + g ^ 2 * (P (phaseSchedule hk hw hw_sum n t) : ℝ)))) ^ (-ρ₃ / 2)) ≤
      ENNReal.ofReal (C₃ * Real.exp (-c₃ * (n : ℝ))))
    (hG₄ : ∀ (M : ℕ), (0 < S₁ ∧ 0 < S₂ → (M : ℝ) ≤ 8 * (2 : ℝ) ^ ((n : ℝ) * (S₁ + T₁ + S₂))) →
      (¬ (0 < S₁ ∧ 0 < S₂) → M = 0) →
      (M : ℝ≥0∞) ^ ρ₄ * ∏ t : Fin n, ENNReal.ofReal
        ((1 + ((c (phaseSchedule hk hw hw_sum n t) : ℝ) + (p (phaseSchedule hk hw hw_sum n t) : ℝ) +
            g ^ 2 * (C (phaseSchedule hk hw hw_sum n t) : ℝ)) /
          ((1 + ρ₄) * (1 + g ^ 2 * (P (phaseSchedule hk hw hw_sum n t) : ℝ)))) ^ (-ρ₄ / 2)) ≤
      ENNReal.ofReal (C₄ * Real.exp (-c₄ * (n : ℝ)))) :
    let q := phaseSchedule hk hw hw_sum n
    let N : Fin n → NNReal := fun t => 1 + NNReal.mk (g ^ 2) (sq_nonneg g) * P (q t)
    ∫⁻ cb, rxRawErr g N p₁ p₂ cb ∂(μCB (fun t => c (q t)) (fun t => p (q t))
      (fun t => C (q t)) (fun t => P (q t))) ≤
    ENNReal.ofReal (C₁ * Real.exp (-c₁ * (n : ℝ))) +
    ENNReal.ofReal (C₂ * Real.exp (-c₂ * (n : ℝ))) +
    ENNReal.ofReal (C₃ * Real.exp (-c₃ * (n : ℝ))) +
    ENNReal.ofReal (C₄ * Real.exp (-c₄ * (n : ℝ))) := by
  intro q N
  let Mc₁ := codeSize S₁ n
  let Mp₁ := codeSize T₁ n
  let Mc₂ := codeSize S₂ n
  have hMc₁_le : (Mc₁ : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * S₁) := codeSize_le_two_rpow hS₁ n
  have hMp₁_le : (Mp₁ : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * T₁) := codeSize_le_two_rpow hT₁ n
  have hMc₂_le : (Mc₂ : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * S₂) := codeSize_le_two_rpow hS₂ n
  have hsub_le : ∀ m : ℕ, ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := fun m => by exact_mod_cast Nat.sub_le m 1
  have hrx := rx_gallager_bound
    (vc₁ := fun t => c (q t)) (vp₁ := fun t => p (q t))
    (vc₂ := fun t => C (q t)) (vp₂ := fun t => P (q t))
    (fun t => hc (q t)) (fun t => hp (q t)) (fun t => hC (q t)) (fun t => hP (q t))
    g p₁.1 p₁.2 p₂.1 p₂.2 hρ₁0 hρ₁1 hρ₂0 hρ₂1 hρ₃0 hρ₃1 hρ₄0 hρ₄1
  refine hrx.trans ?_
  have hb1 := hG₁ (Mp₁ - 1) (fun _ => by
    have : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * T₁) := Real.rpow_pos_of_pos (by norm_num) _
    linarith [hsub_le Mp₁]) (fun h => codeSize_sub_one_eq_zero hT₁ h n)
  have hb2 := hG₂ ((Mc₁ - 1) * Mp₁) (fun _ => by
    push_cast
    calc ((Mc₁ - 1 : ℕ) : ℝ) * (Mp₁ : ℝ)
        ≤ (Mc₁ : ℝ) * (Mp₁ : ℝ) := mul_le_mul_of_nonneg_right (hsub_le Mc₁) (Nat.cast_nonneg _)
      _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * S₁)) * (2 * (2 : ℝ) ^ ((n : ℝ) * T₁)) :=
          mul_le_mul hMc₁_le hMp₁_le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (2 : ℝ) ^ ((n : ℝ) * (S₁ + T₁)) := by
          rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 8 * (2 : ℝ) ^ ((n : ℝ) * (S₁ + T₁)) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S₁ + T₁)) := Real.rpow_nonneg (by norm_num) _
          linarith) (fun h => by rw [codeSize_sub_one_eq_zero hS₁ h n, zero_mul])
  have hb3 := hG₃ ((Mp₁ - 1) * (Mc₂ - 1)) (fun _ => by
    push_cast
    calc ((Mp₁ - 1 : ℕ) : ℝ) * ((Mc₂ - 1 : ℕ) : ℝ)
        ≤ (Mp₁ : ℝ) * (Mc₂ : ℝ) := mul_le_mul (hsub_le Mp₁) (hsub_le Mc₂) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * T₁)) * (2 * (2 : ℝ) ^ ((n : ℝ) * S₂)) :=
          mul_le_mul hMp₁_le hMc₂_le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (2 : ℝ) ^ ((n : ℝ) * (T₁ + S₂)) := by
          rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 8 * (2 : ℝ) ^ ((n : ℝ) * (T₁ + S₂)) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (T₁ + S₂)) := Real.rpow_nonneg (by norm_num) _
          linarith) (fun h => by
    rw [not_and_or] at h
    rcases h with h | h
    · rw [codeSize_sub_one_eq_zero hT₁ h n, zero_mul]
    · rw [codeSize_sub_one_eq_zero hS₂ h n, mul_zero])
  have hb4 := hG₄ ((Mc₁ - 1) * Mp₁ * (Mc₂ - 1)) (fun _ => by
    push_cast
    calc ((Mc₁ - 1 : ℕ) : ℝ) * (Mp₁ : ℝ) * ((Mc₂ - 1 : ℕ) : ℝ)
        ≤ (Mc₁ : ℝ) * (Mp₁ : ℝ) * (Mc₂ : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hsub_le Mc₁) (Nat.cast_nonneg _))
            (hsub_le Mc₂) (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * S₁)) * (2 * (2 : ℝ) ^ ((n : ℝ) * T₁)) *
            (2 * (2 : ℝ) ^ ((n : ℝ) * S₂)) :=
          mul_le_mul (mul_le_mul hMc₁_le hMp₁_le (Nat.cast_nonneg _) (by positivity))
            hMc₂_le (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (2 : ℝ) ^ ((n : ℝ) * (S₁ + T₁ + S₂)) := by
          rw [mul_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring) (fun h => by
    rw [not_and_or] at h
    rcases h with h | h
    · rw [codeSize_sub_one_eq_zero hS₁ h n, zero_mul, zero_mul]
    · rw [codeSize_sub_one_eq_zero hS₂ h n, mul_zero])
  exact add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4

private lemma strict_interior_achievable {k : ℕ} (hk : 0 < k)
    {a b P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    {w c p C P : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hpos : ∀ i, 0 < c i ∧ 0 < p i ∧ 0 < C i ∧ 0 < P i)
    (hp₁ : ∑ i, w i * (c i + p i) < P₁)
    (hp₂ : ∑ i, w i * (C i + P i) < P₂)
    {S₁ T₁ S₂ T₂ : ℝ}
    (hS₁ : 0 ≤ S₁) (hT₁ : 0 ≤ T₁) (hS₂ : 0 ≤ S₂) (hT₂ : 0 ≤ T₂)
    (m1 : 0 < T₁ → T₁ < ∑ i, w i * gcap (p i / (1 + a ^ 2 * P i)))
    (m2 : 0 < S₁ → S₁ + T₁ < ∑ i, w i * gcap ((c i + p i) / (1 + a ^ 2 * P i)))
    (m3 : 0 < T₁ → 0 < S₂ → T₁ + S₂ < ∑ i, w i * gcap ((p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)))
    (m4 : 0 < S₁ → 0 < S₂ → S₁ + T₁ + S₂ < ∑ i, w i * gcap ((c i + p i + a ^ 2 * C i) / (1 + a ^ 2 * P i)))
    (m5 : 0 < T₂ → T₂ < ∑ i, w i * gcap (P i / (1 + b ^ 2 * p i)))
    (m6 : 0 < S₂ → S₂ + T₂ < ∑ i, w i * gcap ((C i + P i) / (1 + b ^ 2 * p i)))
    (m7 : 0 < T₂ → 0 < S₁ → T₂ + S₁ < ∑ i, w i * gcap ((P i + b ^ 2 * c i) / (1 + b ^ 2 * p i)))
    (m8 : 0 < S₂ → 0 < S₁ → S₂ + T₂ + S₁ < ∑ i, w i * gcap ((C i + P i + b ^ 2 * c i) / (1 + b ^ 2 * p i))) :
    InGaussianICAchievable a b P₁ P₂ (S₁ + T₁) (S₂ + T₂) := by
  classical
  refine ⟨add_nonneg hS₁ hT₁, add_nonneg hS₂ hT₂, fun ε hε => ?_⟩
  let cNN : Fin k → NNReal := fun i => NNReal.mk (c i) (hpos i).1.le
  let pNN : Fin k → NNReal := fun i => NNReal.mk (p i) (hpos i).2.1.le
  let CNN : Fin k → NNReal := fun i => NNReal.mk (C i) (hpos i).2.2.1.le
  let PNN : Fin k → NNReal := fun i => NNReal.mk (P i) (hpos i).2.2.2.le
  let N₁r : Fin k → ℝ := fun i => 1 + a ^ 2 * P i
  let N₂r : Fin k → ℝ := fun i => 1 + b ^ 2 * p i
  have hN₁r : ∀ i, 0 < N₁r i := fun i => by have := (hpos i).2.2.2; dsimp only [N₁r]; positivity
  have hN₂r : ∀ i, 0 < N₂r i := fun i => by have := (hpos i).2.1; dsimp only [N₂r]; positivity
  -- Power tail parameters
  obtain ⟨Cp1, cp1, hCp1, hcp1, hpow1⟩ := power_tail_bound hk hw hw_sum
    (τ := fun i => cNN i + pNN i)
    (fun i => by show 0 < c i + p i; linarith [(hpos i).1, (hpos i).2.1]) hP₁ hp₁
  obtain ⟨Cp2, cp2, hCp2, hcp2, hpow2⟩ := power_tail_bound hk hw hw_sum
    (τ := fun i => CNN i + PNN i)
    (fun i => by show 0 < C i + P i; linarith [(hpos i).2.2.1, (hpos i).2.2.2]) hP₂ hp₂
  -- 8 Gallager parameters (4 at Rx 1, 4 at Rx 2)
  obtain ⟨ρ₁, C₁, c₁, hρ₁0, hρ₁1, hC₁, hc₁, hG₁⟩ := choose_gallager_params hk hw hw_sum
    (fun i => (hpos i).2.1) hN₁r (0 < T₁) m1
  obtain ⟨ρ₂, C₂, c₂, hρ₂0, hρ₂1, hC₂, hc₂, hG₂⟩ := choose_gallager_params hk hw hw_sum
    (fun i => add_pos (hpos i).1 (hpos i).2.1) hN₁r (0 < S₁) m2
  obtain ⟨ρ₃, C₃, c₃, hρ₃0, hρ₃1, hC₃, hc₃, hG₃⟩ := choose_gallager_params hk hw hw_sum
    (fun i => by have := (hpos i).2.1; have := (hpos i).2.2.1; positivity) hN₁r
    (0 < T₁ ∧ 0 < S₂) (fun h => m3 h.1 h.2)
  obtain ⟨ρ₄, C₄, c₄, hρ₄0, hρ₄1, hC₄, hc₄, hG₄⟩ := choose_gallager_params hk hw hw_sum
    (fun i => by have := (hpos i).1; have := (hpos i).2.1; have := (hpos i).2.2.1; positivity) hN₁r
    (0 < S₁ ∧ 0 < S₂) (fun h => m4 h.1 h.2)
  obtain ⟨ρ₅, C₅, c₅, hρ₅0, hρ₅1, hC₅, hc₅, hG₅⟩ := choose_gallager_params hk hw hw_sum
    (fun i => (hpos i).2.2.2) hN₂r (0 < T₂) m5
  obtain ⟨ρ₆, C₆, c₆, hρ₆0, hρ₆1, hC₆, hc₆, hG₆⟩ := choose_gallager_params hk hw hw_sum
    (fun i => add_pos (hpos i).2.2.1 (hpos i).2.2.2) hN₂r (0 < S₂) m6
  obtain ⟨ρ₇, C₇, c₇, hρ₇0, hρ₇1, hC₇, hc₇, hG₇⟩ := choose_gallager_params hk hw hw_sum
    (fun i => by have := (hpos i).2.2.2; have := (hpos i).1; positivity) hN₂r
    (0 < T₂ ∧ 0 < S₁) (fun h => m7 h.1 h.2)
  obtain ⟨ρ₈, C₈, c₈, hρ₈0, hρ₈1, hC₈, hc₈, hG₈⟩ := choose_gallager_params hk hw hw_sum
    (fun i => by have := (hpos i).2.2.1; have := (hpos i).2.2.2; have := (hpos i).1; positivity) hN₂r
    (0 < S₂ ∧ 0 < S₁) (fun h => m8 h.1 h.2)
  -- Choose N₀ so that sum of all 10 exponential terms ≤ ε / 2 for n ≥ N₀
  let totalBound : ℕ → ℝ := fun n =>
    Cp1 * Real.exp (-cp1 * (n : ℝ)) + Cp2 * Real.exp (-cp2 * (n : ℝ)) +
    C₁ * Real.exp (-c₁ * (n : ℝ)) + C₂ * Real.exp (-c₂ * (n : ℝ)) +
    C₃ * Real.exp (-c₃ * (n : ℝ)) + C₄ * Real.exp (-c₄ * (n : ℝ)) +
    C₅ * Real.exp (-c₅ * (n : ℝ)) + C₆ * Real.exp (-c₆ * (n : ℝ)) +
    C₇ * Real.exp (-c₇ * (n : ℝ)) + C₈ * Real.exp (-c₈ * (n : ℝ))
  have htend : Filter.Tendsto totalBound Filter.atTop (nhds 0) := by
    have ht :=
      ((((((((tendsto_mul_exp_neg Cp1 cp1 hcp1).add (tendsto_mul_exp_neg Cp2 cp2 hcp2)).add
        (tendsto_mul_exp_neg C₁ c₁ hc₁)).add (tendsto_mul_exp_neg C₂ c₂ hc₂)).add
        (tendsto_mul_exp_neg C₃ c₃ hc₃)).add (tendsto_mul_exp_neg C₄ c₄ hc₄)).add
        (tendsto_mul_exp_neg C₅ c₅ hc₅)).add (tendsto_mul_exp_neg C₆ c₆ hc₆)).add
        (tendsto_mul_exp_neg C₇ c₇ hc₇) |>.add (tendsto_mul_exp_neg C₈ c₈ hc₈)
    simpa only [add_zero] using ht
  have hev := (htend.eventually (gt_mem_nhds (half_pos hε)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n hn => ?_⟩
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (S₁ + T₁))))
  let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (S₂ + T₂))))
  have hM₁pos : 0 < M₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  have hM₂pos : 0 < M₂ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  let Mc₁ := codeSize S₁ n
  let Mp₁ := codeSize T₁ n
  let Mc₂ := codeSize S₂ n
  let Mp₂ := codeSize T₂ n
  have hMc₁ : 0 < Mc₁ := codeSize_pos n
  have hMp₁ : 0 < Mp₁ := codeSize_pos n
  have hMc₂ : 0 < Mc₂ := codeSize_pos n
  have hMp₂ : 0 < Mp₂ := codeSize_pos n
  have hM₁le : M₁ ≤ Mc₁ * Mp₁ := by
    refine max_le (Nat.mul_pos hMc₁ hMp₁) ?_
    refine Nat.floor_le_of_le ?_
    rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_mul]
    exact mul_le_mul (rpow_le_codeSize n) (rpow_le_codeSize n)
      (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  have hM₂le : M₂ ≤ Mc₂ * Mp₂ := by
    refine max_le (Nat.mul_pos hMc₂ hMp₂) ?_
    refine Nat.floor_le_of_le ?_
    rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_mul]
    exact mul_le_mul (rpow_le_codeSize n) (rpow_le_codeSize n)
      (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  let q := phaseSchedule hk hw hw_sum n
  let vc₁ : Fin n → NNReal := fun t => cNN (q t)
  let vp₁ : Fin n → NNReal := fun t => pNN (q t)
  let vc₂ : Fin n → NNReal := fun t => CNN (q t)
  let vp₂ : Fin n → NNReal := fun t => PNN (q t)
  let N₁ : Fin n → NNReal := fun t => 1 + NNReal.mk (a ^ 2) (sq_nonneg a) * vp₂ t
  let N₂ : Fin n → NNReal := fun t => 1 + NNReal.mk (b ^ 2) (sq_nonneg b) * vp₁ t
  let μz : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
  -- Truncated encoders and ML decoders parameterized by codebook cb
  let x₁raw : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Fin M₁ → Fin n → ℝ := fun cb m₁ t =>
    let p := packIdx hM₁le m₁; cb.1 p.1 t + cb.2.1 p t
  let x₂raw : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Fin M₂ → Fin n → ℝ := fun cb m₂ t =>
    let p := packIdx hM₂le m₂; cb.2.2.1 p.1 t + cb.2.2.2 p t
  let enc₁ : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Fin M₁ → Fin n → ℝ := fun cb m₁ =>
    if ∑ t : Fin n, (x₁raw cb m₁ t) ^ 2 ≤ (n : ℝ) * P₁ then x₁raw cb m₁ else fun _ => 0
  let enc₂ : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Fin M₂ → Fin n → ℝ := fun cb m₂ =>
    if ∑ t : Fin n, (x₂raw cb m₂ t) ^ 2 ≤ (n : ℝ) * P₂ then x₂raw cb m₂ else fun _ => 0
  let D₁ : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → (Fin n → ℝ) → Fin Mc₁ → Fin Mp₁ → Fin Mc₂ → ℝ :=
    fun cb y s₁' t₁' s₂' =>
      ∑ t : Fin n, (y t - cb.1 s₁' t - cb.2.1 (s₁', t₁') t - a * cb.2.2.1 s₂' t) ^ 2 / (2 * (N₁ t : ℝ))
  let D₂ : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → (Fin n → ℝ) → Fin Mc₂ → Fin Mp₂ → Fin Mc₁ → ℝ :=
    fun cb y s₂' t₂' s₁' =>
      ∑ t : Fin n, (y t - cb.2.2.1 s₂' t - cb.2.2.2 (s₂', t₂') t - b * cb.1 s₁' t) ^ 2 / (2 * (N₂ t : ℝ))
  let dec₁ : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → (Fin n → ℝ) → Fin M₁ := fun cb y =>
    let res := mlTriple hMc₁ hMp₁ hMc₂ (D₁ cb y)
    unpackIdx hM₁pos (res.1, res.2.1)
  let dec₂ : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → (Fin n → ℝ) → Fin M₂ := fun cb y =>
    let res := mlTriple hMc₂ hMp₂ hMc₁ (D₂ cb y)
    unpackIdx hM₂pos (res.1, res.2.1)
  -- Measurability of dec₁ cb and dec₂ cb for every cb
  have hdec₁_meas : ∀ cb, Measurable (dec₁ cb) := fun cb => by
    have hproj : Measurable (fun p : Fin Mc₁ × Fin Mp₁ × Fin Mc₂ => unpackIdx hM₁pos (p.1, p.2.1)) :=
      measurable_of_countable _
    exact hproj.comp (measurable_mlTriple hMc₁ hMp₁ hMc₂ (D₁ cb) fun s₁' t₁' s₂' =>
      Finset.measurable_sum _ fun t _ =>
        (((((measurable_pi_apply t).sub measurable_const).sub measurable_const).sub
          measurable_const).pow_const 2).div_const _)
  have hdec₂_meas : ∀ cb, Measurable (dec₂ cb) := fun cb => by
    have hproj : Measurable (fun p : Fin Mc₂ × Fin Mp₂ × Fin Mc₁ => unpackIdx hM₂pos (p.1, p.2.1)) :=
      measurable_of_countable _
    exact hproj.comp (measurable_mlTriple hMc₂ hMp₂ hMc₁ (D₂ cb) fun s₂' t₂' s₁' =>
      Finset.measurable_sum _ fun t _ =>
        (((((measurable_pi_apply t).sub measurable_const).sub measurable_const).sub
          measurable_const).pow_const 2).div_const _)
  -- Power constraints always hold for enc₁ cb and enc₂ cb
  have henc₁_pow : ∀ cb m₁, (∑ t : Fin n, (enc₁ cb m₁ t) ^ 2) ≤ (n : ℝ) * P₁ := fun cb m₁ => by
    dsimp only [enc₁]
    split_ifs with h
    · exact h
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  have henc₂_pow : ∀ cb m₂, (∑ t : Fin n, (enc₂ cb m₂ t) ^ 2) ≤ (n : ℝ) * P₂ := fun cb m₂ => by
    dsimp only [enc₂]
    split_ifs with h
    · exact h
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  -- Define ENNReal errProb and its measurable upper bound B for each (cb, m₁, m₂)
  let errENN : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Fin M₁ → Fin M₂ → ℝ≥0∞ := fun cb m₁ m₂ =>
    ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      let g₁ := ∏ i : Fin n, gaussianPdf1D 1 (z₁ i)
      let g₂ := ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)
      let y₁ := fun i => enc₁ cb m₁ i + a * enc₂ cb m₂ i + z₁ i
      let y₂ := fun i => b * enc₁ cb m₁ i + enc₂ cb m₂ i + z₂ i
      if dec₁ cb y₁ ≠ m₁ ∨ dec₂ cb y₂ ≠ m₂ then ENNReal.ofReal (g₁ * g₂) else 0
  let B1 : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Fin M₁ → ℝ≥0∞ := fun cb m₁ =>
    if (n : ℝ) * P₁ < ∑ t : Fin n, (x₁raw cb m₁ t) ^ 2 then 1 else 0
  let B2 : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Fin M₂ → ℝ≥0∞ := fun cb m₂ =>
    if (n : ℝ) * P₂ < ∑ t : Fin n, (x₂raw cb m₂ t) ^ 2 then 1 else 0
  let B3 : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Fin M₁ → Fin M₂ → ℝ≥0∞ := fun cb m₁ m₂ =>
    rxRawErr a N₁ (packIdx hM₁le m₁) (packIdx hM₂le m₂) cb
  let B4 : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → Fin M₁ → Fin M₂ → ℝ≥0∞ := fun cb m₁ m₂ =>
    rxRawErr b N₂ (packIdx hM₂le m₂) (packIdx hM₁le m₁) (cbSwap cb)
  -- Density bridge: ∫⁻ z, f z * ENNReal.ofReal (∏ i, gaussianPdf1D 1 (z i)) = ∫⁻ z, f z ∂μz
  have hdens_m : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z i))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => by
      have : (fun z : Fin n → ℝ => gaussianPdf1D 1 (z i)) =
          (fun x : ℝ => gaussianPDFReal 0 1 x) ∘ (fun z => z i) := by
        ext z; exact gaussianPdf1D_eq_gaussianPDFReal (z i)
      rw [this]
      exact (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
  have hdens_int : ∀ {f : (Fin n → ℝ) → ℝ≥0∞}, Measurable f →
      ∫⁻ z : Fin n → ℝ, f z * ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z i)) =
        ∫⁻ z : Fin n → ℝ, f z ∂μz := by
    intro f hf
    have heq := pi_gaussianReal_one_eq_withDensity n
    have hwd := lintegral_withDensity_eq_lintegral_mul volume hdens_m hf
    rw [← heq] at hwd
    rw [hwd]
    refine lintegral_congr fun z => mul_comm _ _
  have hdens_one : ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z i)) = 1 := by
    have h := hdens_int (f := fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [one_mul, lintegral_const, measure_univ, mul_one] at h
    exact h
  -- Step 1: errENN cb m₁ m₂ ≤ 1
  have herr_le_one : ∀ cb m₁ m₂, errENN cb m₁ m₂ ≤ 1 := by
    intro cb m₁ m₂
    calc errENN cb m₁ m₂
        ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
            ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) := by
          dsimp only [errENN]
          refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
          dsimp only
          split_ifs
          · rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => gaussianPdf1D_nonneg (z₁ i))]
          · exact zero_le
      _ = 1 := by
          simp_rw [lintegral_const_mul _ hdens_m, hdens_one, mul_one]
          exact hdens_one
  -- Step 2: pointwise upper bound errENN cb m₁ m₂ ≤ B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂
  have herr_le_B : ∀ cb m₁ m₂,
      errENN cb m₁ m₂ ≤ B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂ := by
    intro cb m₁ m₂
    by_cases hp1f : (n : ℝ) * P₁ < ∑ t : Fin n, (x₁raw cb m₁ t) ^ 2
    · have hB1 : B1 cb m₁ = 1 := if_pos hp1f
      exact (herr_le_one cb m₁ m₂).trans (by rw [hB1]; exact le_add_right (le_add_right (le_add_right le_rfl)))
    · by_cases hp2f : (n : ℝ) * P₂ < ∑ t : Fin n, (x₂raw cb m₂ t) ^ 2
      · have hB2 : B2 cb m₂ = 1 := if_pos hp2f
        exact (herr_le_one cb m₁ m₂).trans (by rw [hB2]; exact le_add_right (le_add_right (le_add_left le_rfl)))
      · have he1 : enc₁ cb m₁ = x₁raw cb m₁ := if_pos (not_lt.mp hp1f)
        have he2 : enc₂ cb m₂ = x₂raw cb m₂ := if_pos (not_lt.mp hp2f)
        let p₁ := packIdx hM₁le m₁
        let p₂ := packIdx hM₂le m₂
        let y₁r : (Fin n → ℝ) → Fin n → ℝ := fun z t =>
          cb.1 p₁.1 t + cb.2.1 p₁ t + a * (cb.2.2.1 p₂.1 t + cb.2.2.2 p₂ t) + z t
        let y₂r : (Fin n → ℝ) → Fin n → ℝ := fun z t =>
          cb.2.2.1 p₂.1 t + cb.2.2.2 p₂ t + b * (cb.1 p₁.1 t + cb.2.1 p₁ t) + z t
        let E₁z : (Fin n → ℝ) → ℝ≥0∞ := fun z₁ =>
          if dec₁ cb (y₁r z₁) ≠ m₁ then 1 else 0
        let E₂z : (Fin n → ℝ) → ℝ≥0∞ := fun z₂ =>
          if dec₂ cb (y₂r z₂) ≠ m₂ then 1 else 0
        have hy₁_meas : Measurable y₁r :=
          measurable_pi_lambda _ fun t => measurable_const.add (measurable_pi_apply t)
        have hy₂_meas : Measurable y₂r :=
          measurable_pi_lambda _ fun t => measurable_const.add (measurable_pi_apply t)
        have hE₁_meas : Measurable E₁z :=
          Measurable.ite (((hdec₁_meas cb).comp hy₁_meas) (measurableSet_singleton m₁)).compl
            measurable_const measurable_const
        have hE₂_meas : Measurable E₂z :=
          Measurable.ite (((hdec₂_meas cb).comp hy₂_meas) (measurableSet_singleton m₂)).compl
            measurable_const measurable_const
        have hsplit : errENN cb m₁ m₂ ≤ (∫⁻ z₁, E₁z z₁ ∂μz) + (∫⁻ z₂, E₂z z₂ ∂μz) := by
          calc errENN cb m₁ m₂
              ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                  (E₁z z₁ * ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
                    ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) +
                  ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
                    (E₂z z₂ * ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₂ i)))) := by
                refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
                have hy1eq : (fun i => enc₁ cb m₁ i + a * enc₂ cb m₂ i + z₁ i) = y₁r z₁ := by
                  ext i; simp [he1, he2, x₁raw, x₂raw, y₁r, p₁, p₂]
                have hy2eq : (fun i => b * enc₁ cb m₁ i + enc₂ cb m₂ i + z₂ i) = y₂r z₂ := by
                  ext i; simp [he1, he2, x₁raw, x₂raw, y₂r, p₁, p₂]; ring
                dsimp only
                rw [hy1eq, hy2eq]
                have hprod : ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
                    (∏ i : Fin n, gaussianPdf1D 1 (z₂ i))) =
                    ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
                      ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) :=
                  ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => gaussianPdf1D_nonneg (z₁ i))
                split_ifs with hor
                · rw [hprod]
                  rcases hor with h1 | h2
                  · have hE1 : E₁z z₁ = 1 := if_pos h1
                    rw [hE1, one_mul]; exact le_add_right le_rfl
                  · have hE2 : E₂z z₂ = 1 := if_pos h2
                    rw [hE2, one_mul]; exact le_add_left le_rfl
                · exact zero_le
            _ = (∫⁻ z₁, E₁z z₁ ∂μz) + (∫⁻ z₂, E₂z z₂ ∂μz) := by
                have hE1_prod : Measurable (fun z₁ : Fin n → ℝ =>
                    E₁z z₁ * ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i))) :=
                  hE₁_meas.mul hdens_m
                have hE2_prod : Measurable (fun z₂ : Fin n → ℝ =>
                    E₂z z₂ * ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₂ i))) :=
                  hE₂_meas.mul hdens_m
                have hinner : ∀ z₁ : Fin n → ℝ,
                    ∫⁻ z₂ : Fin n → ℝ,
                      (E₁z z₁ * ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
                        ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) +
                      ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
                        (E₂z z₂ * ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₂ i)))) =
                    E₁z z₁ * ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) +
                    ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) * (∫⁻ z₂, E₂z z₂ ∂μz) := by
                  intro z₁
                  have hleft : Measurable (fun z₂ : Fin n → ℝ =>
                      E₁z z₁ * ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
                        ENNReal.ofReal (∏ i : Fin n, gaussianPdf1D 1 (z₂ i))) :=
                    measurable_const.mul hdens_m
                  rw [lintegral_add_left hleft,
                    lintegral_const_mul _ hdens_m, hdens_one, mul_one,
                    lintegral_const_mul _ hE2_prod, hdens_int hE₂_meas]
                simp_rw [hinner]
                rw [lintegral_add_left hE1_prod,
                  hdens_int hE₁_meas, lintegral_mul_const _ hdens_m, hdens_one, one_mul]
        have hE1_le : ∫⁻ z₁, E₁z z₁ ∂μz ≤ B3 cb m₁ m₂ := by
          refine lintegral_mono fun z₁ => ?_
          dsimp only [E₁z]
          split_ifs with hneq hex
          · exact le_rfl
          · exfalso
            apply hex
            let res := mlTriple hMc₁ hMp₁ hMc₂ (D₁ cb (y₁r z₁))
            refine ⟨res.1, res.2.1, res.2.2, ?_, mlTriple_le hMc₁ hMp₁ hMc₂ (D₁ cb (y₁r z₁)) p₁.1 p₁.2 p₂.1⟩
            intro heq
            apply hneq
            dsimp only [dec₁]
            change unpackIdx hM₁pos (res.1, res.2.1) = m₁
            rw [heq]
            exact unpackIdx_packIdx hM₁pos hM₁le m₁
          · exact zero_le
          · exact zero_le
        have hE2_le : ∫⁻ z₂, E₂z z₂ ∂μz ≤ B4 cb m₁ m₂ := by
          refine lintegral_mono fun z₂ => ?_
          dsimp only [E₂z]
          split_ifs with hneq hex
          · exact le_rfl
          · exfalso
            apply hex
            let res := mlTriple hMc₂ hMp₂ hMc₁ (D₂ cb (y₂r z₂))
            refine ⟨res.1, res.2.1, res.2.2, ?_, mlTriple_le hMc₂ hMp₂ hMc₁ (D₂ cb (y₂r z₂)) p₂.1 p₂.2 p₁.1⟩
            intro heq
            apply hneq
            dsimp only [dec₂]
            change unpackIdx hM₂pos (res.1, res.2.1) = m₂
            rw [heq]
            exact unpackIdx_packIdx hM₂pos hM₂le m₂
          · exact zero_le
          · exact zero_le
        calc errENN cb m₁ m₂
            ≤ (∫⁻ z₁, E₁z z₁ ∂μz) + (∫⁻ z₂, E₂z z₂ ∂μz) := hsplit
          _ ≤ B3 cb m₁ m₂ + B4 cb m₁ m₂ := add_le_add hE1_le hE2_le
          _ ≤ B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂ := by
              rw [add_assoc]
              exact le_add_left le_rfl
  -- Step 3: Expectation of B1 + B2 + B3 + B4 over μCB is ≤ ENNReal.ofReal (ε / 2) for every (m₁, m₂)
  have hB_exp : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      (∫⁻ cb, B1 cb m₁ ∂(μCB vc₁ vp₁ vc₂ vp₂)) +
      (∫⁻ cb, B2 cb m₂ ∂(μCB vc₁ vp₁ vc₂ vp₂)) +
      (∫⁻ cb, B3 cb m₁ m₂ ∂(μCB vc₁ vp₁ vc₂ vp₂)) +
      (∫⁻ cb, B4 cb m₁ m₂ ∂(μCB vc₁ vp₁ vc₂ vp₂)) ≤ ENNReal.ofReal (ε / 2) := by
    intro m₁ m₂
    let p₁ := packIdx hM₁le m₁
    let p₂ := packIdx hM₂le m₂
    -- Bound term 1 (power 1)
    have hT1 : ∫⁻ cb, B1 cb m₁ ∂(μCB vc₁ vp₁ vc₂ vp₂) ≤
        ENNReal.ofReal (Cp1 * Real.exp (-cp1 * (n : ℝ))) := by
      have h1 := cb_powFail1_lintegral (Mc₂ := Mc₂) (Mp₂ := Mp₂) vc₁ vp₁ vc₂ vp₂ p₁.1 p₁.2 P₁
      exact h1.le.trans (hpow1 n)
    -- Bound term 2 (power 2)
    have hT2 : ∫⁻ cb, B2 cb m₂ ∂(μCB vc₁ vp₁ vc₂ vp₂) ≤
        ENNReal.ofReal (Cp2 * Real.exp (-cp2 * (n : ℝ))) := by
      have h2 := cb_powFail2_lintegral (Mc₁ := Mc₁) (Mp₁ := Mp₁) vc₁ vp₁ vc₂ vp₂ p₂.1 p₂.2 P₂
      exact h2.le.trans (hpow2 n)
    -- Bound term 3 (Receiver 1 Gallager bound)
    have hT3 : ∫⁻ cb, B3 cb m₁ m₂ ∂(μCB vc₁ vp₁ vc₂ vp₂) ≤
        ENNReal.ofReal (C₁ * Real.exp (-c₁ * (n : ℝ))) +
        ENNReal.ofReal (C₂ * Real.exp (-c₂ * (n : ℝ))) +
        ENNReal.ofReal (C₃ * Real.exp (-c₃ * (n : ℝ))) +
        ENNReal.ofReal (C₄ * Real.exp (-c₄ * (n : ℝ))) :=
      rx_four_class_decay hk hw hw_sum
        (c := cNN) (p := pNN) (C := CNN) (P := PNN)
        (fun i => (hpos i).1) (fun i => (hpos i).2.1) (fun i => (hpos i).2.2.1) (fun i => (hpos i).2.2.2)
        a hS₁ hT₁ hS₂ p₁ p₂ hρ₁0 hρ₁1 hρ₂0 hρ₂1 hρ₃0 hρ₃1 hρ₄0 hρ₄1
        (hG₁ n) (hG₂ n) (hG₃ n) (hG₄ n)
    -- Bound term 4 (Receiver 2 Gallager bound via cbSwap)
    have hT4 : ∫⁻ cb, B4 cb m₁ m₂ ∂(μCB vc₁ vp₁ vc₂ vp₂) ≤
        ENNReal.ofReal (C₅ * Real.exp (-c₅ * (n : ℝ))) +
        ENNReal.ofReal (C₆ * Real.exp (-c₆ * (n : ℝ))) +
        ENNReal.ofReal (C₇ * Real.exp (-c₇ * (n : ℝ))) +
        ENNReal.ofReal (C₈ * Real.exp (-c₈ * (n : ℝ))) := by
      have hswap_eq : ∫⁻ cb, B4 cb m₁ m₂ ∂(μCB vc₁ vp₁ vc₂ vp₂) =
          ∫⁻ cb', rxRawErr b N₂ p₂ p₁ cb' ∂(μCB vc₂ vp₂ vc₁ vp₁) :=
        (mp_cbSwap (Mc₁ := Mc₁) (Mp₁ := Mp₁) (Mc₂ := Mc₂) (Mp₂ := Mp₂) vc₁ vp₁ vc₂ vp₂).lintegral_comp
          (measurable_rxRawErr b N₂ p₂ p₁)
      rw [hswap_eq]
      exact rx_four_class_decay hk hw hw_sum
        (c := CNN) (p := PNN) (C := cNN) (P := pNN)
        (fun i => (hpos i).2.2.1) (fun i => (hpos i).2.2.2) (fun i => (hpos i).1) (fun i => (hpos i).2.1)
        b hS₂ hT₂ hS₁ p₂ p₁ hρ₅0 hρ₅1 hρ₆0 hρ₆1 hρ₇0 hρ₇1 hρ₈0 hρ₈1
        (hG₅ n) (hG₆ n) (hG₇ n) (hG₈ n)
    -- Combine all 10 bounds ≤ ENNReal.ofReal (ε / 2)
    have hsum10 := add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
    refine hsum10.trans ?_
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlt := hN₀ n hn
    dsimp only [totalBound] at hlt
    linarith
  -- Step 4: Average over (m₁, m₂) and extract a deterministic codebook cb
  let avgB : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ → ℝ≥0∞ := fun cb =>
    ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂)
  have hB1m : ∀ m₁, Measurable (fun cb => B1 cb m₁) := fun m₁ => by
    refine Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
    refine Finset.measurable_sum _ fun t _ => ?_
    have hm1 : Measurable (fun cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ => cb.1 (packIdx hM₁le m₁).1 t) :=
      (measurable_pi_apply t).comp ((measurable_pi_apply _).comp measurable_fst)
    have hm2 : Measurable (fun cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ => cb.2.1 (packIdx hM₁le m₁) t) :=
      (measurable_pi_apply t).comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
    exact (hm1.add hm2).pow_const 2
  have hB2m : ∀ m₂, Measurable (fun cb => B2 cb m₂) := fun m₂ => by
    refine Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
    refine Finset.measurable_sum _ fun t _ => ?_
    have hm1 : Measurable (fun cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ => cb.2.2.1 (packIdx hM₂le m₂).1 t) :=
      (measurable_pi_apply t).comp ((measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hm2 : Measurable (fun cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂ => cb.2.2.2 (packIdx hM₂le m₂) t) :=
      (measurable_pi_apply t).comp ((measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact (hm1.add hm2).pow_const 2
  have hB3m : ∀ m₁ m₂, Measurable (fun cb => B3 cb m₁ m₂) := fun m₁ m₂ =>
    measurable_rxRawErr a N₁ (packIdx hM₁le m₁) (packIdx hM₂le m₂)
  have hB4m : ∀ m₁ m₂, Measurable (fun cb => B4 cb m₁ m₂) := fun m₁ m₂ =>
    (measurable_rxRawErr b N₂ (packIdx hM₂le m₂) (packIdx hM₁le m₁)).comp
      (mp_cbSwap (Mc₁ := Mc₁) (Mp₁ := Mp₁) (Mc₂ := Mc₂) (Mp₂ := Mp₂) vc₁ vp₁ vc₂ vp₂).measurable
  have havgB_int : ∫⁻ cb, avgB cb ∂(μCB vc₁ vp₁ vc₂ vp₂) ≤ ENNReal.ofReal (ε / 2) := by
    have hBtot : ∀ m₁ m₂, Measurable (fun cb => B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂) :=
      fun m₁ m₂ => (((hB1m m₁).add (hB2m m₂)).add (hB3m m₁ m₂)).add (hB4m m₁ m₂)
    have hBinner : ∀ m₁, Measurable (fun cb => ∑ m₂ : Fin M₂,
        (B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂)) :=
      fun m₁ => Finset.measurable_sum _ fun m₂ _ => hBtot m₁ m₂
    have hm_sum : Measurable (fun cb => ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂)) :=
      Finset.measurable_sum _ fun m₁ _ => hBinner m₁
    dsimp only [avgB]
    rw [lintegral_const_mul _ hm_sum, lintegral_finsetSum _ fun m₁ _ => hBinner m₁]
    have hterm : ∀ m₁ : Fin M₁,
        ∫⁻ cb, ∑ m₂ : Fin M₂, (B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂) ∂(μCB vc₁ vp₁ vc₂ vp₂) ≤
        (M₂ : ℝ≥0∞) * ENNReal.ofReal (ε / 2) := by
      intro m₁
      rw [lintegral_finsetSum _ fun m₂ _ => hBtot m₁ m₂]
      calc ∑ m₂ : Fin M₂,
            ∫⁻ cb, (B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂) ∂(μCB vc₁ vp₁ vc₂ vp₂)
          ≤ ∑ _m₂ : Fin M₂, ENNReal.ofReal (ε / 2) := by
            refine Finset.sum_le_sum fun m₂ _ => ?_
            have h12 : Measurable (fun cb => B1 cb m₁ + B2 cb m₂) := (hB1m m₁).add (hB2m m₂)
            have h123 : Measurable (fun cb => B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂) := h12.add (hB3m m₁ m₂)
            rw [lintegral_add_left h123 (fun cb => B4 cb m₁ m₂),
              lintegral_add_left h12 (fun cb => B3 cb m₁ m₂),
              lintegral_add_left (hB1m m₁) (fun cb => B2 cb m₂)]
            exact hB_exp m₁ m₂
        _ = (M₂ : ℝ≥0∞) * ENNReal.ofReal (ε / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hMprod_ne0 : ((M₁ * M₂ : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos hM₁pos hM₂pos).ne'
    have hMprod_top : ((M₁ * M₂ : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ *
            ∑ m₁ : Fin M₁, ∫⁻ cb, ∑ m₂ : Fin M₂,
              (B1 cb m₁ + B2 cb m₂ + B3 cb m₁ m₂ + B4 cb m₁ m₂) ∂(μCB vc₁ vp₁ vc₂ vp₂)
        ≤ ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * ∑ _m₁ : Fin M₁, ((M₂ : ℝ≥0∞) * ENNReal.ofReal (ε / 2)) := by
          gcongr with m₁
          exact hterm m₁
      _ = ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * (((M₁ * M₂ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ε / 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hMprod_ne0 hMprod_top, one_mul]
  -- Extract deterministic cb with avgB cb ≤ ENNReal.ofReal ε
  obtain ⟨cb, hcb⟩ : ∃ cb : Codebook n Mc₁ Mp₁ Mc₂ Mp₂, avgB cb ≤ ENNReal.ofReal ε := by
    by_contra hno
    push Not at hno
    have hge : ENNReal.ofReal ε ≤ ∫⁻ cb, avgB cb ∂(μCB vc₁ vp₁ vc₂ vp₂) := by
      calc ENNReal.ofReal ε = ∫⁻ _ : Codebook n Mc₁ Mp₁ Mc₂ Mp₂, ENNReal.ofReal ε ∂(μCB vc₁ vp₁ vc₂ vp₂) := by
            simp
        _ ≤ ∫⁻ cb, avgB cb ∂(μCB vc₁ vp₁ vc₂ vp₂) := lintegral_mono fun cb => (hno cb).le
    have hle := hge.trans havgB_int
    have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
      (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)
    exact not_lt_of_ge hle hlt
  -- Package deterministic code (enc₁ cb, enc₂ cb, dec₁ cb, dec₂ cb)
  refine ⟨enc₁ cb, enc₂ cb, dec₁ cb, dec₂ cb, hdec₁_meas cb, hdec₂_meas cb,
    henc₁_pow cb, henc₂_pow cb, ?_⟩
  have havg_enn : ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, errENN cb m₁ m₂ ≤
      ENNReal.ofReal ε := by
    dsimp only [avgB] at hcb
    refine le_trans ?_ hcb
    gcongr with m₁ _ m₂ _
    exact herr_le_B cb m₁ m₂
  have hne_top : ∀ m₁ m₂, errENN cb m₁ m₂ ≠ ⊤ := fun m₁ m₂ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (herr_le_one cb m₁ m₂)
  have hsum_eq : ENNReal.ofReal (((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (errENN cb m₁ m₂).toReal) =
      ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, errENN cb m₁ m₂ := by
    have hpos_card : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hM₁pos hM₂pos)
    rw [ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos hpos_card,
      ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)]
    congr 1
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun m₂ _ => ENNReal.ofReal_toReal (hne_top m₁ m₂)
  rw [← hsum_eq] at havg_enn
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp havg_enn

end GICProof

theorem GICDerived.ancestor_main : OMA.R_itp_gaussian_interference_channel_R1.H1 := by
  intro a b P₁ P₂ _ha _hb hP₁ hP₂ r hr
  rcases hr with ⟨hr₁, hr₂, k, _hk10, w, c, p, C, P, hw, hw_sum, hnonneg,
    hp₁, hp₂, h1, h2, h3, h4, h5, h6, h7⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hkeq
    simp at hw_sum
  obtain ⟨c1, p1, C1, P1, S₁, T₁, S₂, T₂, hnn1, hp₁1, hp₂1,
      hS₁, hT₁, hS₂, hT₂, hr₁eq, hr₂eq, m1, m2, m3, m4, m5, m6, m7, m8⟩ :=
    GICProof.cmg_split hr₁ hr₂ hw hnonneg hp₁ hp₂ h1 h2 h3 h4 h5 h6 h7
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨c', p', C', P', S₁', T₁', S₂', T₂', hdist, hpos', hp₁', hp₂',
      hS₁', hT₁', hS₂', hT₂', m1', m2', m3', m4', m5', m6', m7', m8'⟩ :=
    GICProof.interior_perturbation hP₁ hP₂ hδ hw_sum hnn1 hp₁1 hp₂1
      hS₁ hT₁ hS₂ hT₂ hr₁eq hr₂eq m1 m2 m3 m4 m5 m6 m7 m8
  refine ⟨(S₁' + T₁', S₂' + T₂'), ?_, hdist⟩
  exact GICProof.strict_interior_achievable hk_pos hP₁ hP₂ hw hw_sum hpos' hp₁' hp₂'
    hS₁' hT₁' hS₂' hT₂' m1' m2' m3' m4' m5' m6' m7' m8'

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R1_H1_R1.H2 := by
  intro a b P₁ P₂ ha hb hP₁ hP₂ r hr1 hr2 hex
  obtain ⟨k, hk, w, c, p, C, P, S₁, T₁, S₂, T₂, hw, hsum, hnn, hPw1, hPw2, hS1, hT1, hS2, hT2,
    hr1eq, hr2eq, hI⟩ := hex
  dsimp only at hI
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hI
  refine GICDerived.ancestor_main a b P₁ P₂ ha hb hP₁ hP₂ ?_
  rw [Set.mem_setOf_eq]
  refine ⟨hr1, hr2, k, hk, w, c, p, C, P, hw, hsum, hnn, hPw1, hPw2, ?_⟩
  dsimp only
  simp only [mul_add, Finset.sum_add_distrib] at i1 i2 i3 i4 i5 i6 i7 i8 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

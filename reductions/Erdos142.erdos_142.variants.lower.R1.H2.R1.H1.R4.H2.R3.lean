import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2
-- Credit: @mucoucah
-- CREDIT: OpenAI, openai/math, Quasipolynomial Bounds for Arithmetic Progressions (2026), commit 3344da5, lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean (subquadratic_patch_descent) and Sampling/ScoredPatchDensityStep.lean (scored_patch_density_step), Apache-2.0 (source, not solver).
-- CREDIT: @YevhenDiachenko0, PR #36701 (reduction lower.R1.H2.R1.H1.R3): statements of H1 and H2 and the budget glue (concave_drop, log_two_add_le, ev_budget and the parameter choice) copied and adapted (source, not solver).
-- CREDIT: @Pixelstorm44, merged reduction lower.R1.H2.R1.H1.R4: the statement of the target step (the potential-preserving shrink).

/-!
# The k ≥ 5 shrink step from OpenAI's patch source and density step

The target is the potential-preserving shrink step: a sparse k-progression-free S ⊆ [1, N] with
log-density p above a threshold and potential log log N - C p^β at least B has a shorter progression
(M < N) on which the potential does not decrease. This file splits it at the two deep inputs of
the openai/math proof (subquadratic_patch_descent), exactly as in PR #36701:

* H1 (patch source): an amplified correlation of 1_S with a polynomial patch (written out with
  Mathlib objects). In openai/math: SubquadraticPatchSource with exists_selected_density_drop.
* H2 (structured density step): such a correlation gives a progression of larger density and
  log log length at most L₀ + 2 s² R smaller. In openai/math: scored_patch_density_step.

With C = 1 and β = 1 - ν / 2, concavity of x ↦ x^β gives p^β - u^β ≥ β c p^(ν/2), which pays the
loss in log log of the length. The case M = N is excluded because it would force the pulled-back set
to be S itself, contradicting the density gain G > 1.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3

open Filter Real
open scoped Topology

/-- Source: a sparse progression-free set has an amplified correlation with a polynomial patch. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (s : ℕ) (ν c B D p₀ C₁ : ℝ), 0 < ν ∧ ν < 1 ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ D ∧
    ∀ (N : ℕ) (S : Finset ℕ) (p : ℝ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      p = max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) →
      p₀ ≤ p → p ^ (1 - ν / 2) + C₁ ≤ Real.log (Real.log (N : ℝ)) →
      ∃ (d M a q : ℕ) (U G : ℝ) (w : Fin d → ℕ)
        (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
        (Φ : (Fin d → ℝ) → ℝ) (L : NNReal),
        (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ Monotone w ∧
        (∀ i, P i ∈ MvPolynomial.restrictSupport ℝ
          {m | Finsupp.weight (Sum.elim (fun _ : Unit ↦ (1 : ℕ))
            (fun j : Fin i.val ↦ w ⟨j.val, lt_trans j.isLt i.isLt⟩)) m ≤ w i}) ∧
        (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧ (∀ x, Φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧
        LipschitzWith L Φ ∧
        0 < q ∧ (∀ n < M, a + q * n ∈ Finset.Icc 1 N) ∧ 1 ≤ U ∧
        Real.log (N : ℝ) - U ≤ Real.log (M : ℝ) ∧ (L : ℝ) + 1 ≤ Real.exp U ∧
        Real.log ((d : ℝ) + 1) ≤ B * Real.log (2 + p) ∧
        Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ∧
        0 < G ∧ c * p ^ ν ≤ Real.log G ∧
        Real.exp (-U) ≤ (∑ n ∈ Finset.range M,
          ((if a + q * n ∈ S then (1 : ℝ) else 0) - G * ((S.card : ℝ) / (N : ℝ))) *
            ∑' b : Fin d → ℤ, Φ (fun i ↦ (b i : ℝ) - MvPolynomial.aeval
              (Sum.elim (fun _ : Unit ↦ (n : ℝ))
                (fun j : Fin i.val ↦ (b ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) (P i))) /
          (M : ℝ)

/-- Structured density step: a correlation with a patch gives a denser progression. -/
def H2 : Prop :=
  ∀ s : ℕ, ∃ L₀ : ℝ, ∀ (N : ℕ) (S : Finset ℕ) (p : ℝ) (d M a q : ℕ) (U R V G δ : ℝ)
      (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (Φ : (Fin d → ℝ) → ℝ) (L : NNReal),
    (∀ i, 1 ≤ w i ∧ w i ≤ s) → Monotone w →
    (∀ i, P i ∈ MvPolynomial.restrictSupport ℝ
      {m | Finsupp.weight (Sum.elim (fun _ : Unit ↦ (1 : ℕ))
        (fun j : Fin i.val ↦ w ⟨j.val, lt_trans j.isLt i.isLt⟩)) m ≤ w i}) →
    (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) → (∀ x, Φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) →
    LipschitzWith L Φ →
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    p = max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) →
    0 < q → (∀ n < M, a + q * n ∈ Finset.Icc 1 N) → 1 ≤ U →
    Real.log (N : ℝ) - U ≤ Real.log (M : ℝ) → (L : ℝ) + 1 ≤ Real.exp U →
    Real.log ((d : ℝ) + 1) ≤ R → Real.log U ≤ V →
    L₀ + ((2 * s * s + 1 : ℕ) : ℝ) * R + V ≤ Real.log (Real.log (N : ℝ)) →
    0 < G → δ ≤ Real.log G → 2 ≤ p - δ →
    Real.exp (-U) ≤ (∑ n ∈ Finset.range M,
      ((if a + q * n ∈ S then (1 : ℝ) else 0) - G * ((S.card : ℝ) / (N : ℝ))) *
        ∑' b : Fin d → ℤ, Φ (fun i ↦ (b i : ℝ) - MvPolynomial.aeval
          (Sum.elim (fun _ : Unit ↦ (n : ℝ))
            (fun j : Fin i.val ↦ (b ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) (P i))) /
      (M : ℝ) →
    ∃ a' q' M' : ℕ, 0 < q' ∧ 2 ≤ M' ∧
      (∀ i ∈ Finset.Icc 1 M', a' + (i - 1) * q' ∈ Finset.Icc 1 N) ∧
      Real.log (Real.log (N : ℝ)) - (L₀ + ((2 * s * s : ℕ) : ℝ) * R) ≤
        Real.log (Real.log (M' : ℝ)) ∧
      G * ((S.card : ℝ) / (N : ℝ)) <
        (((Finset.Icc 1 M').filter (fun i ↦ a' + (i - 1) * q' ∈ S)).card : ℝ) / (M' : ℝ) ∧
      max 2 (Real.log (2 * (M' : ℝ) /
        (((Finset.Icc 1 M').filter (fun i ↦ a' + (i - 1) * q' ∈ S)).card : ℝ))) ≤ p - δ

/-- Concavity of x ↦ x^β for 0 ≤ β ≤ 1, in tangent-line form at p. -/
lemma concave_drop {p δ β : ℝ} (hp : 0 < p) (_hδ0 : 0 ≤ δ) (hδp : δ ≤ p) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : (p - δ) ^ β ≤ p ^ β - β * p ^ (β - 1) * δ := by
  have hs : -1 ≤ -δ / p := by
    rw [neg_div, neg_le_neg_iff, div_le_one hp]
    exact hδp
  have h := rpow_one_add_le_one_add_mul_self hs hβ0 hβ1
  have h1 : 0 ≤ 1 + -δ / p := by linarith
  have e1 : p - δ = p * (1 + -δ / p) := by
    field_simp
    ring
  have e2 : p ^ (β - 1) = p ^ β / p := Real.rpow_sub_one hp.ne' β
  have hpβ : 0 ≤ p ^ β := Real.rpow_nonneg hp.le β
  calc (p - δ) ^ β = p ^ β * (1 + -δ / p) ^ β := by rw [e1, Real.mul_rpow hp.le h1]
    _ ≤ p ^ β * (1 + β * (-δ / p)) := mul_le_mul_of_nonneg_left h hpβ
    _ = p ^ β - β * p ^ (β - 1) * δ := by
      rw [e2]
      field_simp
      ring

/-- A power bound for log (2 + p). -/
lemma log_two_add_le {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    Real.log (2 + p) ≤ 2 ^ ε / ε * p ^ ε := by
  have h := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 + p by linarith) hε
  have h2 : (2 + p) ^ ε ≤ (2 * p) ^ ε := Real.rpow_le_rpow (by linarith) (by linarith) hε.le
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
  calc Real.log (2 + p) ≤ (2 + p) ^ ε / ε := h
    _ ≤ (2 ^ ε * p ^ ε) / ε := div_le_div_of_nonneg_right h2 hε.le
    _ = 2 ^ ε / ε * p ^ ε := by ring

/-- Logarithmic resources are eventually dominated by a larger power. -/
lemma ev_budget (K₁ K₂ K₃ K₄ a γ : ℝ) (h1 : 0 ≤ K₁) (h2 : 0 ≤ K₂) (h4 : 0 < K₄) (ha : 0 ≤ a)
    (haγ : a < γ) :
    ∀ᶠ p : ℝ in atTop,
      K₁ * Real.log (2 + p) + K₂ * p ^ a * Real.log (2 + p) + K₃ ≤ K₄ * p ^ γ := by
  have hε0 : 0 < (γ - a) / 2 := by linarith
  have hA0 : 0 ≤ 2 ^ ((γ - a) / 2) / ((γ - a) / 2) := by positivity
  have hev : ∀ᶠ p : ℝ in atTop,
      ((K₁ + K₂) * (2 ^ ((γ - a) / 2) / ((γ - a) / 2)) + |K₃|) / K₄ ≤ p ^ ((γ - a) / 2) :=
    (tendsto_rpow_atTop hε0).eventually_ge_atTop _
  filter_upwards [hev, eventually_ge_atTop (2 : ℝ)] with p hpε hp2
  set ε : ℝ := (γ - a) / 2 with hε
  set A : ℝ := 2 ^ ε / ε with hA
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hlog : Real.log (2 + p) ≤ A * p ^ ε := log_two_add_le hp2 hε0
  have hpa : 0 ≤ p ^ a := Real.rpow_nonneg hp0.le a
  have e1 : p ^ a * p ^ ε = p ^ (a + ε) := (Real.rpow_add hp0 a ε).symm
  have hq1 : p ^ ε ≤ p ^ (a + ε) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hq0 : 1 ≤ p ^ (a + ε) := Real.one_le_rpow hp1 (by linarith)
  have e2 : p ^ γ = p ^ (a + ε) * p ^ ε := by
    rw [← Real.rpow_add hp0]
    congr 1
    rw [hε]
    ring
  have t1 : K₁ * Real.log (2 + p) ≤ K₁ * A * p ^ (a + ε) := by
    calc K₁ * Real.log (2 + p) ≤ K₁ * (A * p ^ ε) := mul_le_mul_of_nonneg_left hlog h1
      _ ≤ K₁ * (A * p ^ (a + ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq1 hA0) h1
      _ = K₁ * A * p ^ (a + ε) := by ring
  have t2 : K₂ * p ^ a * Real.log (2 + p) ≤ K₂ * A * p ^ (a + ε) := by
    calc K₂ * p ^ a * Real.log (2 + p) ≤ K₂ * p ^ a * (A * p ^ ε) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg h2 hpa)
      _ = K₂ * A * (p ^ a * p ^ ε) := by ring
      _ = K₂ * A * p ^ (a + ε) := by rw [e1]
  have t3 : K₃ ≤ |K₃| * p ^ (a + ε) := by
    calc K₃ ≤ |K₃| := le_abs_self K₃
      _ = |K₃| * 1 := (mul_one _).symm
      _ ≤ |K₃| * p ^ (a + ε) := mul_le_mul_of_nonneg_left hq0 (abs_nonneg _)
  have t4 : (K₁ + K₂) * A + |K₃| ≤ K₄ * p ^ ε := by
    rw [div_le_iff₀ h4] at hpε
    linarith
  have hq : 0 ≤ p ^ (a + ε) := by linarith
  have e3 : ((K₁ + K₂) * A + |K₃|) * p ^ (a + ε) =
      K₁ * A * p ^ (a + ε) + K₂ * A * p ^ (a + ε) + |K₃| * p ^ (a + ε) := by ring
  calc K₁ * Real.log (2 + p) + K₂ * p ^ a * Real.log (2 + p) + K₃
      ≤ ((K₁ + K₂) * A + |K₃|) * p ^ (a + ε) := by linarith
    _ ≤ K₄ * p ^ ε * p ^ (a + ε) := mul_le_mul_of_nonneg_right t4 hq
    _ = K₄ * p ^ γ := by rw [e2]; ring

/-- The potential-preserving shrink step of the merged reduction lower.R1.H2.R1.H1.R4, from H1 and H2.
Budget glue adapted from PR #36701 (@YevhenDiachenko0), with C = 1 and β = 1 - ν / 2. -/
theorem shrink_of_source (h1 : H1) (h2 : H2) {k : ℕ} (hk : 4 ≤ k) :
  ∃ (β C T B : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      T < p → B ≤ Real.log (Real.log (N : ℝ)) - C * p ^ β →
        ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧ M < N ∧
          (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
          let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
          let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
          0 < U.card ∧
            Real.log (Real.log (N : ℝ)) - C * p ^ β ≤ Real.log (Real.log (M : ℝ)) - C * u ^ β := by
  obtain ⟨s, ν, c, B, D, p₀, C₁, hν, hν1, hc, hB, hD, hsrc⟩ := h1 k hk
  obtain ⟨L₀, hstep⟩ := h2 s
  set β : ℝ := 1 - ν / 2 with hβdef
  have hβ0 : 0 < β := by rw [hβdef]; linarith
  have hβ1 : β < 1 := by rw [hβdef]; linarith
  have hβq : 1 / 4 < β := by rw [hβdef]; linarith
  have hK1 : (0 : ℝ) ≤ ((2 * s * s + 1 : ℕ) : ℝ) * B := by positivity
  have hK1' : (0 : ℝ) ≤ ((2 * s * s : ℕ) : ℝ) * B := by positivity
  have hE2 := ev_budget (((2 * s * s + 1 : ℕ) : ℝ) * B) D L₀ 1 (1 / 4) β hK1 hD one_pos
    (by norm_num) hβq
  have hE4 := ev_budget (((2 * s * s : ℕ) : ℝ) * B) 0 L₀ (β * c) 0 (ν / 2) hK1' le_rfl
    (mul_pos hβ0 hc) le_rfl (by linarith)
  have hE3a : ∀ᶠ p : ℝ in atTop, 1 ≤ c * p ^ ν := by
    filter_upwards [(tendsto_rpow_atTop hν).eventually_ge_atTop (1 / c)] with p hp
    rw [div_le_iff₀ hc] at hp
    linarith
  have hE3b : ∀ᶠ p : ℝ in atTop, c * p ^ ν + 2 ≤ p := by
    filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - ν)).eventually_ge_atTop
      (2 * c), eventually_ge_atTop (4 : ℝ)] with p hp1 hp4
    have hp0 : 0 < p := by linarith
    have e : p ^ ν * p ^ (1 - ν) = p := by
      rw [← Real.rpow_add hp0, show ν + (1 - ν) = 1 by ring, Real.rpow_one]
    have hpν : 0 ≤ p ^ ν := Real.rpow_nonneg hp0.le ν
    have h2c : c * p ^ ν * 2 ≤ p := by
      calc c * p ^ ν * 2 = p ^ ν * (2 * c) := by ring
        _ ≤ p ^ ν * p ^ (1 - ν) := mul_le_mul_of_nonneg_left hp1 hpν
        _ = p := e
    linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop p₀).and (hE2.and (hE4.and (hE3a.and hE3b))))
  refine ⟨β, 1, max T₀ 2, max C₁ 0, hβ0, hβ1, one_pos, ?_⟩
  intro N S hN hS hcard hfree p hTp hbud
  have hpT : T₀ ≤ p := le_trans (le_max_left _ _) hTp.le
  obtain ⟨hp₀, hb2, hb4, hc1, hc2⟩ := hT₀ p hpT
  have hp2 : (2 : ℝ) ≤ p := le_max_left _ _
  have hp0 : 0 < p := by linarith
  have hRC : C₁ ≤ max C₁ 0 := le_max_left _ _
  have hR0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hinv' : p ^ β + max C₁ 0 ≤ Real.log (Real.log (N : ℝ)) := by linarith
  obtain ⟨d, M, a, q, U, G, w, P, Φ, L, hw, hmono, hP, hΦ, hsupp, hlip, hq, hprog, hU, hM, hL,
    hd, hUV, hG, hGc, hcorr⟩ := hsrc N S p hN hS hcard hfree rfl hp₀ (by linarith)
  have hsize : L₀ + ((2 * s * s + 1 : ℕ) : ℝ) * (B * Real.log (2 + p)) +
      D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ≤ Real.log (Real.log (N : ℝ)) := by
    have e5 : ((2 * s * s + 1 : ℕ) : ℝ) * (B * Real.log (2 + p)) =
      ((2 * s * s + 1 : ℕ) : ℝ) * B * Real.log (2 + p) := by ring
    linarith
  obtain ⟨a', q', M', hq', hM', hprog', hll, hdens, hp'⟩ :=
    hstep N S p d M a q U (B * Real.log (2 + p)) (D * p ^ (1 / 4 : ℝ) * Real.log (2 + p)) G
      (c * p ^ ν) w P Φ L hw hmono hP hΦ hsupp hlip hN hS hcard rfl hq hprog hU hM hL hd hUV
      hsize hG hGc (by linarith) hcorr
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hScard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hcard
  have hα : 0 < (S.card : ℝ) / (N : ℝ) := div_pos hScard hNpos
  have hG1 : 1 < G := by
    have hcp : 0 < c * p ^ ν := mul_pos hc (Real.rpow_pos_of_pos hp0 ν)
    exact (Real.log_pos_iff hG.le).mp (lt_of_lt_of_le hcp hGc)
  have hMN : M' < N := by
    by_contra hcon
    have hNM : N ≤ M' := not_lt.mp hcon
    have h1 := hprog' 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hM2 := hprog' M' (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [Finset.mem_Icc] at h1 hM2
    have hq1 : q' = 1 := by
      by_contra hq1
      have h2q : 2 ≤ q' := by omega
      have h3 : 2 * (M' - 1) ≤ (M' - 1) * q' := by
        calc 2 * (M' - 1) = (M' - 1) * 2 := by ring
          _ ≤ (M' - 1) * q' := Nat.mul_le_mul_left _ h2q
      generalize (M' - 1) * q' = t at *
      omega
    subst hq1
    have hMeq : M' = N := by simp only [mul_one] at hM2; omega
    have ha : a' = 1 := by simp only [mul_one] at hM2; omega
    subst ha
    rw [hMeq] at hdens
    have hset : (Finset.filter (fun i ↦ 1 + (i - 1) * 1 ∈ S) (Finset.Icc 1 N)) = S := by
      ext i
      simp only [Finset.mem_filter, mul_one]
      constructor
      · rintro ⟨hi, h⟩
        have : 1 + (i - 1) = i := by have := (Finset.mem_Icc.mp hi).1; omega
        rwa [this] at h
      · intro hi
        have hi' := Finset.mem_Icc.mp (hS hi)
        refine ⟨hS hi, ?_⟩
        have : 1 + (i - 1) = i := by omega
        rwa [this]
    rw [hset] at hdens
    nlinarith [mul_lt_mul_of_pos_right hG1 hα]
  refine ⟨a', q', M', hq', hM', hMN, hprog', ?_⟩
  intro U' u
  have hM'pos : (0 : ℝ) < (M' : ℝ) := by
    have : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'
    linarith
  have hGα : 0 < G * ((S.card : ℝ) / (N : ℝ)) := mul_pos hG hα
  have hdens' : G * ((S.card : ℝ) / (N : ℝ)) < (U'.card : ℝ) / (M' : ℝ) := hdens
  have hpos : 0 < U'.card := by
    have h0 : 0 < (U'.card : ℝ) / (M' : ℝ) := lt_trans hGα hdens'
    have h0' : (0 : ℝ) < (U'.card : ℝ) := by
      by_contra hcon
      push Not at hcon
      have : (U'.card : ℝ) / (M' : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcon hM'pos.le
      linarith
    exact_mod_cast h0'
  have hp'le : u ≤ p - c * p ^ ν := hp'
  have hp'2 : (2 : ℝ) ≤ u := le_max_left _ _
  refine ⟨hpos, ?_⟩
  have hδ0 : 0 ≤ c * p ^ ν := by
    have := Real.rpow_nonneg hp0.le ν
    positivity
  have hconc := concave_drop hp0 hδ0 (by linarith) hβ0.le hβ1.le
  have hmono' : u ^ β ≤ (p - c * p ^ ν) ^ β := Real.rpow_le_rpow (by linarith) hp'le hβ0.le
  have hexp : p ^ (β - 1) * (c * p ^ ν) = c * p ^ (ν / 2) := by
    rw [mul_left_comm, ← Real.rpow_add hp0]
    congr 2
    rw [hβdef]
    ring
  have e3 : β * p ^ (β - 1) * (c * p ^ ν) = β * c * p ^ (ν / 2) := by
    rw [mul_assoc, hexp]
    ring
  have e4 : ((2 * s * s : ℕ) : ℝ) * (B * Real.log (2 + p)) =
      ((2 * s * s : ℕ) : ℝ) * B * Real.log (2 + p) := by ring
  have e6 : (0 : ℝ) * p ^ (0 : ℝ) * Real.log (2 + p) = 0 := by ring
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4.H2 := by
  intro h1 h2 k hk
  exact shrink_of_source h1 h2 (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3

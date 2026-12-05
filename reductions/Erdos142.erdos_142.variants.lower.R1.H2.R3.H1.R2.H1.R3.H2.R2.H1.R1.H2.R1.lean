import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R1.H2
-- Credit: @AllInStride

/-!
# Prime-Field Gowers U^3-Norm and Derivative-Spectrum Additive Energy Reduction (`k = 4`)

Decomposes the prime-field stretched-exponential 4-AP bound
(`OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1.H2`)
into the four stages of Gowers's 1998 U^3-inverse architecture on `ZMod p`:

- `H1`: Generalized von Neumann U^3 lower bound for 4-AP-free subsets of `ZMod p` when `2 ≤ α ^ 3 * p`.
- `H2`: Gowers U^3 Parseval extraction of a linear derivative-spectrum frequency map `ξ : ZMod p → ZMod p`.
- `H3`: Gowers additive energy lower bound on the popular derivative-spectrum graph `{(h, ξ h) : h ∈ U}`.
- `H4`: Stretched-exponential 4-AP existence from high additive energy of the popular derivative spectrum.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1

open Filter Finset Real
open scoped BigOperators

private lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (E.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (E.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma exp_stretched_dense {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ q : ℕ in atTop,
      2 ≤ Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * (q : ℝ) := by
  have hlog_top : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_top : Tendsto (fun q : ℕ => Real.log (q : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - ε)).comp hlog_top
  let K : ℝ := 3 * c
  filter_upwards [hpow_top.eventually_ge_atTop (2 * K),
    hlog_top.eventually_ge_atTop (max 2 (2 * Real.log 2)), eventually_gt_atTop 16] with q hpow hlog hq16
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlog_pos : 0 < Real.log (q : ℝ) := by linarith [le_max_left 2 (2 * Real.log 2)]
  have hsplit : Real.log (q : ℝ) ^ ε * Real.log (q : ℝ) ^ (1 - ε) = Real.log (q : ℝ) := by
    rw [← Real.rpow_add hlog_pos]
    have : ε + (1 - ε) = 1 := by ring
    rw [this, Real.rpow_one]
  have h1_le : K * Real.log (q : ℝ) ^ ε ≤ (1 / 2) * Real.log (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hlog_pos.le ε)
    linarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.log (q : ℝ) := by
    have := le_trans (le_max_right 2 (2 * Real.log 2)) hlog
    linarith
  have hsum : K * Real.log (q : ℝ) ^ ε + Real.log 2 ≤ Real.log (q : ℝ) := by linarith
  have hexp_le_q : Real.exp (K * Real.log (q : ℝ) ^ ε + Real.log 2) ≤ (q : ℝ) :=
    (Real.le_log_iff_exp_le hq_pos).mp hsum
  have h2mul : Real.exp (K * Real.log (q : ℝ) ^ ε + Real.log 2) =
      2 * Real.exp (K * Real.log (q : ℝ) ^ ε) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_q
  have hprod : Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * Real.exp (K * Real.log (q : ℝ) ^ ε) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : ((3 : ℕ) : ℝ) * (-c * Real.log (q : ℝ) ^ ε) + K * Real.log (q : ℝ) ^ ε = 0 := by
      dsimp only [K]
      norm_num
      ring
    rw [this, Real.exp_zero]
  calc
    (2 : ℝ) = Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * (2 * Real.exp (K * Real.log (q : ℝ) ^ ε)) := by
      have : Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * (2 * Real.exp (K * Real.log (q : ℝ) ^ ε)) =
          2 * (Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * Real.exp (K * Real.log (q : ℝ) ^ ε)) := by ring
      rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hexp_le_q (pow_nonneg (Real.exp_pos _).le 3)

/-- Generalized von Neumann U^3 lower bound for 4-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    2 ≤ α ^ 3 * (p : ℝ) →
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)

/-- Gowers U^3 Parseval derivative-spectrum extraction on `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    ∃ ξ : ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃) ≤
      (p : ℝ) * ∑ h₁ : ZMod p,
        ‖∑ x : ZMod p, ((g1 h₁ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Gowers additive energy lower bound for the popular derivative-spectrum graph on `ZMod p`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    ∀ (ξ : ZMod p → ZMod p) (η : ℝ), 0 < η →
      η * (p : ℝ) ^ 3 ≤
        ∑ h₁ : ZMod p,
          ‖∑ x : ZMod p, ((g1 h₁ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
      ∃ U : Finset (ZMod p),
        (∀ h ∈ U,
          (η / 2) * (p : ℝ) ^ 2 ≤
            ‖∑ x : ZMod p, ((g1 h x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
        (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
          ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
            t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧
              ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ)

/-- Stretched-exponential 4-AP existence from high additive energy of the popular derivative spectrum. -/
def H4 : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      (q : ℝ) * Real.exp (-c * Real.log (q : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ (ξ : ZMod q → ZMod q) (U : Finset (ZMod q)),
        (∀ h ∈ U,
          ((α ^ 4 / 8) ^ 8 / 2) * (q : ℝ) ^ 2 ≤
            ‖∑ x : ZMod q, ((g1 h x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
        (((α ^ 4 / 8) ^ 8) ^ 4 / 16) * (q : ℝ) ^ 3 ≤
          ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
            t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧
              ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ)) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨c, ε, hc, hε0, hε1, h4_ev⟩ := h4
  refine ⟨1, c, ε, by norm_num, hc, hε0, ?_⟩
  filter_upwards [h4_ev, exp_stretched_dense (c := c) hε0 hε1] with q h4_q hdense_q hq_prime E hE_free
  rw [one_mul]
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  by_contra! hlt
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hα_gt : Real.exp (-c * Real.log (q : ℝ) ^ ε) < α := by
    dsimp only [α]
    rwa [lt_div_iff₀ hq_pos, mul_comm]
  have hα_pos : 0 < α := lt_trans (Real.exp_pos _) hα_gt
  have hα3q : 2 ≤ α ^ 3 * (q : ℝ) := by
    have hpow : Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 ≤ α ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 3
    exact hdense_q.trans (mul_le_mul_of_nonneg_right hpow hq_pos.le)
  have hvn := h1 q E hE_free hα3q
  obtain ⟨ξ, hspec⟩ := h2 q f (balanced_abs_le_one E)
  have hchain : (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      (q : ℝ) * ∑ h₁ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 :=
    hvn.trans hspec
  have hspec_div : (α ^ 4 / 8) ^ 8 * (q : ℝ) ^ 3 ≤
      ∑ h₁ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hq_pos
    calc
      (q : ℝ) * ((α ^ 4 / 8) ^ 8 * (q : ℝ) ^ 3) = (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
      _ ≤ _ := hchain
  have hη_pos : 0 < (α ^ 4 / 8) ^ 8 := by positivity
  obtain ⟨U, hU1, hU2⟩ := h3 q f (balanced_abs_le_one E) ξ ((α ^ 4 / 8) ^ 8) hη_pos hspec_div
  exact hE_free (h4_q E hlt ⟨ξ, U, hU1, hU2⟩)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1

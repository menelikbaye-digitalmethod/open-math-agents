import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H2.R1.H2
-- Credit: @AllInStride

/-!
# Prime-Field Gowers U^4-Norm Decomposition (`k = 5`) and `k ≥ 6` Regime Split

Decomposes the prime-field stretched-exponential `k ≥ 5` bound
(`OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R1.H2`)
into the Gowers U^4 architecture for `k = 5` and the higher-order regime `k ≥ 6`:

- `H1`: Generalized von Neumann U^4 lower bound for 5-AP-free subsets of `ZMod p` when `2 ≤ α ^ 4 * p`.
- `H2`: Gowers U^4 Parseval 2-fold derivative-spectrum extraction on `ZMod p`.
- `H3`: Stretched-exponential 5-AP existence from 2-fold derivative-spectrum correlation.
- `H4`: Prime-field stretched-exponential bound for `k ≥ 6`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R1_H2_R1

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

private lemma exp_stretched_dense4 {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ q : ℕ in atTop,
      2 ≤ Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 4 * (q : ℝ) := by
  have hlog_top : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_top : Tendsto (fun q : ℕ => Real.log (q : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - ε)).comp hlog_top
  let K : ℝ := 4 * c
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
  have hprod : Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 4 * Real.exp (K * Real.log (q : ℝ) ^ ε) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : ((4 : ℕ) : ℝ) * (-c * Real.log (q : ℝ) ^ ε) + K * Real.log (q : ℝ) ^ ε = 0 := by
      dsimp only [K]
      norm_num
      ring
    rw [this, Real.exp_zero]
  calc
    (2 : ℝ) = Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 4 * (2 * Real.exp (K * Real.log (q : ℝ) ^ ε)) := by
      have : Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 4 * (2 * Real.exp (K * Real.log (q : ℝ) ^ ε)) =
          2 * (Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 4 * Real.exp (K * Real.log (q : ℝ) ^ ε)) := by ring
      rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 4 * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hexp_le_q (pow_nonneg (Real.exp_pos _).le 4)

/-- Generalized von Neumann U^4 lower bound for 5-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)

/-- Gowers U^4 Parseval 2-fold derivative-spectrum extraction on `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((g2 h₁ h₂ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Stretched-exponential 5-AP existence from 2-fold derivative-spectrum correlation on `ZMod q`. -/
def H3 : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      (q : ℝ) * Real.exp (-c * Real.log (q : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((g2 h₁ h₂ x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

/-- Prime-field stretched-exponential `k`-AP-free upper bound for `k ≥ 6`. -/
def H4 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  rcases eq_or_lt_of_le hk with rfl | hk6
  · obtain ⟨c, ε, hc, hε0, hε1, h3_ev⟩ := h3
    refine ⟨1, c, ε, by norm_num, hc, hε0, ?_⟩
    filter_upwards [h3_ev, exp_stretched_dense4 (c := c) hε0 hε1] with q h3_q hdense_q hq_prime E hE_free
    rw [one_mul]
    have : Fact q.Prime := ⟨hq_prime⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
    by_contra! hlt
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    have hα_gt : Real.exp (-c * Real.log (q : ℝ) ^ ε) < α := by
      dsimp only [α]
      rwa [lt_div_iff₀ hq_pos, mul_comm]
    have hα4q : 2 ≤ α ^ 4 * (q : ℝ) := by
      have hpow : Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 4 ≤ α ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 4
      exact hdense_q.trans (mul_le_mul_of_nonneg_right hpow hq_pos.le)
    have hvn := h1 q E hE_free hα4q
    obtain ⟨ξ, hspec⟩ := h2 q f (balanced_abs_le_one E)
    have hchain : (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
        (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ‖∑ x : ZMod q, ((g2 h₁ h₂ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 :=
      hvn.trans hspec
    have hspec_div : (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ‖∑ x : ZMod q, ((g2 h₁ h₂ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
      apply le_of_mul_le_mul_left _ hq_pos
      calc
        (q : ℝ) * ((q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) = (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 := by ring
        _ ≤ _ := hchain
    exact hE_free (h3_q E hlt ⟨ξ, hspec_div⟩)
  · exact h4 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R1_H2_R1

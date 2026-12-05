import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
# Additive-quadruple energy -> BSG linear-derivative symmetry for `R1.H2.R1.H1.R1.H1.R2.H2.R3`

Reduces super-polylogarithmic 4-AP existence from derivative-spectrum Fourier correlation to:
1. `H1` (Gowers Cauchy-Schwarz additive-quadruple energy of `ξ`).
2. `H2` (BSG + Freiman-Ruzsa linear-derivative approximation `ξ(h) = m h + b` on a dense `H`).
3. `H3` (Super-polylogarithmic 4-AP existence from linear-derivative correlation).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2_H2_R3

open Filter Real Finset
open scoped BigOperators

/-- Gowers Cauchy-Schwarz additive-quadruple energy of the derivative spectrum `ξ` on `ZMod p`. -/
def H1 : Prop :=
  ∃ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ),
      (∀ x, |f x| ≤ 1) → 0 < α →
      ∀ ξ : ZMod p → ZMod p,
        (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
        c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)


/-- Balog-Szemerédi-Gowers + Freiman-Ruzsa linear-graph correlation on a dense subset `H ⊆ ZMod p`. -/
def H2 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ (c₂ : ℝ) (K₂ : ℕ), 0 < c₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ),
        (∀ x, |f x| ≤ 1) → 0 < α →
        (∃ ξ : ZMod p → ZMod p,
          (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod p,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
                ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)) →
        ∃ (H : Finset (ZMod p)) (m b : ZMod p),
          c₂ * α ^ K₂ * (p : ℝ) ≤ (H.card : ℝ) ∧
          c₂ * α ^ K₂ * (p : ℝ) ^ 3 ≤
            ∑ h ∈ H,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((((x * (m * h + b)).val) : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Super-polylogarithmic 4-AP existence from linear-derivative correlation on a dense `H ⊆ ZMod p`. -/
def H3 : Prop :=
  ∀ (c₂ : ℝ) (K₂ : ℕ), 0 < c₂ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
      ∀ S : Finset (ZMod p),
        let α : ℝ := (S.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
        (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (S.card : ℝ) →
        (∃ (H : Finset (ZMod p)) (m b : ZMod p),
          c₂ * α ^ K₂ * (p : ℝ) ≤ (H.card : ℝ) ∧
          c₂ * α ^ K₂ * (p : ℝ) ^ 3 ≤
            ∑ h ∈ H,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((((x * (m * h + b)).val) : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) →
        ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ S ∧ x + d ∈ S ∧ x + 2 * d ∈ S ∧ x + 3 * d ∈ S

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro hquad_ex hbsg hlin
  obtain ⟨c₁, K₁, hc₁, hquad⟩ := hquad_ex
  obtain ⟨c₂, K₂, hc₂, hcor_lin⟩ := hbsg c₁ K₁ hc₁
  obtain ⟨A, c, hA1, hc, hP⟩ := hlin c₂ K₂ hc₂
  refine ⟨A, c, hA1, hc, ?_⟩
  filter_upwards [hP] with p hp_ev hp_prime S α f hdense hspec
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα_pos : 0 < α := div_pos (lt_trans (mul_pos hp_pos (Real.exp_pos _)) hdense) hp_pos
  have hf_bd : ∀ x, |f x| ≤ 1 := balanced_abs_le_one S
  obtain ⟨ξ, hcorr⟩ := hspec
  have henergy := hquad p f α hf_bd hα_pos ξ hcorr
  exact hp_ev S hdense (hcor_lin p f α hf_bd hα_pos ⟨ξ, hcorr, henergy⟩)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2_H2_R3

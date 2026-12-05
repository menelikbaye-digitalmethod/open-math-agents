import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R2.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.

/-!
# Popular-derivative extraction + Gowers additive-quadruple energy reduction for 4-APs

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R2.H2` (super-polylogarithmic
4-AP existence in `ZMod p` from derivative-spectrum Fourier correlation) to:
1. `H1` (Gowers Cauchy-Schwarz additive-quadruple energy of the derivative spectrum): any
   1-bounded real function `f` on `ZMod p` with large derivative-spectrum correlation `ξ`
   admits at least `c₁ * α ^ K₁ * p ^ 3` additive quadruples `(h₁, h₂, h₃, h₄)` with
   `h₁ + h₂ = h₃ + h₄` and `ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄`.
2. `H2` (BSG + Freiman linearization on the popular-derivative set -> 4-AP): any dense
   subset `S ⊆ ZMod p` whose derivative spectrum `ξ` has both a dense popular-correlation
   subset `H_good ⊆ ZMod p` (`|H_good| ≥ p * (α^4/8)^8 / 2`, pointwise lower bound
   `p^2 * (α^4/8)^8 / 2` on `H_good`) and large additive-quadruple energy contains a 4-AP.

In `main`, we prove the unit-modulus bound `‖e(x / p)‖ = 1`, the pointwise Fourier bound
`‖(Δ_h f)^(ξ h)‖ ^ 2 ≤ p ^ 2`, and a Markov/pigeonhole extraction of the dense popular
derivative set `H_good`, combining it with `H1` and `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

open Filter Real Finset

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

/-- Super-polylogarithmic 4-AP existence from a dense popular-correlation set and additive energy. -/
def H2 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∀ S : Finset (ZMod p),
        let α : ℝ := (S.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
        (p : ℝ) * exp (-c * log (log (p : ℝ)) ^ A) < (S.card : ℝ) →
        (∃ (ξ : ZMod p → ZMod p) (H : Finset (ZMod p)),
          (p : ℝ) * (α ^ 4 / 8) ^ 8 / 2 ≤ (H.card : ℝ) ∧
          (∀ h ∈ H, (p : ℝ) ^ 2 * (α ^ 4 / 8) ^ 8 / 2 ≤
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
          c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
            ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
              q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)) →
        ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ S ∧ x + d ∈ S ∧ x + 2 * d ∈ S ∧ x + 3 * d ∈ S

lemma norm_exp_phase {p : ℕ} (t : ZMod p) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (t.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma deriv_fourier_sq_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) (h : ZMod p) :
    ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ≤
      (p : ℝ) ^ 2 := by
  have h1 : ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ≤ (p : ℝ) := by
    calc
      ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖
          ≤ ∑ x : ZMod p, ‖((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_phase, mul_one, abs_mul]
          calc |f x| * |f (x + h)| ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (p : ℝ) := by simp [ZMod.card]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma popular_deriv_extract {p : ℕ} [Fact p.Prime] (M : ZMod p → ℝ) (θ : ℝ)
    (hM_ub : ∀ h : ZMod p, M h ≤ (p : ℝ) ^ 2)
    (hsum : (p : ℝ) ^ 3 * θ ≤ ∑ h : ZMod p, M h) :
    ∃ H_good : Finset (ZMod p),
      (p : ℝ) * θ / 2 ≤ (H_good.card : ℝ) ∧
      ∀ h ∈ H_good, (p : ℝ) ^ 2 * θ / 2 ≤ M h := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let H_good : Finset (ZMod p) :=
    Finset.univ.filter (fun h => (p : ℝ) ^ 2 * θ / 2 ≤ M h)
  let H_bad : Finset (ZMod p) :=
    Finset.univ.filter (fun h => ¬ ((p : ℝ) ^ 2 * θ / 2 ≤ M h))
  have hsplit : ∑ h : ZMod p, M h = (∑ h ∈ H_good, M h) + ∑ h ∈ H_bad, M h := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun h => (p : ℝ) ^ 2 * θ / 2 ≤ M h) M).symm
  have hbad_le : ∑ h ∈ H_bad, M h ≤ (H_bad.card : ℝ) * ((p : ℝ) ^ 2 * θ / 2) := by
    calc ∑ h ∈ H_bad, M h ≤ ∑ _h ∈ H_bad, ((p : ℝ) ^ 2 * θ / 2) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hlt := (Finset.mem_filter.mp hh).2
          linarith
      _ = (H_bad.card : ℝ) * ((p : ℝ) ^ 2 * θ / 2) := by simp
  have hbad_card : (H_bad.card : ℝ) ≤ (p : ℝ) := by
    have hle : H_bad.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
    rw [Finset.card_univ, ZMod.card] at hle
    exact_mod_cast hle
  have hgood_le : ∑ h ∈ H_good, M h ≤ (H_good.card : ℝ) * (p : ℝ) ^ 2 := by
    calc ∑ h ∈ H_good, M h ≤ ∑ _h ∈ H_good, (p : ℝ) ^ 2 := Finset.sum_le_sum fun h _ => hM_ub h
      _ = (H_good.card : ℝ) * (p : ℝ) ^ 2 := by simp
  refine ⟨H_good, ?_, fun h hh => (Finset.mem_filter.mp hh).2⟩
  by_cases hθ : 0 ≤ θ
  · have hbad_bd : ∑ h ∈ H_bad, M h ≤ (p : ℝ) ^ 3 * θ / 2 := by
      have h1 : (H_bad.card : ℝ) * ((p : ℝ) ^ 2 * θ / 2) ≤ (p : ℝ) * ((p : ℝ) ^ 2 * θ / 2) :=
        mul_le_mul_of_nonneg_right hbad_card (by positivity)
      linarith
    have hgood_ge : (p : ℝ) ^ 3 * θ / 2 ≤ (H_good.card : ℝ) * (p : ℝ) ^ 2 := by linarith
    have hmul : (p : ℝ) ^ 2 * ((p : ℝ) * θ / 2) ≤ (p : ℝ) ^ 2 * (H_good.card : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hp_pos)
  · have hneg : (p : ℝ) * θ / 2 ≤ 0 := by nlinarith
    exact hneg.trans (Nat.cast_nonneg _)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2
  obtain ⟨c₁, K₁, hc₁, hquad⟩ := h1
  obtain ⟨A, c, hA, hc, hP⟩ := h2 c₁ K₁ hc₁
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hP] with p hp _ S
  dsimp only
  intro hS ⟨ξ, hcorr⟩
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  let α : ℝ := (S.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
  have hSpos : (0 : ℝ) < (S.card : ℝ) := lt_trans (mul_pos hp_pos (Real.exp_pos _)) hS
  have hα_pos : 0 < α := div_pos hSpos hp_pos
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hp_pos]
    have hle : S.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ S
    rw [Finset.card_univ, ZMod.card] at hle
    exact_mod_cast hle
  have hf_bd : ∀ x : ZMod p, |f x| ≤ 1 := by
    intro x
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have henergy := hquad p f α hf_bd hα_pos ξ hcorr
  let M : ZMod p → ℝ := fun h =>
    ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
  obtain ⟨H_good, hHcard, hHpt⟩ := popular_deriv_extract M ((α ^ 4 / 8) ^ 8)
    (fun h => deriv_fourier_sq_le f hf_bd ξ h) hcorr
  exact hp S hS ⟨ξ, H_good, hHcard, hHpt, henergy⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

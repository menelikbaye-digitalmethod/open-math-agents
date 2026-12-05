import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2
import Mathlib

/-!
# Gowers U^4 Generalized von Neumann, Parseval Spectrum, and Bilinear Additive Energy for k >= 5

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2.H2` (stretched-
exponential cyclic density bound for `k ≥ 5`) along the Gowers (2001) `U^4` harmonic pipeline:
- `H1`: Generalized von Neumann `U^4` non-uniformity of 5-AP-free subsets of `ZMod q` (`q ≥ 7` prime).
- `H2`: Fiberwise Gowers `U^4` Parseval derivative-spectrum extraction `ξ : ZMod q → ZMod q → ZMod q`.
- `H3`: Gowers (2001) fiberwise Cauchy-Schwarz and Parseval bilinear additive energy `∑ h₁, E(ξ h₁) ≥ q^4 η^4`.
- `H4`: Stretched-exponential cyclic density bound for `k = 5` from `(E, ξ, S_4, E_4)` together with `k ≥ 6`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R1

open Filter Real Finset

/-- Generalized von Neumann `U^4` non-uniformity of 5-AP-free subsets of `ZMod q` (`q ≥ 7` prime). -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 7 ≤ q → ∀ E : Finset (ZMod q),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (q : ℝ) →
    (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

/-- Fiberwise Gowers `U^4` Parseval derivative-spectrum extraction on `ZMod q`. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q → ZMod q,
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- Gowers (2001) fiberwise Cauchy-Schwarz and Parseval bilinear additive energy of `ξ`. -/
def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q → ZMod q) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (q : ℝ) ^ 4 * η ≤ ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    (q : ℝ) ^ 4 * η ^ 4 ≤
      ∑ h₁ : ZMod q,
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)

/-- Stretched-exponential cyclic bound for `k = 5` from `U^4` spectrum and energy, plus `k ≥ 6`. -/
def H4 : Prop :=
  (∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 5 / 10) ^ 16
      2 ≤ α ^ 4 * (p : ℝ) →
      (∃ ξ : ZMod p → ZMod p → ZMod p,
        (p : ℝ) ^ 4 * η ≤ ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
        (p : ℝ) ^ 4 * η ^ 4 ≤
          ∑ h₁ : ZMod p,
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.exp (c * Real.log (p : ℝ) ^ ε)) ∧
  (∀ k : ℕ, 6 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ p : ℕ, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.exp (c * Real.log (p : ℝ) ^ ε))

lemma balanced_abs_le_one (q : ℕ) [NeZero q] (E : Finset (ZMod q)) (x : ZMod q) :
    |(if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (q : ℝ)| ≤ 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hcard : (E.card : ℝ) ≤ (q : ℝ) := by
    have hle : E.card ≤ Fintype.card (ZMod q) := Finset.card_le_univ E
    rw [ZMod.card] at hle
    exact_mod_cast hle
  have hδ0 : 0 ≤ (E.card : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hδ1 : (E.card : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr hcard
  by_cases hx : x ∈ E
  · simp only [hx, ite_true]
    rw [abs_le]
    constructor <;> linarith
  · simp only [hx, ite_false, zero_sub, abs_neg, abs_of_nonneg hδ0]
    exact hδ1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2.H2 := by
  intro hVN hParseval hEnergy hCore k hk
  by_cases hk5 : k = 5
  · subst hk5
    obtain ⟨⟨C, c, ε, hC, hc, hε, hstep⟩, _⟩ := hCore
    let C' : ℝ := max C 16
    let c' : ℝ := min c (1 / 5)
    let ε' : ℝ := min ε (1 / 2)
    have hC' : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right C 16)
    have hc' : 0 < c' := lt_min hc (by norm_num)
    have hε' : 0 < ε' := lt_min hε (by norm_num)
    refine ⟨C', c', ε', hC', hc', hε', ?_⟩
    intro p hp E hfree
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hEcard_le : (E.card : ℝ) ≤ (p : ℝ) := by
      have hle : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
      rw [ZMod.card] at hle
      exact_mod_cast hle
    by_cases hp7 : 7 ≤ p
    · have hlog1 : 1 ≤ Real.log (p : ℝ) := by
        have hexp : Real.exp 1 < (p : ℝ) := by
          have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
          linarith [Real.exp_one_lt_d9]
        exact ((Real.lt_log_iff_exp_lt hppos).mpr hexp).le
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 5 / 10) ^ 16
      by_cases hth : 2 ≤ α ^ 4 * (p : ℝ)
      · have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
        have hη : 0 ≤ η := by positivity
        have hu4 := hVN p hp7 E hfree hth
        obtain ⟨ξ, hξ⟩ := hParseval p f hf
        have hS4 : (p : ℝ) ^ 4 * η ≤ ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
          have hmul : (p : ℝ) * ((p : ℝ) ^ 4 * η) ≤ (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
            calc (p : ℝ) * ((p : ℝ) ^ 4 * η) = (p : ℝ) ^ 5 * η := by ring
              _ ≤ _ := hu4
              _ ≤ _ := hξ
          exact le_of_mul_le_mul_left hmul hppos
        have hE := hEnergy p f ξ η hf hη hS4
        have hbound := hstep p hp7 E hfree hth ⟨ξ, hS4, hE⟩
        have hrpow_le : Real.log (p : ℝ) ^ ε' ≤ Real.log (p : ℝ) ^ ε :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (min_le_left ε (1 / 2))
        have hexp_le : Real.exp (c' * Real.log (p : ℝ) ^ ε') ≤ Real.exp (c * Real.log (p : ℝ) ^ ε) := by
          apply Real.exp_le_exp.mpr
          calc c' * Real.log (p : ℝ) ^ ε'
              ≤ c * Real.log (p : ℝ) ^ ε' := mul_le_mul_of_nonneg_right (min_le_left c (1 / 5)) (by positivity)
            _ ≤ c * Real.log (p : ℝ) ^ ε := mul_le_mul_of_nonneg_left hrpow_le hc.le
        calc (E.card : ℝ)
            ≤ C * (p : ℝ) / Real.exp (c * Real.log (p : ℝ) ^ ε) := hbound
          _ ≤ C' * (p : ℝ) / Real.exp (c * Real.log (p : ℝ) ^ ε) := by
              gcongr; exact le_max_left C 16
          _ ≤ C' * (p : ℝ) / Real.exp (c' * Real.log (p : ℝ) ^ ε') :=
              div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp_le
      · push_neg at hth
        have hE4 : (E.card : ℝ) ^ 4 ≤ 2 * (p : ℝ) ^ 3 := by
          have h1 : (E.card : ℝ) ^ 4 / (p : ℝ) ^ 3 = α ^ 4 * (p : ℝ) := by
            dsimp only [α]; field_simp [hppos.ne']
          have h2 : (E.card : ℝ) ^ 4 / (p : ℝ) ^ 3 ≤ 2 := by linarith
          exact (div_le_iff₀ (pow_pos hppos 3)).mp h2
        have hpow1 : Real.log (p : ℝ) ^ ε' ≤ Real.log (p : ℝ) := by
          have hle : ε' ≤ (1 : ℝ) := (min_le_right ε (1 / 2)).trans (by norm_num)
          simpa using Real.rpow_le_rpow_of_exponent_le hlog1 hle
        have hexp4 : Real.exp (c' * Real.log (p : ℝ) ^ ε') ^ 4 ≤ (p : ℝ) := by
          rw [← Real.exp_nat_mul]
          have harg : ((4 : ℕ) : ℝ) * (c' * Real.log (p : ℝ) ^ ε') ≤ Real.log (p : ℝ) := by
            have hc5 : c' ≤ 1 / 5 := min_le_right c (1 / 5)
            have hmul : c' * Real.log (p : ℝ) ^ ε' ≤ (1 / 5 : ℝ) * Real.log (p : ℝ) :=
              mul_le_mul hc5 hpow1 (by positivity) (by norm_num)
            push_cast; linarith
          calc Real.exp (((4 : ℕ) : ℝ) * (c' * Real.log (p : ℝ) ^ ε'))
              ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr harg
            _ = (p : ℝ) := Real.exp_log hppos
        have hprod4 : ((E.card : ℝ) * Real.exp (c' * Real.log (p : ℝ) ^ ε')) ^ 4 ≤ (C' * (p : ℝ)) ^ 4 := by
          have hC16 : (16 : ℝ) ≤ C' := le_max_right C 16
          calc ((E.card : ℝ) * Real.exp (c' * Real.log (p : ℝ) ^ ε')) ^ 4
              = (E.card : ℝ) ^ 4 * Real.exp (c' * Real.log (p : ℝ) ^ ε') ^ 4 := by ring
            _ ≤ (2 * (p : ℝ) ^ 3) * (p : ℝ) :=
                mul_le_mul hE4 hexp4 (by positivity) (by positivity)
            _ ≤ (16 * (p : ℝ)) ^ 4 := by nlinarith [pow_nonneg hppos.le 4]
            _ ≤ (C' * (p : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by nlinarith) 4
        have hprod : (E.card : ℝ) * Real.exp (c' * Real.log (p : ℝ) ^ ε') ≤ C' * (p : ℝ) :=
          le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hprod4
        exact (le_div_iff₀ (Real.exp_pos _)).mpr hprod
    · have hp6 : (p : ℝ) ≤ 6 := by exact_mod_cast (by omega : p ≤ 6)
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hlog5 : Real.log (p : ℝ) ≤ 5 := by linarith [Real.log_le_sub_one_of_pos hppos]
      have hrpow5 : Real.log (p : ℝ) ^ ε' ≤ 5 := by
        by_cases h1 : Real.log (p : ℝ) ≤ 1
        · have hle : Real.log (p : ℝ) ^ ε' ≤ (1 : ℝ) ^ ε' := Real.rpow_le_rpow hlog0 h1 hε'.le
          rw [Real.one_rpow] at hle
          exact hle.trans (by norm_num)
        · push_neg at h1
          have hle1 : ε' ≤ (1 : ℝ) := (min_le_right ε (1 / 2)).trans (by norm_num)
          have hpow := Real.rpow_le_rpow_of_exponent_le h1.le hle1
          simp only [Real.rpow_one] at hpow
          exact hpow.trans hlog5
      have hexp1 : Real.exp (c' * Real.log (p : ℝ) ^ ε') ≤ 16 := by
        have hc5 : c' ≤ 1 / 5 := min_le_right c (1 / 5)
        have harg : c' * Real.log (p : ℝ) ^ ε' ≤ 1 := by
          have hmul : c' * Real.log (p : ℝ) ^ ε' ≤ (1 / 5 : ℝ) * 5 :=
            mul_le_mul hc5 hrpow5 (by positivity) (by norm_num)
          linarith
        calc Real.exp (c' * Real.log (p : ℝ) ^ ε')
            ≤ Real.exp 1 := Real.exp_le_exp.mpr harg
          _ ≤ 16 := by linarith [Real.exp_one_lt_d9]
      have hC16 : (16 : ℝ) ≤ C' := le_max_right C 16
      have hprod : (E.card : ℝ) * Real.exp (c' * Real.log (p : ℝ) ^ ε') ≤ C' * (p : ℝ) := by
        calc (E.card : ℝ) * Real.exp (c' * Real.log (p : ℝ) ^ ε')
            ≤ (p : ℝ) * 16 := mul_le_mul hEcard_le hexp1 (Real.exp_pos _).le hppos.le
          _ ≤ C' * (p : ℝ) := by nlinarith
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hprod
  · exact hCore.2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R1

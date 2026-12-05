import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1
import Mathlib

/-!
# Derivative-Spectrum Extraction, Popular-Shift Set, and Additive Energy for k >= 4 in ZMod p

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1.H2` (prime-field
stretched-exponential saving for `k ≥ 4`) for `k = 4` into:
- `H1`: Combined Generalized von Neumann `U^3` + Parseval derivative-spectrum extraction directly
  from 4-AP-freeness in `ZMod q` (`q ≥ 5` prime).
- `H2`: Markov popular-shift extraction `H ⊆ ZMod q` with pointwise derivative Fourier bias.
- `H3`: Gowers (1998) Cauchy-Schwarz and Parseval additive-quadruple energy `E(ξ) ≥ q^3 η^4`.
- `H4`: `k = 4` stretched-exponential prime-field bound from `(E, ξ, H, E(ξ))` together with `k ≥ 5`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1_H2_R1

open Filter Real Finset

/-- Combined Generalized von Neumann `U^3` + Parseval derivative spectrum for 4-AP-free sets in `ZMod q`. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q → ∀ E : Finset (ZMod q),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (q : ℝ) →
    ∃ ξ : ZMod q → ZMod q,
      (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤ ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- Markov popular-shift extraction for large `U^3` derivative Fourier energy. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (q : ℝ) ^ 3 * η ≤ ∑ h : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    ∃ H : Finset (ZMod q),
      (q : ℝ) * η / 2 ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, (q : ℝ) ^ 2 * η / 2 ≤
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- Gowers (1998) Cauchy-Schwarz and Parseval additive-quadruple energy of `ξ`. -/
def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (q : ℝ) ^ 3 * η ≤ ∑ h : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    (q : ℝ) ^ 3 * η ^ 4 ≤
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)

/-- Prime-field stretched-exponential bound for `k = 4` from `(E, ξ, H, E(ξ))`, plus `k ≥ 5`. -/
def H4 : Prop :=
  (∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 4 / 8) ^ 8
      2 ≤ α ^ 3 * (p : ℝ) →
      (∃ (ξ : ZMod p → ZMod p) (H : Finset (ZMod p)),
        (p : ℝ) * η / 2 ≤ (H.card : ℝ) ∧
        (∀ h ∈ H, (p : ℝ) ^ 2 * η / 2 ≤
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
        (p : ℝ) ^ 3 * η ^ 4 ≤
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) ∧
  (∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ p : ℕ, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε))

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1.H2 := by
  intro hSpec hPop hEnergy hCore k hk
  by_cases hk4 : k = 4
  · subst hk4
    obtain ⟨⟨C, c, ε, hC, hc, hε, hstep⟩, _⟩ := hCore
    let C' : ℝ := max C 16
    let c' : ℝ := min c (1 / 4)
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
    have hexp_inv : ∀ a : ℝ, C' * (p : ℝ) * Real.exp (-a) = C' * (p : ℝ) / Real.exp a := fun a => by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [show -c' * Real.log (p : ℝ) ^ ε' = -(c' * Real.log (p : ℝ) ^ ε') by ring, hexp_inv]
    by_cases hp5 : 5 ≤ p
    · have hlog1 : 1 ≤ Real.log (p : ℝ) := by
        have hexp : Real.exp 1 < (p : ℝ) := by
          have h5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          linarith [Real.exp_one_lt_d9]
        exact ((Real.lt_log_iff_exp_lt hppos).mpr hexp).le
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 4 / 8) ^ 8
      by_cases hth : 2 ≤ α ^ 3 * (p : ℝ)
      · have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
        have hη : 0 ≤ η := by positivity
        obtain ⟨ξ, hS3⟩ := hSpec p hp5 E hfree hth
        obtain ⟨H, hHcard, hHpt⟩ := hPop p f ξ η hf hη hS3
        have hE := hEnergy p f ξ η hf hη hS3
        have hbound := hstep p hp5 E hfree hth ⟨ξ, H, hHcard, hHpt, hE⟩
        have hbound' : (E.card : ℝ) ≤ C * (p : ℝ) / Real.exp (c * Real.log (p : ℝ) ^ ε) := by
          rwa [show -c * Real.log (p : ℝ) ^ ε = -(c * Real.log (p : ℝ) ^ ε) by ring,
            Real.exp_neg, ← div_eq_mul_inv] at hbound
        have hrpow_le : Real.log (p : ℝ) ^ ε' ≤ Real.log (p : ℝ) ^ ε :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (min_le_left ε (1 / 2))
        have hexp_le : Real.exp (c' * Real.log (p : ℝ) ^ ε') ≤ Real.exp (c * Real.log (p : ℝ) ^ ε) := by
          apply Real.exp_le_exp.mpr
          calc c' * Real.log (p : ℝ) ^ ε'
              ≤ c * Real.log (p : ℝ) ^ ε' := mul_le_mul_of_nonneg_right (min_le_left c (1 / 4)) (by positivity)
            _ ≤ c * Real.log (p : ℝ) ^ ε := mul_le_mul_of_nonneg_left hrpow_le hc.le
        calc (E.card : ℝ)
            ≤ C * (p : ℝ) / Real.exp (c * Real.log (p : ℝ) ^ ε) := hbound'
          _ ≤ C' * (p : ℝ) / Real.exp (c * Real.log (p : ℝ) ^ ε) := by
              gcongr; exact le_max_left C 16
          _ ≤ C' * (p : ℝ) / Real.exp (c' * Real.log (p : ℝ) ^ ε') :=
              div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp_le
      · push_neg at hth
        have hE3 : (E.card : ℝ) ^ 3 ≤ 2 * (p : ℝ) ^ 2 := by
          have h1 : (E.card : ℝ) ^ 3 / (p : ℝ) ^ 2 = α ^ 3 * (p : ℝ) := by
            dsimp only [α]; field_simp [hppos.ne']
          have h2 : (E.card : ℝ) ^ 3 / (p : ℝ) ^ 2 ≤ 2 := by linarith
          exact (div_le_iff₀ (sq_pos_of_pos hppos)).mp h2
        have hpow1 : Real.log (p : ℝ) ^ ε' ≤ Real.log (p : ℝ) := by
          have hle : ε' ≤ (1 : ℝ) := (min_le_right ε (1 / 2)).trans (by norm_num)
          simpa using Real.rpow_le_rpow_of_exponent_le hlog1 hle
        have hexp3 : Real.exp (c' * Real.log (p : ℝ) ^ ε') ^ 3 ≤ (p : ℝ) := by
          rw [← Real.exp_nat_mul]
          have harg : ((3 : ℕ) : ℝ) * (c' * Real.log (p : ℝ) ^ ε') ≤ Real.log (p : ℝ) := by
            have hc4 : c' ≤ 1 / 4 := min_le_right c (1 / 4)
            have hmul : c' * Real.log (p : ℝ) ^ ε' ≤ (1 / 4 : ℝ) * Real.log (p : ℝ) :=
              mul_le_mul hc4 hpow1 (by positivity) (by norm_num)
            push_cast; linarith
          calc Real.exp (((3 : ℕ) : ℝ) * (c' * Real.log (p : ℝ) ^ ε'))
              ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr harg
            _ = (p : ℝ) := Real.exp_log hppos
        have hprod3 : ((E.card : ℝ) * Real.exp (c' * Real.log (p : ℝ) ^ ε')) ^ 3 ≤ (C' * (p : ℝ)) ^ 3 := by
          have hC16 : (16 : ℝ) ≤ C' := le_max_right C 16
          calc ((E.card : ℝ) * Real.exp (c' * Real.log (p : ℝ) ^ ε')) ^ 3
              = (E.card : ℝ) ^ 3 * Real.exp (c' * Real.log (p : ℝ) ^ ε') ^ 3 := by ring
            _ ≤ (2 * (p : ℝ) ^ 2) * (p : ℝ) :=
                mul_le_mul hE3 hexp3 (by positivity) (by positivity)
            _ ≤ (16 * (p : ℝ)) ^ 3 := by nlinarith [pow_nonneg hppos.le 3]
            _ ≤ (C' * (p : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by nlinarith) 3
        have hprod : (E.card : ℝ) * Real.exp (c' * Real.log (p : ℝ) ^ ε') ≤ C' * (p : ℝ) :=
          le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hprod3
        exact (le_div_iff₀ (Real.exp_pos _)).mpr hprod
    · have hp4 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hlog3 : Real.log (p : ℝ) ≤ 3 := by linarith [Real.log_le_sub_one_of_pos hppos]
      have hrpow3 : Real.log (p : ℝ) ^ ε' ≤ 3 := by
        by_cases h1 : Real.log (p : ℝ) ≤ 1
        · have hle : Real.log (p : ℝ) ^ ε' ≤ (1 : ℝ) ^ ε' := Real.rpow_le_rpow hlog0 h1 hε'.le
          rw [Real.one_rpow] at hle
          exact hle.trans (by norm_num)
        · push_neg at h1
          have hle1 : ε' ≤ (1 : ℝ) := (min_le_right ε (1 / 2)).trans (by norm_num)
          have hpow := Real.rpow_le_rpow_of_exponent_le h1.le hle1
          simp only [Real.rpow_one] at hpow
          exact hpow.trans hlog3
      have hexp1 : Real.exp (c' * Real.log (p : ℝ) ^ ε') ≤ 16 := by
        have hc4 : c' ≤ 1 / 4 := min_le_right c (1 / 4)
        have harg : c' * Real.log (p : ℝ) ^ ε' ≤ 1 := by
          have hmul : c' * Real.log (p : ℝ) ^ ε' ≤ (1 / 4 : ℝ) * 3 :=
            mul_le_mul hc4 hrpow3 (by positivity) (by norm_num)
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

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1_H2_R1

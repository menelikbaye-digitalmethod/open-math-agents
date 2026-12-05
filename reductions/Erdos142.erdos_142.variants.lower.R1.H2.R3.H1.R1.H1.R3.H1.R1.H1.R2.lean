import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1
import Mathlib

/-!
# Extremal Maximizer, Bertrand Embedding, and Gowers U^3 Pipeline for r 4 N

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1.H1`
(`r 4 N ≤ C * N * exp (-c * (log N)^ε)`) into four classical additive-combinatorics stages:
- `H1`: Extremal 4-AP-free maximizer attainment and Bertrand prime wraparound-free embedding into `ZMod p`.
- `H2`: Generalized von Neumann `U^3` non-uniformity of 4-AP-free subsets of `ZMod p` (`p ≥ 5` prime).
- `H3`: Combined Gowers (1998) `U^3` Parseval derivative-spectrum extraction and additive-quadruple energy.
- `H4`: Gowers `U^3` inverse theorem to stretched-exponential `r 4 N` bound from `(p, E, ξ, S_3, E_3)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R2

open Filter Real Finset Erdos142

/-- Extremal maximizer of `r 4 N` embedded wraparound-free into `ZMod p` via Bertrand's postulate. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      ∃ E : Finset (ZMod p), E.card = r 4 N ∧
        ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

/-- Generalized von Neumann `U^3` non-uniformity of 4-AP-free subsets of `ZMod q` (`q ≥ 5` prime). -/
def H2 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q → ∀ E : Finset (ZMod q),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (q : ℝ) →
    (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

/-- Combined Gowers (1998) `U^3` Parseval spectrum and additive-quadruple energy inequality. -/
def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q,
      (∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) ≤
      (q : ℝ) * ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
      (∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ^ 4 ≤
      (q : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)

/-- Stretched-exponential `r 4 N` bound from Bertrand prime embedding, `U^3` spectrum, and energy. -/
def H4 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 5 ≤ N →
    (∃ (p : ℕ) (_ : Fact p.Prime) (E : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
      2 * N < p ∧ p ≤ 4 * N ∧ E.card = r 4 N ∧
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) ∧
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 4 / 8) ^ 8
      2 ≤ α ^ 3 * (p : ℝ) ∧
      (p : ℝ) ^ 3 * η ≤ ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
      (p : ℝ) ^ 3 * η ^ 4 ≤
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
    (r 4 N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1.H1 := by
  intro hEmbed hVN hGowers hCore
  obtain ⟨C, c, ε, hC, hc, hε, hstep⟩ := hCore
  let C' : ℝ := max C 64
  let c' : ℝ := min c (1 / 4)
  let ε' : ℝ := min ε (1 / 2)
  have hC' : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right C 64)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  refine ⟨C', c', ε', hC', hc', hε', ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hexp_inv : ∀ a : ℝ, C' * (N : ℝ) * Real.exp (-a) = C' * (N : ℝ) / Real.exp a := fun a => by
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [show -c' * Real.log (N : ℝ) ^ ε' = -(c' * Real.log (N : ℝ) ^ ε') by ring, hexp_inv]
  obtain ⟨p, hp, hp2N, hp4N, E, hEcard, hEfree⟩ := hEmbed N hN
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  by_cases hN5 : 5 ≤ N
  · have hlog1 : 1 ≤ Real.log (N : ℝ) := by
      have hexp : Real.exp 1 < (N : ℝ) := by
        have h5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
        linarith [Real.exp_one_lt_d9]
      exact ((Real.lt_log_iff_exp_lt hNpos).mpr hexp).le
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let η : ℝ := (α ^ 4 / 8) ^ 8
    by_cases hth : 2 ≤ α ^ 3 * (p : ℝ)
    · have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
      have hu3 := hVN p (by omega) E hEfree hth
      obtain ⟨ξ, hPar, hEn⟩ := hGowers p f hf
      have hS3 : (p : ℝ) ^ 3 * η ≤ ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
        have hmul : (p : ℝ) * ((p : ℝ) ^ 3 * η) ≤ (p : ℝ) * ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
          calc (p : ℝ) * ((p : ℝ) ^ 3 * η) = (p : ℝ) ^ 4 * η := by ring
            _ ≤ _ := hu3
            _ ≤ _ := hPar
        exact le_of_mul_le_mul_left hmul hppos
      have hE3 : (p : ℝ) ^ 3 * η ^ 4 ≤
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
        have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hppos.le
        have hη : 0 ≤ η := pow_nonneg (div_nonneg (pow_nonneg hα0 4) (by norm_num)) 8
        have hmul : (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) ≤ (p : ℝ) ^ 9 *
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
          calc (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) = ((p : ℝ) ^ 3 * η) ^ 4 := by ring
            _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hppos.le 3) hη) hS3 4
            _ ≤ _ := hEn
        exact le_of_mul_le_mul_left hmul (pow_pos hppos 9)
      have hbound := hstep N hN5 ⟨p, ⟨hp⟩, E, ξ, hp2N, hp4N, hEcard, hEfree, hth, hS3, hE3⟩
      have hbound' : (r 4 N : ℝ) ≤ C * (N : ℝ) / Real.exp (c * Real.log (N : ℝ) ^ ε) := by
        rwa [show -c * Real.log (N : ℝ) ^ ε = -(c * Real.log (N : ℝ) ^ ε) by ring,
          Real.exp_neg, ← div_eq_mul_inv] at hbound
      have hrpow_le : Real.log (N : ℝ) ^ ε' ≤ Real.log (N : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (min_le_left ε (1 / 2))
      have hexp_le : Real.exp (c' * Real.log (N : ℝ) ^ ε') ≤ Real.exp (c * Real.log (N : ℝ) ^ ε) := by
        apply Real.exp_le_exp.mpr
        calc c' * Real.log (N : ℝ) ^ ε'
            ≤ c * Real.log (N : ℝ) ^ ε' := mul_le_mul_of_nonneg_right (min_le_left c (1 / 4)) (by positivity)
          _ ≤ c * Real.log (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hrpow_le hc.le
      calc (r 4 N : ℝ)
          ≤ C * (N : ℝ) / Real.exp (c * Real.log (N : ℝ) ^ ε) := hbound'
        _ ≤ C' * (N : ℝ) / Real.exp (c * Real.log (N : ℝ) ^ ε) := by
            gcongr; exact le_max_left C 64
        _ ≤ C' * (N : ℝ) / Real.exp (c' * Real.log (N : ℝ) ^ ε') :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp_le
    · push Not at hth
      have hr3 : (r 4 N : ℝ) ^ 3 ≤ 32 * (N : ℝ) ^ 2 := by
        have h1 : (E.card : ℝ) ^ 3 / (p : ℝ) ^ 2 = α ^ 3 * (p : ℝ) := by
          dsimp only [α]; field_simp [hppos.ne']
        have h2 : (E.card : ℝ) ^ 3 ≤ 2 * (p : ℝ) ^ 2 := (div_le_iff₀ (sq_pos_of_pos hppos)).mp (by linarith)
        have hEq : (E.card : ℝ) = (r 4 N : ℝ) := by exact_mod_cast hEcard
        have hp4R : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hp4N
        have hp2 : (p : ℝ) ^ 2 ≤ (4 * (N : ℝ)) ^ 2 := pow_le_pow_left₀ hppos.le hp4R 2
        rw [hEq] at h2
        linarith [show 2 * (4 * (N : ℝ)) ^ 2 = 32 * (N : ℝ) ^ 2 by ring]
      have hpow1 : Real.log (N : ℝ) ^ ε' ≤ Real.log (N : ℝ) := by
        have hle : ε' ≤ (1 : ℝ) := (min_le_right ε (1 / 2)).trans (by norm_num)
        simpa using Real.rpow_le_rpow_of_exponent_le hlog1 hle
      have hexp3 : Real.exp (c' * Real.log (N : ℝ) ^ ε') ^ 3 ≤ (N : ℝ) := by
        rw [← Real.exp_nat_mul]
        have harg : ((3 : ℕ) : ℝ) * (c' * Real.log (N : ℝ) ^ ε') ≤ Real.log (N : ℝ) := by
          have hc4 : c' ≤ 1 / 4 := min_le_right c (1 / 4)
          have hmul : c' * Real.log (N : ℝ) ^ ε' ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul hc4 hpow1 (by positivity) (by norm_num)
          push_cast; linarith
        calc Real.exp (((3 : ℕ) : ℝ) * (c' * Real.log (N : ℝ) ^ ε'))
            ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr harg
          _ = (N : ℝ) := Real.exp_log hNpos
      have hprod3 : ((r 4 N : ℝ) * Real.exp (c' * Real.log (N : ℝ) ^ ε')) ^ 3 ≤ (C' * (N : ℝ)) ^ 3 := by
        have hC64 : (64 : ℝ) ≤ C' := le_max_right C 64
        calc ((r 4 N : ℝ) * Real.exp (c' * Real.log (N : ℝ) ^ ε')) ^ 3
            = (r 4 N : ℝ) ^ 3 * Real.exp (c' * Real.log (N : ℝ) ^ ε') ^ 3 := by ring
          _ ≤ (32 * (N : ℝ) ^ 2) * (N : ℝ) := mul_le_mul hr3 hexp3 (by positivity) (by positivity)
          _ ≤ (64 * (N : ℝ)) ^ 3 := by nlinarith [pow_nonneg hNpos.le 3]
          _ ≤ (C' * (N : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by nlinarith) 3
      have hprod : (r 4 N : ℝ) * Real.exp (c' * Real.log (N : ℝ) ^ ε') ≤ C' * (N : ℝ) :=
        le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hprod3
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hprod
  · have hN4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hlog3 : Real.log (N : ℝ) ≤ 3 := by linarith [Real.log_le_sub_one_of_pos hNpos]
    have hrpow3 : Real.log (N : ℝ) ^ ε' ≤ 3 := by
      by_cases h1 : Real.log (N : ℝ) ≤ 1
      · have hle : Real.log (N : ℝ) ^ ε' ≤ (1 : ℝ) ^ ε' := Real.rpow_le_rpow hlog0 h1 hε'.le
        rw [Real.one_rpow] at hle
        exact hle.trans (by norm_num)
      · push Not at h1
        have hle1 : ε' ≤ (1 : ℝ) := (min_le_right ε (1 / 2)).trans (by norm_num)
        have hpow := Real.rpow_le_rpow_of_exponent_le h1.le hle1
        simp only [Real.rpow_one] at hpow
        exact hpow.trans hlog3
    have hexp1 : Real.exp (c' * Real.log (N : ℝ) ^ ε') ≤ 16 := by
      have hc4 : c' ≤ 1 / 4 := min_le_right c (1 / 4)
      have harg : c' * Real.log (N : ℝ) ^ ε' ≤ 1 := by
        have hmul : c' * Real.log (N : ℝ) ^ ε' ≤ (1 / 4 : ℝ) * 3 :=
          mul_le_mul hc4 hrpow3 (by positivity) (by norm_num)
        linarith
      calc Real.exp (c' * Real.log (N : ℝ) ^ ε')
          ≤ Real.exp 1 := Real.exp_le_exp.mpr harg
        _ ≤ 16 := by linarith [Real.exp_one_lt_d9]
    have hr_le_p : (r 4 N : ℝ) ≤ 4 * (N : ℝ) := by
      have h1 : E.card ≤ p := by
        have hle : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
        rwa [ZMod.card] at hle
      have h2 : r 4 N ≤ 4 * N := by omega
      exact_mod_cast h2
    have hC64 : (64 : ℝ) ≤ C' := le_max_right C 64
    have hprod : (r 4 N : ℝ) * Real.exp (c' * Real.log (N : ℝ) ^ ε') ≤ C' * (N : ℝ) := by
      calc (r 4 N : ℝ) * Real.exp (c' * Real.log (N : ℝ) ^ ε')
          ≤ (4 * (N : ℝ)) * 16 := mul_le_mul hr_le_p hexp1 (Real.exp_pos _).le (by positivity)
        _ ≤ C' * (N : ℝ) := by nlinarith
    exact (le_div_iff₀ (Real.exp_pos _)).mpr hprod

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R2

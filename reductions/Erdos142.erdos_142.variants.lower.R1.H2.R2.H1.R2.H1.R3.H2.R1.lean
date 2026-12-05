import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3
import Mathlib

/-!
# Gowers U^3 derivative spectrum, popular-shift extraction, and additive energy for k = 4

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3.H2` (`U^3` non-uniformity
to polynomial-gain density increment for `k = 4`) along the classical Gowers (1998) pipeline:
- `H1`: Gowers `U^3` Parseval derivative-spectrum extraction `ξ : ZMod q → ZMod q`.
- `H2`: Markov popular-shift extraction `H ⊆ ZMod q` with pointwise derivative Fourier bias.
- `H3`: Gowers (1998) two-fold Cauchy-Schwarz and Parseval additive-quadruple energy lower bound
  `q ^ 3 * η ^ 4 ≤ E(ξ)`.
- `H4`: Balog-Szemerédi-Gowers + Freiman + symmetry argument from `(ξ, H, E(ξ))` to the
  polynomial-gain density increment.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3_H2_R1

open Filter Real Finset

/-- Gowers `U^3` Parseval derivative-spectrum extraction on `ZMod q`. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q,
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (q : ℝ) * ∑ h₁ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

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

/-- Gowers `U^3` inverse theorem and polynomial-gain density increment from `(ξ, H, E(ξ))`. -/
def H4 : Prop :=
  ∃ (α ν c L K₀ T₀ R₀ : ℝ), 0 ≤ α ∧ α < ν ∧ ν < 1 ∧ 0 < c ∧ 0 < L ∧ 0 < K₀ ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      T₀ < p → K₀ * p ^ (1 - (ν - α) / 2) + R₀ ≤ Real.log (Real.log (N : ℝ)) →
      (∃ (q : ℕ) (_ : Fact q.Prime) (ξ : ZMod q → ZMod q) (H : Finset (ZMod q)),
        2 * N < q ∧ q ≤ 4 * N ∧
        let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
        let δ : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
        let η : ℝ := (δ ^ 4 / 8) ^ 8
        (q : ℝ) * η / 2 ≤ (H.card : ℝ) ∧
        (∀ h ∈ H, (q : ℝ) ^ 2 * η / 2 ≤
          ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
        (q : ℝ) ^ 3 * η ^ 4 ≤
          ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
        let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
        let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
        0 < U.card ∧ u + c * p ^ ν ≤ p ∧
          Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤ L * p ^ α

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3.H2 := by
  intro hParseval hPop hEnergy hCore
  obtain ⟨α, ν, c, L, K₀, T₀, R₀, hα0, hαν, hν1, hc, hL, hK₀, hstep⟩ := hCore
  refine ⟨α, ν, c, L, K₀, T₀, R₀, hα0, hαν, hν1, hc, hL, hK₀, ?_⟩
  intro N S hN hS hSpos p hT hbudget hU3
  refine hstep N S hN hS hSpos hT hbudget ?_
  obtain ⟨q, hqPrime, hq1, hq2, hu3⟩ := hU3
  haveI : Fact q.Prime := hqPrime
  haveI : NeZero q := ⟨hqPrime.out.ne_zero⟩
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  let δ : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
  let η : ℝ := (δ ^ 4 / 8) ^ 8
  have hf : ∀ x : ZMod q, |f x| ≤ 1 := fun x => balanced_abs_le_one q E x
  have hη : 0 ≤ η := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqPrime.out.pos
  obtain ⟨ξ, hξ⟩ := hParseval q f hf
  have hS3 : (q : ℝ) ^ 3 * η ≤ ∑ h : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    have hmul : (q : ℝ) * ((q : ℝ) ^ 3 * η) ≤ (q : ℝ) * ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
      calc (q : ℝ) * ((q : ℝ) ^ 3 * η) = (q : ℝ) ^ 4 * η := by ring
        _ ≤ ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
              f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
              f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := hu3
        _ ≤ (q : ℝ) * ∑ h₁ : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h₁) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := hξ
    exact le_of_mul_le_mul_left hmul hqpos
  obtain ⟨H, hHcard, hHpt⟩ := hPop q f ξ η hf hη hS3
  have hE := hEnergy q f ξ η hf hη hS3
  exact ⟨q, hqPrime, ξ, H, hq1, hq2, hHcard, hHpt, hE⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3_H2_R1

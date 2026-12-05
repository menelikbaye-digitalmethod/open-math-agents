import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2
import Mathlib

/-!
# Popular-shift extraction and Gowers additive-quadruple energy for 4-APs in ZMod q

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2.H2` (derivative Fourier
spectrum `ξ : ZMod q → ZMod q` to 4-AP existence in `ZMod q`) into:
- `H1`: Markov popular-shift extraction `H ⊆ ZMod q` with pointwise derivative Fourier bias.
- `H2`: Gowers (1998) two-fold Cauchy-Schwarz and Parseval additive-quadruple energy `E(ξ) ≥ q^3 η^4`.
- `H3`: Balog-Szemerédi-Gowers + Freiman + Gowers `U^3` inverse theorem to 4-AP existence from `(ξ, H, E(ξ))`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H2_R1

open Filter Real Finset

/-- Markov popular-shift extraction for large `U^3` derivative Fourier energy. -/
def H1 : Prop :=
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
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (q : ℝ) ^ 3 * η ≤ ∑ h : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    (q : ℝ) ^ 3 * η ^ 4 ≤
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)

/-- Gowers `U^3` inverse theorem and 4-AP extraction in `ZMod q` from `(ξ, H, E(ξ))`. -/
def H3 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 4 / 8) ^ 8
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ (ξ : ZMod q → ZMod q) (H : Finset (ZMod q)),
        (q : ℝ) * η / 2 ≤ (H.card : ℝ) ∧
        (∀ h ∈ H, (q : ℝ) ^ 2 * η / 2 ≤
          ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
        (q : ℝ) ^ 3 * η ^ 4 ≤
          ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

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

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2.H2 := by
  intro hPop hEnergy hCore
  obtain ⟨A, c, hA, hc, hEv⟩ := hCore
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hEv] with q hq hPrime E α f hcard hspec
  haveI : NeZero q := ⟨hPrime.out.ne_zero⟩
  refine hq E hcard ?_
  obtain ⟨ξ, hS⟩ := hspec
  let η : ℝ := (α ^ 4 / 8) ^ 8
  have hf : ∀ x : ZMod q, |f x| ≤ 1 := fun x => balanced_abs_le_one q E x
  have hη : 0 ≤ η := by positivity
  obtain ⟨H, hHcard, hHpt⟩ := hPop q f ξ η hf hη hS
  have hE := hEnergy q f ξ η hf hη hS
  exact ⟨ξ, H, hHcard, hHpt, hE⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H2_R1

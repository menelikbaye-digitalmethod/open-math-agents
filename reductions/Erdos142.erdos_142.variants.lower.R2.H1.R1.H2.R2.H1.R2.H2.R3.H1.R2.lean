import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3
import Mathlib

/-!
# Bertrand Embedding and Unconditional Gowers U^3 Spectral Energy for High-Density 4-AP-Free Charts

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3.H1` (high-density
large-sumset 4-AP-free coloring chart with `N^2 ≤ 4 * |A|^3`) via:
- `H1`: Bertrand prime wraparound-free cyclic embedding of 4-AP-free `A ⊆ Icc 1 N` into `ZMod p`.
- `H2`: Combined unconditional Generalized von Neumann `U^3` + Parseval derivative-spectrum bound.
- `H3`: Unconditional Gowers (1998) `U^3` additive-quadruple energy inequality `S_3(ξ)^4 ≤ p^9 E(ξ)`.
- `H4`: High-density coloring chart construction from `(p, ξ, S_3(ξ), E(ξ))`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R2

open Filter Real Finset

/-- Bertrand prime wraparound-free cyclic embedding of 4-AP-free `A ⊆ Icc 1 N` into `ZMod p`. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p))

/-- Combined unconditional Generalized von Neumann `U^3` and Parseval spectrum on `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ∃ ξ : ZMod p → ZMod p,
      ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤
        (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Unconditional Gowers (1998) `U^3` Cauchy-Schwarz and Parseval additive-quadruple energy bound. -/
def H3 : Prop :=
  ∀ (p : ℕ) [NeZero p] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p), (∀ x, |f x| ≤ 1) →
    (∑ h : ZMod p,
      ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ^ 4 ≤
    (p : ℝ) ^ 9 *
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)

/-- High-density 4-AP-free coloring chart from Bertrand embedding and `U^3` spectral energy. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (∃ (p : ℕ) (_ : Fact p.Prime) (ξ : ZMod p → ZMod p),
      2 * N < p ∧ p ≤ 4 * N ∧
      let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let Spec : ℝ := ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
      E.card = A.card ∧
      ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * Spec ∧
      Spec ^ 4 ≤ (p : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ K * N * B.card ^ 3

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3.H1 := by
  intro hEmbed hSpec hEnergy hCore
  obtain ⟨K, hstep⟩ := hCore
  refine ⟨K, ?_⟩
  intro N A hNpos hA hfree hreg hA3 hT3 hsum hdense
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hN1 : N = 1 := by omega
    subst hN1
    have hcard1 : A.card ≤ 1 := by
      have := Finset.card_le_card hA
      simpa using this
    have : A.card ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left hcard1 3
    omega
  obtain ⟨p, hp, hp2N, hp4N, hEcard, hEfree⟩ := hEmbed N hN2 A hA hfree
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
  obtain ⟨ξ, hcomb⟩ := hSpec p (by omega) E hEfree
  have hEn := hEnergy p f ξ hf
  exact hstep N A hN2 hA hfree hreg hA3 hT3 hsum hdense ⟨p, ⟨hp⟩, ξ, hp2N, hp4N, hEcard, hcomb, hEn⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R2

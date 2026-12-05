import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1
import Mathlib

/-!
# Bertrand Prime Embedding, Generalized von Neumann U^4, and Bilinear Energy for 5-APs in range N

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1.H1` (5-AP-free
stretched-exponential bound on `Finset.range N`) into four distinct additive-combinatorics stages:
- `H1`: Bertrand prime wraparound-free cyclic embedding of 5-AP-free subsets of `Finset.range N`
  into `ZMod p` (`2 * N < p ≤ 4 * N`).
- `H2`: Generalized von Neumann `U^4` non-uniformity of 5-AP-free subsets of `ZMod p` (`p ≥ 7` prime).
- `H3`: Combined Gowers (2001) `U^4` Parseval derivative-spectrum extraction and bilinear additive
  energy inequality on `ZMod p`.
- `H4`: Gowers `U^4` inverse theorem and stretched-exponential 5-AP bound from `(p, ξ, S_4, E_4)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R1

open Filter Real Finset

/-- Bertrand prime wraparound-free embedding of 5-AP-free subsets of `Finset.range N` into `ZMod p`. -/
def H1 : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 5 → a + i * d ∈ A) →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 →
        a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p))

/-- Generalized von Neumann `U^4` non-uniformity of 5-AP-free subsets of `ZMod q` (`q ≥ 7` prime). -/
def H2 : Prop :=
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

/-- Combined Gowers (2001) `U^4` Parseval spectrum and bilinear additive energy inequality. -/
def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q → ZMod q,
      (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) ≤
      (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
      (∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ^ 4 ≤
      (q : ℝ) ^ 12 *
        ∑ h₁ : ZMod q,
          ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)

/-- Gowers `U^4` inverse theorem for 5-AP-free sets in `range N` from `(p, ξ, S_4, E_4)`. -/
def H4 : Prop :=
  ∃ N₀ : ℕ, ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 5 → a + i * d ∈ A) →
      (∃ (p : ℕ) (_ : Fact p.Prime) (ξ : ZMod p → ZMod p → ZMod p),
        2 * N < p ∧ p ≤ 4 * N ∧
        let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
        let α : ℝ := (E.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        let η : ℝ := (α ^ 5 / 10) ^ 16
        E.card = A.card ∧ 2 ≤ α ^ 4 * (p : ℝ) ∧
        (p : ℝ) ^ 4 * η ≤ ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
        (p : ℝ) ^ 4 * η ^ 4 ≤
          ∑ h₁ : ZMod p,
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) →
      (A.card : ℝ) * exp (c * log (N : ℝ) ^ ε) ≤ (N : ℝ)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1.H1 := by
  intro hEmbed hVN hGowers hCore
  obtain ⟨N₀, c, ε, hc, hε, hstep⟩ := hCore
  let N₀' : ℕ := max N₀ 20000
  let c' : ℝ := min c (1 / 8)
  let ε' : ℝ := min ε (1 / 2)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  refine ⟨N₀', c', ε', hc', hε', ?_⟩
  intro N hN A hA hfree
  have hN0 : N₀ ≤ N := (le_max_left N₀ 20000).trans hN
  have hN20 : 20000 ≤ N := (le_max_right N₀ 20000).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp 1 < (N : ℝ) := by
      have h20 : (20000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
      linarith [Real.exp_one_lt_d9]
    exact ((Real.lt_log_iff_exp_lt hNpos).mpr hexp).le
  obtain ⟨p, hp, hp2N, hp4N, hEcard, hEfree⟩ := hEmbed N (by omega) A hA hfree
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  let η : ℝ := (α ^ 5 / 10) ^ 16
  by_cases hth : 2 ≤ α ^ 4 * (p : ℝ)
  · have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
    have hu4 := hVN p (by omega) E hEfree hth
    obtain ⟨ξ, hPar, hEn⟩ := hGowers p f hf
    have hS4 : (p : ℝ) ^ 4 * η ≤ ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
      have hmul : (p : ℝ) * ((p : ℝ) ^ 4 * η) ≤ (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
        calc (p : ℝ) * ((p : ℝ) ^ 4 * η) = (p : ℝ) ^ 5 * η := by ring
          _ ≤ _ := hu4
          _ ≤ _ := hPar
      exact le_of_mul_le_mul_left hmul hppos
    have hE4 : (p : ℝ) ^ 4 * η ^ 4 ≤ ∑ h₁ : ZMod p,
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ) := by
      have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hppos.le
      have hη : 0 ≤ η := pow_nonneg (div_nonneg (pow_nonneg hα0 5) (by norm_num)) 16
      have hmul : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * η ^ 4) ≤ (p : ℝ) ^ 12 * ∑ h₁ : ZMod p,
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ) := by
        calc (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * η ^ 4) = ((p : ℝ) ^ 4 * η) ^ 4 := by ring
          _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hppos.le 4) hη) hS4 4
          _ ≤ _ := hEn
      exact le_of_mul_le_mul_left hmul (pow_pos hppos 12)
    have hbound := hstep N hN0 A hA hfree ⟨p, ⟨hp⟩, ξ, hp2N, hp4N, hEcard, hth, hS4, hE4⟩
    have hrpow_le : Real.log (N : ℝ) ^ ε' ≤ Real.log (N : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (min_le_left ε (1 / 2))
    have hexp_le : Real.exp (c' * Real.log (N : ℝ) ^ ε') ≤ Real.exp (c * Real.log (N : ℝ) ^ ε) := by
      apply Real.exp_le_exp.mpr
      calc c' * Real.log (N : ℝ) ^ ε'
          ≤ c * Real.log (N : ℝ) ^ ε' := mul_le_mul_of_nonneg_right (min_le_left c (1 / 8)) (by positivity)
        _ ≤ c * Real.log (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hrpow_le hc.le
    calc (A.card : ℝ) * Real.exp (c' * Real.log (N : ℝ) ^ ε')
        ≤ (A.card : ℝ) * Real.exp (c * Real.log (N : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
      _ ≤ (N : ℝ) := hbound
  · push Not at hth
    have hA4 : (A.card : ℝ) ^ 4 ≤ 128 * (N : ℝ) ^ 3 := by
      have h1 : (E.card : ℝ) ^ 4 / (p : ℝ) ^ 3 = α ^ 4 * (p : ℝ) := by
        dsimp only [α]; field_simp [hppos.ne']
      have h2 : (E.card : ℝ) ^ 4 ≤ 2 * (p : ℝ) ^ 3 :=
        (div_le_iff₀ (pow_pos hppos 3)).mp (by linarith)
      have hp4R : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hp4N
      have hEeq : (E.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hEcard
      rw [hEeq] at h2
      have h3 : (p : ℝ) ^ 3 ≤ (4 * (N : ℝ)) ^ 3 := pow_le_pow_left₀ hppos.le hp4R 3
      linarith [show 2 * (4 * (N : ℝ)) ^ 3 = 128 * (N : ℝ) ^ 3 by ring]
    have hpow1 : Real.log (N : ℝ) ^ ε' ≤ Real.log (N : ℝ) := by
      have hle : ε' ≤ (1 : ℝ) := (min_le_right ε (1 / 2)).trans (by norm_num)
      simpa using Real.rpow_le_rpow_of_exponent_le hlog1 hle
    have hexp8 : Real.exp (c' * Real.log (N : ℝ) ^ ε') ^ 8 ≤ (N : ℝ) := by
      rw [← Real.exp_nat_mul]
      have harg : ((8 : ℕ) : ℝ) * (c' * Real.log (N : ℝ) ^ ε') ≤ Real.log (N : ℝ) := by
        have hc8 : c' ≤ 1 / 8 := min_le_right c (1 / 8)
        have hmul : c' * Real.log (N : ℝ) ^ ε' ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul hc8 hpow1 (by positivity) (by norm_num)
        push_cast; linarith
      calc Real.exp (((8 : ℕ) : ℝ) * (c' * Real.log (N : ℝ) ^ ε'))
          ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (N : ℝ) := Real.exp_log hNpos
    have hprod8 : ((A.card : ℝ) * Real.exp (c' * Real.log (N : ℝ) ^ ε')) ^ 8 ≤ (N : ℝ) ^ 8 := by
      have hA8 : (A.card : ℝ) ^ 8 ≤ 16384 * (N : ℝ) ^ 6 := by
        have hsq := pow_le_pow_left₀ (by positivity) hA4 2
        calc (A.card : ℝ) ^ 8 = ((A.card : ℝ) ^ 4) ^ 2 := by ring
          _ ≤ (128 * (N : ℝ) ^ 3) ^ 2 := hsq
          _ = 16384 * (N : ℝ) ^ 6 := by ring
      have hN16 : (16384 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 16384 ≤ N)
      calc ((A.card : ℝ) * Real.exp (c' * Real.log (N : ℝ) ^ ε')) ^ 8
          = (A.card : ℝ) ^ 8 * Real.exp (c' * Real.log (N : ℝ) ^ ε') ^ 8 := by ring
        _ ≤ (16384 * (N : ℝ) ^ 6) * (N : ℝ) := mul_le_mul hA8 hexp8 (by positivity) (by positivity)
        _ = 16384 * (N : ℝ) ^ 7 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ 7 := mul_le_mul_of_nonneg_right hN16 (pow_nonneg hNpos.le 7)
        _ = (N : ℝ) ^ 8 := by ring
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hNpos.le hprod8

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R1

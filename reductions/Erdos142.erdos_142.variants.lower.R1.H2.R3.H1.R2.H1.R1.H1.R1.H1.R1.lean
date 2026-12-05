import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
# Bertrand Embedding, Generalized von Neumann U^3, and Additive Energy for 4-AP Density Increment

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1.H1` (multiplicative
density increment for 4-AP-free subsets `A ⊆ Icc 1 N`) into:
- `H1`: Bertrand prime wraparound-free cyclic embedding of 4-AP-free `A ⊆ Icc 1 N` into `ZMod p`.
- `H2`: Generalized von Neumann `U^3` non-uniformity of 4-AP-free subsets of `ZMod p` (`p ≥ 5` prime).
- `H3`: Combined Gowers (1998) `U^3` Parseval derivative-spectrum extraction and additive-quadruple energy.
- `H4`: Density increment from `(p, ξ, S_3(ξ), E(ξ))` whenever `N > C₀ * exp(C * (log(2/α))^B)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1

open Filter Real Finset

/-- Bertrand prime wraparound-free cyclic embedding of 4-AP-free `A ⊆ Icc 1 N` into `ZMod p`. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p))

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

/-- Density increment for 4-AP-free `A ⊆ Icc 1 N` from `(p, ξ, S_3(ξ), E(ξ))`. -/
def H4 : Prop :=
  ∃ (C₀ C : ℝ) (B : ℕ), 1 ≤ C₀ ∧ 0 < C ∧ 1 ≤ B ∧
    ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree 4 → 0 < A.card →
      let α : ℝ := (A.card : ℝ) / (N : ℝ)
      α ≤ 1 / 2 →
      (∃ (p : ℕ) (_ : Fact p.Prime) (ξ : ZMod p → ZMod p),
        2 * N < p ∧ p ≤ 4 * N ∧
        let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
        let δ : ℝ := (E.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
        let η : ℝ := (δ ^ 4 / 8) ^ 8
        E.card = A.card ∧ 2 ≤ δ ^ 3 * (p : ℝ) ∧
        (p : ℝ) ^ 3 * η ≤ ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
        (p : ℝ) ^ 3 * η ^ 4 ≤
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      (N : ℝ) ≤ C₀ * Real.exp (C * (Real.log (2 / α)) ^ B) ∨
      ∃ a d M : ℕ, 0 < d ∧ 2 ≤ M ∧ M < N ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * d ∈ Finset.Icc 1 N) ∧
        (M : ℝ) ≥ (N : ℝ) * Real.exp (-C * (Real.log (2 / α)) ^ B) ∧
        ((((Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A)).card : ℝ) ≥
          (5 / 4 : ℝ) * α * (M : ℝ))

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1.H1 := by
  intro hEmbed hVN hGowers hCore
  obtain ⟨C₀, C, B, hC₀, hC, hB, hstep⟩ := hCore
  let C₀' : ℝ := max C₀ 32
  let C' : ℝ := max C 4
  refine ⟨C₀', C', B, le_trans hC₀ (le_max_left _ _), lt_of_lt_of_le hC (le_max_left _ _), hB, ?_⟩
  intro N hN A hA hfree hApos α hα
  by_cases hsmall : (N : ℝ) ≤ C₀' * Real.exp (C' * (Real.log (2 / α)) ^ B)
  · exact Or.inl hsmall
  push Not at hsmall
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hαpos : 0 < α := div_pos (Nat.cast_pos.mpr hApos) hNpos
  have h2α : 4 ≤ 2 / α := by
    rw [le_div_iff₀ hαpos]; linarith
  have hlog1 : 1 ≤ Real.log (2 / α) := by
    have hexp : Real.exp 1 < 2 / α := by linarith [Real.exp_one_lt_d9]
    exact ((Real.lt_log_iff_exp_lt (by linarith)).mpr hexp).le
  have hpowB : Real.log (2 / α) ≤ (Real.log (2 / α)) ^ B := by
    have h1 := pow_le_pow_right₀ hlog1 hB
    simpa using h1
  have hNbig : 32 * (2 / α) ^ 4 < (N : ℝ) := by
    have hC₀32 : (32 : ℝ) ≤ C₀' := le_max_right C₀ 32
    have hC4 : (4 : ℝ) ≤ C' := le_max_right C 4
    have hexp4 : (2 / α) ^ 4 ≤ Real.exp (C' * (Real.log (2 / α)) ^ B) := by
      have harg : (4 : ℝ) * Real.log (2 / α) ≤ C' * (Real.log (2 / α)) ^ B :=
        mul_le_mul hC4 hpowB (by linarith) (by linarith)
      calc (2 / α) ^ 4 = (Real.exp (Real.log (2 / α))) ^ 4 := by rw [Real.exp_log (by linarith)]
        _ = Real.exp (((4 : ℕ) : ℝ) * Real.log (2 / α)) := (Real.exp_nat_mul _ 4).symm
        _ ≤ Real.exp (C' * (Real.log (2 / α)) ^ B) := Real.exp_le_exp.mpr (by simpa using harg)
    have hmul : 32 * (2 / α) ^ 4 ≤ C₀' * Real.exp (C' * (Real.log (2 / α)) ^ B) :=
      mul_le_mul hC₀32 hexp4 (pow_nonneg (div_nonneg (by norm_num) hαpos.le) 4) (by linarith)
    linarith
  obtain ⟨p, hp, hp2N, hp4N, hEcard, hEfree⟩ := hEmbed N hN A hA hfree
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
  let δ : ℝ := (E.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
  let η : ℝ := (δ ^ 4 / 8) ^ 8
  have hth : 2 ≤ δ ^ 3 * (p : ℝ) := by
    have hEeq : (E.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hEcard
    have hAeq : (A.card : ℝ) = α * (N : ℝ) := by dsimp [α]; field_simp [hNpos.ne']
    have hp4R : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hp4N
    have hp2R : 2 * (N : ℝ) < (p : ℝ) := by exact_mod_cast hp2N
    have hδge : α / 4 ≤ δ := by
      dsimp only [δ]; rw [hEeq, hAeq, div_le_div_iff₀ (by norm_num) hppos]; nlinarith
    have hδ0 : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) hppos.le
    have hδ3 : (α / 4) ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (div_nonneg hαpos.le (by norm_num)) hδge 3
    have h1 : (α / 4) ^ 3 * (2 * (N : ℝ)) ≤ δ ^ 3 * (p : ℝ) :=
      mul_le_mul hδ3 hp2R.le (mul_nonneg (by norm_num) hNpos.le) (pow_nonneg hδ0 3)
    have h2 : 32 * (16 / α ^ 4) < (N : ℝ) := by
      have : (2 / α) ^ 4 = 16 / α ^ 4 := by field_simp [hαpos.ne']; ring
      linarith
    have h3 : 2 ≤ (α / 4) ^ 3 * (2 * (N : ℝ)) := by
      have hmul : (α / 4) ^ 3 * (2 * (32 * (16 / α ^ 4))) < (α / 4) ^ 3 * (2 * (N : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) (pow_pos (div_pos hαpos (by norm_num)) 3)
      have hsimp : (α / 4) ^ 3 * (2 * (32 * (16 / α ^ 4))) = 16 / α := by
        field_simp [hαpos.ne']; ring
      rw [hsimp] at hmul
      have h16 : 2 ≤ 16 / α := by rw [le_div_iff₀ hαpos]; linarith
      linarith
    linarith
  have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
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
    have hδ0 : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) hppos.le
    have hη : 0 ≤ η := pow_nonneg (div_nonneg (pow_nonneg hδ0 4) (by norm_num)) 8
    have hmul : (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) ≤ (p : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
      calc (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) = ((p : ℝ) ^ 3 * η) ^ 4 := by ring
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hppos.le 3) hη) hS3 4
        _ ≤ _ := hEn
    exact le_of_mul_le_mul_left hmul (pow_pos hppos 9)
  rcases hstep N hN A hA hfree hApos hα ⟨p, ⟨hp⟩, ξ, hp2N, hp4N, hEcard, hth, hS3, hE3⟩ with hle | ⟨a, d, M, hd, hM2, hMN, hsub, hMlen, hMdens⟩
  · left
    have h1 : C₀ * Real.exp (C * (Real.log (2 / α)) ^ B) ≤ C₀' * Real.exp (C' * (Real.log (2 / α)) ^ B) := by
      apply mul_le_mul (le_max_left C₀ 32)
      · apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (le_max_left C 4) (pow_nonneg (by linarith) B)
      · exact (Real.exp_pos _).le
      · linarith [le_max_right C₀ 32]
    exact hle.trans h1
  · right
    refine ⟨a, d, M, hd, hM2, hMN, hsub, ?_, hMdens⟩
    have hexp_le : Real.exp (-C' * (Real.log (2 / α)) ^ B) ≤ Real.exp (-C * (Real.log (2 / α)) ^ B) := by
      apply Real.exp_le_exp.mpr
      have hleC : C ≤ C' := le_max_left C 4
      have hnn : 0 ≤ (Real.log (2 / α)) ^ B := pow_nonneg (by linarith) B
      nlinarith
    calc (N : ℝ) * Real.exp (-C' * (Real.log (2 / α)) ^ B)
        ≤ (N : ℝ) * Real.exp (-C * (Real.log (2 / α)) ^ B) := mul_le_mul_of_nonneg_left hexp_le hNpos.le
      _ ≤ (M : ℝ) := hMlen

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1

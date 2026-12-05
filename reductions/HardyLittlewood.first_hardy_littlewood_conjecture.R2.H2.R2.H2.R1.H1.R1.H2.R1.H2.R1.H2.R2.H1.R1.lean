import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1: Minor-Arc Type II x Type I Parseval Reduction

This reduction applies discrete Parseval (`discrete_parseval`) to the minor-arc Type II x Type I
correlation sum `R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1`. Writing the minor-arc sum over
`(Finset.Ico 1 (N + 1)).filter (¬ isMajor)` as the full Parseval sum minus the major-arc sum and
minus the zero-frequency term `ξ = 0`, we split `parent.H1` into:
- `H1`: Zero-frequency Type II x Type I Parseval correction (`ξ = 0`).
- `H2`: Physical-minus-major-arc Type II x Type I main-term cancellation (keeping the full physical
  sum and major-arc sum paired so their shared main term cancels).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Classical Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Zero-frequency (`ξ = 0`) Type II x Type I Parseval correction with cutoff
`U = ⌊N^(1/4)⌋ + 1`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      let T2 : ℕ → ℝ := fun x =>
        -((W.totient : ℝ) / (W : ℝ)) *
          (if x ≤ U then 0 else
            ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
      let T1 : ℕ → ℝ := fun x =>
        (W.totient : ℝ) / (W : ℝ) *
          (if x ≤ U then Λ x else
            (∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) -
            (∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))) - 1
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        (∑ n ∈ S, (T2 (n + m i₁) : ℂ)) *
        starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ))‖ < ε

/-- Physical-minus-major-arc (`Q = ⌊N^(1/8)⌋ + 1`) Type II x Type I main-term cancellation with
cutoff `U = ⌊N^(1/4)⌋ + 1`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      let T2 : ℕ → ℝ := fun x =>
        -((W.totient : ℝ) / (W : ℝ)) *
          (if x ≤ U then 0 else
            ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
      let T1 : ℕ → ℝ := fun x =>
        (W.totient : ℝ) / (W : ℝ) *
          (if x ≤ U then Λ x else
            (∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) -
            (∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))) - 1
      let e : ℕ → ℕ → ℂ := fun ξ n =>
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / (N : ℂ)) * (∑ n ∈ S, ((T2 (n + m i₁) * T1 (n + m i₂) : ℝ) : ℂ)) -
        ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
          ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor,
            (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
            starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ) * e ξ n)‖ < ε

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (half_pos hε)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  let U := Nat.sqrt (Nat.sqrt N) + 1
  let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
  let isMajor : ℕ → Prop := fun ξ =>
    ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
      Nat.Coprime a q ∧
      |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
  let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  let T2 : ℕ → ℝ := fun x =>
    -((W.totient : ℝ) / (W : ℝ)) *
      (if x ≤ U then 0 else
        ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
  let T1 : ℕ → ℝ := fun x =>
    (W.totient : ℝ) / (W : ℝ) *
      (if x ≤ U then Λ x else
        (∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) -
        (∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))) - 1
  let e : ℕ → ℕ → ℂ := fun ξ n =>
    Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  let F : ℕ → ℂ := fun ξ =>
    (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
    starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ) * e ξ n)
  let c : ℂ := (W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext ξ
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 (N + 1) := by simp
  have hfull : ∑ ξ ∈ Finset.range (N + 1), F ξ = F 0 + ∑ ξ ∈ Finset.Ico 1 (N + 1), F ξ := by
    rw [hrange, Finset.sum_insert h0not]
  have hpart :
      ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor, F ξ +
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ), F ξ =
      ∑ ξ ∈ Finset.Ico 1 (N + 1), F ξ :=
    Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (N + 1)) isMajor F
  have hminor :
      ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ), F ξ =
        (∑ ξ ∈ Finset.range (N + 1), F ξ - ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor, F ξ) - F 0 := by
    linear_combination hpart - hfull
  have hpars := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.discrete_parseval
    N S (Finset.filter_subset _ _) (fun n => T2 (n + m i₁)) (fun n => T1 (n + m i₂))
  have hphys :
      ((W : ℂ) / (N : ℂ)) * (∑ n ∈ S, ((T2 (n + m i₁) * T1 (n + m i₂) : ℝ) : ℂ)) =
        c * ∑ ξ ∈ Finset.range (N + 1), F ξ := by
    have hcast :
        ∑ n ∈ S, ((T2 (n + m i₁) * T1 (n + m i₂) : ℝ) : ℂ) =
          ((∑ n ∈ S, T2 (n + m i₁) * T1 (n + m i₂) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, hpars]
    dsimp only [c, F, e]
    ring
  have hF0 :
      F 0 = (∑ n ∈ S, (T2 (n + m i₁) : ℂ)) * starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ)) := by
    dsimp only [F, e]
    simp
  have hdecomp :
      c * ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ), F ξ =
        (((W : ℂ) / (N : ℂ)) * (∑ n ∈ S, ((T2 (n + m i₁) * T1 (n + m i₂) : ℝ) : ℂ)) -
          c * ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor, F ξ) -
        (c * (∑ n ∈ S, (T2 (n + m i₁) : ℂ)) * starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ))) := by
    rw [hminor, mul_sub, mul_sub, ← hphys, hF0, mul_assoc]
  have hbound : ‖c * ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ), F ξ‖ < ε := by
    rw [hdecomp]
    refine (norm_sub_le _ _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
    · dsimp only [c, F, e, S, T1, T2, isMajor, Q, U]
      convert h2N
    · dsimp only [c, S, T1, T2, U]
      convert h1N
  dsimp only [c, F, e, S, T1, T2, isMajor, Q, U] at hbound
  convert hbound

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

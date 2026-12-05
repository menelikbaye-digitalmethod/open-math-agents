import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R2: Minor-Arc Type II Double-Vaughan Split

This reduction applies Vaughan's identity with cutoff `U = V = Nat.sqrt (Nat.sqrt N) + 1` to the
second exponential sum `E₂(ξ)` in the minor-arc Type II correlation sum
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2`, splitting it into:
- `H1`: Minor-arc Type II x Type I (plus small-`n` and balanced `-1`) correlation cancellation.
- `H2`: Minor-arc Type II x Type II bilinear correlation cancellation (the parity-barrier core).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Classical Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Minor-arc (`Q = ⌊N^(1/8)⌋ + 1`) Type II x Type I correlation cancellation with cutoff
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
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      let T2 : ℕ → ℝ := fun x =>
        -((W.totient : ℝ) / (W : ℝ)) *
          (if x ≤ U then 0 else
            ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
      let e : ℕ → ℕ → ℂ := fun ξ n =>
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) *
                (if n + m i₂ ≤ U then Λ (n + m i₂) else
                  (∑ d ∈ (n + m i₂).divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n + m i₂) / d : ℕ)) -
                  (∑ a ∈ (n + m i₂).divisors.filter (fun a => (n + m i₂) / a ≤ U),
                    (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₂) / a))) - 1 : ℝ) : ℂ) *
                e ξ n)‖ < ε

/-- Minor-arc (`Q = ⌊N^(1/8)⌋ + 1`) Type II x Type II bilinear correlation cancellation with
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
      let T2 : ℕ → ℝ := fun x =>
        -((W.totient : ℝ) / (W : ℝ)) *
          (if x ≤ U then 0 else
            ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
      let e : ℕ → ℕ → ℂ := fun ξ n =>
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (T2 (n + m i₂) : ℂ) * e ξ n)‖ < ε

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hU : 1 ≤ U := Nat.succ_le_succ (Nat.zero_le _)
  have hsum : ∀ ξ : ℕ,
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (T2 (n + m i₁) : ℂ) * e ξ n) *
      starRingEnd ℂ
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) * e ξ n) =
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (T2 (n + m i₁) : ℂ) * e ξ n) *
      starRingEnd ℂ
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (T1 (n + m i₂) : ℂ) * e ξ n) +
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (T2 (n + m i₁) : ℂ) * e ξ n) *
      starRingEnd ℂ
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (T2 (n + m i₂) : ℂ) * e ξ n) := by
    intro ξ
    rw [← mul_add, ← map_add, ← Finset.sum_add_distrib]
    refine congrArg (fun z =>
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (T2 (n + m i₁) : ℂ) * e ξ n) * starRingEnd ℂ z) ?_
    apply Finset.sum_congr rfl
    intro n _
    rw [← add_mul, ← Complex.ofReal_add]
    refine congrArg (fun x : ℝ => (x : ℂ) * e ξ n) ?_
    dsimp only [T1, T2]
    convert OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1.vaughan_balanced_split W U (n + m i₂) hU
  have hsplit :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) * e ξ n) =
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (T1 (n + m i₂) : ℂ) * e ξ n) +
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (T2 (n + m i₂) : ℂ) * e ξ n) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) * ·)
      (Finset.sum_congr rfl (fun ξ _ => hsum ξ))
  have hbound :
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter (fun ξ => ¬ isMajor ξ),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) * e ξ n)‖ < ε := by
    rw [hsplit]
    refine (norm_add_le _ _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
    · dsimp only [T1]
      convert h1N
    · convert h2N
  dsimp only [T2, e] at hbound
  convert hbound

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2

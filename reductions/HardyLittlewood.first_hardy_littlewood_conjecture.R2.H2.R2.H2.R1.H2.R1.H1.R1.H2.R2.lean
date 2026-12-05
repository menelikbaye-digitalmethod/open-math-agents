import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H2.R2: Ternary Interior Vaughan Type I / Type II Split

This reduction applies Vaughan's identity with cutoff `U = V = Nat.sqrt (Nat.sqrt N) + 1`
to the first exponential sum `E i₁ ξ₁` in the 2D strictly interior ternary Fourier sum
`R2.H2.R2.H2.R1.H2.R1.H1.R1.H2`, splitting it exactly into:
- `H1`: Ternary interior Vaughan Type I (plus small-`n` and balanced `-1`) sum.
- `H2`: Ternary interior Vaughan Type II bilinear sum.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Strictly interior 2D ternary Fourier cancellation for the Vaughan Type I (plus small-`n` and
balanced `-1`) part of the first exponential sum with cutoff `U = ⌊N^(1/4)⌋ + 1`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      let E₁ : ℕ → ℂ := fun ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) *
            (if n + m i₁ ≤ U then Λ (n + m i₁) else
              (∑ d ∈ (n + m i₁).divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)) -
              (∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
                (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a))) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖ < ε

/-- Strictly interior 2D ternary Fourier cancellation for the Vaughan Type II bilinear part of the
first exponential sum with cutoff `U = ⌊N^(1/4)⌋ + 1`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      let E₂ : ℕ → ℂ := fun ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((-((W.totient : ℝ) / (W : ℝ)) *
            (if n + m i₁ ≤ U then 0 else
              ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ U < (n + m i₁) / a),
                (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E₂ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖ < ε

lemma vaughan_identity {U V n : ℕ} (hU : 1 ≤ U) (hn : V < n) :
    Λ n =
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ))
      - (∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a))
      - (∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) := by
  let muLe : ArithmeticFunction ℝ := ⟨fun k => if k ≤ U then (μ k : ℝ) else 0, by simp⟩
  let muGt : ArithmeticFunction ℝ := ⟨fun k => if U < k then (μ k : ℝ) else 0, by simp⟩
  let lamLe : ArithmeticFunction ℝ := ⟨fun k => if k ≤ V then Λ k else 0, by simp⟩
  let lamGt : ArithmeticFunction ℝ := ⟨fun k => if V < k then Λ k else 0, by simp⟩
  have hmuLe_apply : ∀ k, muLe k = if k ≤ U then (μ k : ℝ) else 0 := fun _ => rfl
  have hmuGt_apply : ∀ k, muGt k = if U < k then (μ k : ℝ) else 0 := fun _ => rfl
  have hlamLe_apply : ∀ k, lamLe k = if k ≤ V then Λ k else 0 := fun _ => rfl
  have hlamGt_apply : ∀ k, lamGt k = if V < k then Λ k else 0 := fun _ => rfl
  have hmu : muGt = (μ : ArithmeticFunction ℝ) - muLe := by
    have hadd : muLe + muGt = (μ : ArithmeticFunction ℝ) := by
      ext k
      rw [ArithmeticFunction.add_apply, intCoe_apply, hmuLe_apply, hmuGt_apply]
      split_ifs <;> first | omega | ring
    rw [← hadd]; ring
  have hlam : lamGt = Λ - lamLe := by
    have hadd : lamLe + lamGt = Λ := by
      ext k
      rw [ArithmeticFunction.add_apply, hlamLe_apply, hlamGt_apply]
      split_ifs <;> first | omega | ring
    rw [← hadd]; ring
  have hconv : Λ = lamLe + muLe * ArithmeticFunction.log - muLe * lamLe * ζ + muGt * lamGt * ζ := by
    rw [hmu, hlam]
    have h1 : (μ : ArithmeticFunction ℝ) * Λ * ζ = Λ := by
      rw [mul_assoc, vonMangoldt_mul_zeta, moebius_mul_log_eq_vonMangoldt]
    have h2 : (μ : ArithmeticFunction ℝ) * lamLe * ζ = lamLe := by
      rw [mul_right_comm, coe_moebius_mul_coe_zeta, one_mul]
    have h3 : muLe * Λ * ζ = muLe * ArithmeticFunction.log := by
      rw [mul_assoc, vonMangoldt_mul_zeta]
    calc
      Λ = lamLe + muLe * ArithmeticFunction.log - muLe * lamLe * ζ
            + ((μ : ArithmeticFunction ℝ) * Λ * ζ - (μ : ArithmeticFunction ℝ) * lamLe * ζ
               - muLe * Λ * ζ + muLe * lamLe * ζ) := by
            rw [h1, h2, h3]; ring
      _ = lamLe + muLe * ArithmeticFunction.log - muLe * lamLe * ζ
            + ((μ : ArithmeticFunction ℝ) - muLe) * (Λ - lamLe) * ζ := by
            ring
  have happly : Λ n = (muLe * ArithmeticFunction.log) n
      - (muLe * lamLe * ζ) n + (muGt * lamGt * ζ) n := by
    have h := congr_fun (congr_arg DFunLike.coe hconv) n
    simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
      hlamLe_apply, if_neg (not_le.mpr hn), zero_add] at h
    simpa only [sub_eq_add_neg] using h
  have hmuLe_log : (muLe * ArithmeticFunction.log) n =
      ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ) := by
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun d m => muLe d * ArithmeticFunction.log m)]
    simp only [hmuLe_apply, log_apply, ite_mul, zero_mul, sum_ite,
      sum_const_zero, add_zero]
  have hmuLe_zeta : ∀ a : ℕ, (muLe * ζ) a = ∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ) := by
    intro a
    rw [coe_mul_zeta_apply]
    simp only [hmuLe_apply, sum_ite, sum_const_zero, add_zero]
  have hmuGt_zeta : ∀ a : ℕ, (muGt * ζ) a = ∑ d ∈ a.divisors.filter (U < ·), (μ d : ℝ) := by
    intro a
    rw [coe_mul_zeta_apply]
    simp only [hmuGt_apply, sum_ite, sum_const_zero, add_zero]
  have hmuGt_zero : ∀ {a : ℕ}, a ≤ U → (muGt * ζ) a = 0 := by
    intro a ha
    rw [hmuGt_zeta]
    apply sum_eq_zero
    intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    have hda : d ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
    omega
  have hmuGt_neg : ∀ {a : ℕ}, U < a →
      (muGt * ζ) a = -(∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) := by
    intro a ha
    have hc : muGt * ζ = 1 - muLe * ζ := by
      rw [hmu, sub_mul, coe_moebius_mul_coe_zeta]
    have ha1 : a ≠ 1 := by omega
    have h := congr_fun (congr_arg DFunLike.coe hc) a
    simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
      ArithmeticFunction.one_apply, if_neg ha1, zero_add, hmuLe_zeta] at h
    exact h
  have hterm2 : (muLe * lamLe * ζ) n =
      ∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
        (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a) := by
    rw [mul_right_comm, mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a c => (muLe * ζ) a * lamLe c)]
    simp only [hmuLe_zeta, hlamLe_apply, mul_ite, mul_zero,
      sum_ite, sum_const_zero, add_zero]
  have hterm3 : (muGt * lamGt * ζ) n =
      -(∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
        (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) := by
    rw [mul_right_comm, mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a c => (muGt * ζ) a * lamGt c),
      ← sum_neg_distrib, sum_filter]
    apply sum_congr rfl
    intro a _
    simp only [hlamGt_apply]
    by_cases hUa : U < a
    · by_cases hVa : V < n / a
      · simp only [hUa, hVa, and_self, ↓reduceIte, hmuGt_neg hUa, neg_mul]
      · simp only [hUa, hVa, and_false, ↓reduceIte, mul_zero]
    · simp only [hUa, false_and, ↓reduceIte, hmuGt_zero (not_lt.mp hUa), zero_mul]
  rw [happly, hmuLe_log, hterm2, hterm3, ← sub_eq_add_neg]

lemma vaughan_balanced_split (W U x : ℕ) (hU : 1 ≤ U) :
    ((W.totient : ℝ) / (W : ℝ) * Λ x - 1) =
      ((W.totient : ℝ) / (W : ℝ) *
        (if x ≤ U then Λ x else
          (∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) -
          (∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))) - 1) +
      (-((W.totient : ℝ) / (W : ℝ)) *
        (if x ≤ U then 0 else
          ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))) := by
  by_cases hx : x ≤ U
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hv := vaughan_identity (U := U) (V := U) hU (Nat.lt_of_not_ge hx)
    rw [hv]
    ring

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 (ε / 2) (half_pos hε)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  set U := Nat.sqrt (Nat.sqrt N) + 1
  have hU : 1 ≤ U := Nat.succ_le_succ (Nat.zero_le _)
  set E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i) - 1 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  set E₁ : ℕ → ℂ := fun ξ =>
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) *
        (if n + m i₁ ≤ U then Λ (n + m i₁) else
          (∑ d ∈ (n + m i₁).divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)) -
          (∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a))) - 1 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  set E₂ : ℕ → ℂ := fun ξ =>
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      ((-((W.totient : ℝ) / (W : ℝ)) *
        (if n + m i₁ ≤ U then 0 else
          ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ U < (n + m i₁) / a),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  have hE : ∀ ξ, E i₁ ξ = E₁ ξ + E₂ ξ := by
    intro ξ
    simp only [E, E₁, E₂, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← add_mul, ← Complex.ofReal_add, ← vaughan_balanced_split W U (n + m i₁) hU]
  have hsplit :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂)) =
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂)) +
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E₂ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro ξ₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ξ₂ _
    rw [hE ξ₁, add_mul, add_mul]
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
    ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
      E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖ < ε
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2

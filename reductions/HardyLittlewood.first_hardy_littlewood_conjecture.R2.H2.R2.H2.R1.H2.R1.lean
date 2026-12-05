import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1: Discrete Ternary Fourier Identity for Triple Correlations

This reduction splits the higher-order (`|I| ≥ 3`) balanced `W`-tricked correlation
cancellation (`R2.H2.R2.H2.R1.H2`) into:
- `H1`: **Ternary (`|I| = 3`) discrete Fourier cancellation** on each surviving residue class
  `r : ZMod W`, expressed via the 2-frequency convolution of discrete exponential sums
  `E_{W, r, c}(N, ξ) = ∑_{1 ≤ n ≤ N, n ≡ r (mod W)} (Λ_W(n + c) - 1) * exp(2πi ξ n / (N + 1))`.
- `H2`: **Higher-order (`|I| ≥ 4`) balanced correlation cancellation** (quadruples and beyond).

Inside this file we prove unconditionally:
1. Exact discrete ternary Fourier identity relating `∑_{n ∈ A} f n * g n * h n` to
   `(1 / (N + 1)^2) * ∑_{ξ₁, ξ₂ = 0}^{N} f̂(ξ₁) * ĝ(ξ₂) * conj(ĥ(ξ₁ + ξ₂))`
   by two applications of `sum_exp_orthogonality`.
2. Averaging over surviving residue classes `r ∈ Surv(W)` to deduce all `|I| = 3` cases
   of `R2.H2.R2.H2.R1.H2` from `H1`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- Discrete ternary Fourier cancellation for triple (`|I| = 3`) balanced `W`-tricked
correlations on every surviving residue class `r : ZMod W`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.range (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₃) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

/-- Asymptotic cancellation of higher-order (`|I| ≥ 4`) balanced `W`-tricked von Mangoldt
correlations over coprime translates modulo `W = 2 * ∏ q ∈ s, q`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (I : Finset (Fin (k + 2))), 4 ≤ I.card →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
          ∏ i ∈ I, ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1)| < ε

/- ### Part 1: Exact discrete ternary Fourier identity -/

lemma discrete_ternary_fourier (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 N) (f g h : ℕ → ℝ) :
    ((∑ n ∈ A, f n * g n * h n : ℝ) : ℂ) =
      (1 / ((N + 1 : ℕ) : ℂ) ^ 2) *
        ∑ ξ₁ ∈ Finset.range (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1),
          (∑ n ∈ A, (f n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          (∑ n ∈ A, (g n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ A, (h n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
  have hM0 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hM20 : ((N + 1 : ℕ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hM0
  have hconj : ∀ ξ₁ ξ₂ : ℕ,
      starRingEnd ℂ
        (∑ n ∈ A, (h n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
      ∑ n ∈ A, (h n : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
    intro ξ₁ ξ₂
    rw [map_sum]
    apply sum_congr rfl; intro n _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_I, map_ofNat]
  simp_rw [hconj]
  have hexp : ∀ ξ₁ ξ₂ : ℕ,
      (∑ a ∈ A, (f a : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      (∑ b ∈ A, (g b : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      (∑ c ∈ A, (h c : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (c : ℂ) / ((N + 1 : ℕ) : ℂ))))) =
      ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ A, (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) := by
    intro ξ₁ ξ₂
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro c _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply sum_congr rfl; intro a _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl; intro b _
    have hmul :
        Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ))) *
        Complex.exp (-(2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (c : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
        Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    calc
      (f a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ))) *
        ((g b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        ((h c : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (c : ℂ) / ((N + 1 : ℕ) : ℂ)))))
          = (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ))) *
               Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ))) *
               Complex.exp (-(2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (c : ℂ) / ((N + 1 : ℕ) : ℂ))))) := by
            ring
      _ = (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) := by
            rw [hmul]; ring
  simp_rw [hexp]
  have hswap :
      ∑ ξ₁ ∈ Finset.range (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1),
        ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ A, (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) =
      ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ A, (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
        (∑ ξ₁ ∈ Finset.range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ)))) *
        (∑ ξ₂ ∈ Finset.range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ)))) := by
    have hinner2 : ∀ ξ₁ : ℕ,
        ∑ ξ₂ ∈ Finset.range (N + 1),
          ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ A, (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) =
        ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ A, (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ))) *
          (∑ ξ₂ ∈ Finset.range (N + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ)))) := by
      intro ξ₁
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro c _
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro b _
      rw [← Finset.mul_sum]
    simp_rw [hinner2]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro b _
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap]
  have horth :
      ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ A, (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
        (∑ ξ₁ ∈ Finset.range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ)))) *
        (∑ ξ₂ ∈ Finset.range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ)))) =
      ((N + 1 : ℕ) : ℂ) ^ 2 * ∑ c ∈ A, (f c : ℂ) * (g c : ℂ) * (h c : ℂ) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro c hc
    have hcN : c < N + 1 := Nat.lt_succ_of_le (mem_Ioc.mp (hA hc)).2
    have hsum_a :
        ∑ a ∈ A, ∑ b ∈ A, (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
          (∑ ξ₁ ∈ Finset.range (N + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ)))) *
          (∑ ξ₂ ∈ Finset.range (N + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ)))) =
        ∑ a ∈ A, if a = c then ((N + 1 : ℕ) : ℂ) ^ 2 * ((f c : ℂ) * (g c : ℂ) * (h c : ℂ)) else 0 := by
      apply sum_congr rfl; intro a ha
      have haN : a < N + 1 := Nat.lt_succ_of_le (mem_Ioc.mp (hA ha)).2
      have hsum_b :
          ∑ b ∈ A, (f a : ℂ) * (g b : ℂ) * (h c : ℂ) *
            (∑ ξ₁ ∈ Finset.range (N + 1),
              Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * ((a : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ)))) *
            (∑ ξ₂ ∈ Finset.range (N + 1),
              Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * ((b : ℂ) - (c : ℂ)) / ((N + 1 : ℕ) : ℂ)))) =
          ∑ b ∈ A, if b = c then
              (if a = c then ((N + 1 : ℕ) : ℂ) ^ 2 * ((f c : ℂ) * (g c : ℂ) * (h c : ℂ)) else 0)
            else 0 := by
        apply sum_congr rfl; intro b hb
        have hbN : b < N + 1 := Nat.lt_succ_of_le (mem_Ioc.mp (hA hb)).2
        rw [OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.sum_exp_orthogonality (N + 1) a c haN hcN,
          OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.sum_exp_orthogonality (N + 1) b c hbN hcN]
        by_cases hbc : b = c
        · subst hbc
          by_cases hac : a = b
          · subst hac
            simp only [ite_true]
            ring
          · simp [hac]
        · simp [hbc]
      rw [hsum_b, Finset.sum_ite_eq' A c, if_pos hc]
    rw [hsum_a, Finset.sum_ite_eq' A c, if_pos hc]
  rw [horth, ← mul_assoc, one_div_mul_cancel hM20, one_mul]
  push_cast
  rfl

/- ### Part 2: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal I hI3 ε hε
  classical
  by_cases hI4 : 4 ≤ I.card
  · exact hH2 m hzero heven hinj hlocal I hI4 ε hε
  · have hIeq : I.card = 3 := by omega
    obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hIeq
    have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 ε hε
    filter_upwards [h1] with s hs
    intro W
    have hWpos : 0 < W := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
    have : NeZero W := ⟨hWpos.ne'⟩
    let S := (Finset.univ : Finset (ZMod W)).filter (fun r => ∀ i, IsUnit (r + (m i : ZMod W)))
    have hScard : S.card = Nat.card {r : ZMod W // ∀ i, IsUnit (r + (m i : ZMod W))} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hSurv_pos_nat : 0 < Nat.card {r : ZMod W // ∀ i, IsUnit (r + (m i : ZMod W))} := by
      rw [OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.surviving_card_wheel
        m hzero heven s]
      exact Finset.prod_pos fun q _ => by
        have : NeZero (q : ℕ) := ⟨q.2.1.ne_zero⟩
        have hlt : Nat.numResidues q m < q := by
          unfold Nat.numResidues
          calc
            _ < Nat.card (ZMod (q : ℕ)) :=
              Set.ncard_lt_card (fun h => hlocal q (Set.range_eq_univ.mp h))
            _ = (q : ℕ) := Nat.card_zmod _
        omega
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by rw [hScard]; exact_mod_cast hSurv_pos_nat
    have hall : ∀ᶠ N : ℕ in atTop, ∀ r ∈ S,
        ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
          ∑ ξ₁ ∈ Finset.range (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1),
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
            starRingEnd ℂ
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε := by
      rw [Filter.eventually_all_finset]
      intro r hr
      exact hs r (mem_filter.mp hr).2
    filter_upwards [eventually_gt_atTop 0, hall] with N hN0 hNall
    have hdisj : Set.PairwiseDisjoint (S : Set (ZMod W))
        (fun r => (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)) := by
      intro r1 _ r2 _ hrne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      exact hrne ((mem_filter.mp hn1).2.symm.trans (mem_filter.mp hn2).2)
    have hper : ∀ r ∈ S,
        |(W : ℝ) / (N : ℝ) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1) *
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1) *
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1)| < ε := by
      intro r hr
      have htern := discrete_ternary_fourier N
        ((Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r))
        (Finset.filter_subset _ _)
        (fun n => (W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1)
        (fun n => (W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1)
        (fun n => (W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1)
      have hscale :
          (((W : ℝ) / (N : ℝ) *
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1) *
              ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1) *
              ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1) : ℝ) : ℂ) =
          ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
            ∑ ξ₁ ∈ Finset.range (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1),
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
              starRingEnd ℂ
                (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                  (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1 : ℝ) : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
          htern]
        ring
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hscale]
      exact hNall r hr
    have hsplit_eq :
        (W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
            ∏ i ∈ ({i₁, i₂, i₃} : Finset (Fin (k + 2))),
              ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1) =
        (1 / (S.card : ℝ)) * ∑ r ∈ S,
          ((W : ℝ) / (N : ℝ) *
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1) *
              ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1) *
              ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1)) := by
      rw [OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.filter_coprime_eq_biUnion
        m W hWpos N, Finset.sum_biUnion hdisj, ← hScard, ← Finset.mul_sum]
      have htriple : ∀ r ∈ S,
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ∏ i ∈ ({i₁, i₂, i₃} : Finset (Fin (k + 2))),
              ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1) =
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1) *
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1) *
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1) := by
        intro r _
        apply sum_congr rfl; intro n _
        rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, ← mul_assoc]
      rw [Finset.sum_congr rfl htriple]
      ring
    rw [hsplit_eq, abs_mul, abs_of_pos (one_div_pos.mpr hSpos)]
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact hSurv_pos_nat)
    calc
      (1 / (S.card : ℝ)) * |∑ r ∈ S, _|
          ≤ (1 / (S.card : ℝ)) * ∑ r ∈ S,
              |(W : ℝ) / (N : ℝ) *
                ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                  ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1) *
                  ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1) *
                  ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ < (1 / (S.card : ℝ)) * ∑ _r ∈ S, ε :=
        mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty hSne hper) (one_div_pos.mpr hSpos)
      _ = ε := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hSpos.ne', one_mul]

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1

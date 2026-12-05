import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1: Type Ia Physical-Space & Divisor-Interchange Reduction

This reduction takes the Vaughan Type Ia nonzero-frequency correlation
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1` with cutoff `U = ⌊N^(1/4)⌋ + 1`:
1. Applies exact discrete Parseval (`nonzero_freq_parseval`) to pass to physical space,
   separating the zero-frequency product and the balanced `-1` linear term into `H1`.
2. Uses the coprimality condition `IsUnit (r + m i₁)` in `ZMod W` to deduce `Nat.Coprime d W`
   for every divisor `d ∣ n + m i₁`, and interchanges the finite sums over `n ∈ S` and
   `d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)` to obtain the divisor-interchanged
   Type Ia Bombieri-Vinogradov correlation `H2`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Vanishing of the zero-frequency Parseval correction and the balanced `-1` linear term
for the Vaughan Type Ia correlation. -/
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
      let fIa := fun n : ℕ =>
        (if U < n + m i₁ then
          (W.totient : ℝ) / (W : ℝ) *
            ∑ d ∈ (n + m i₁).divisors.filter (· ≤ U),
              (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)
        else 0) - 1
      let f₂ := fun n : ℕ => (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1
      |(W : ℝ) / (N : ℝ) * (∑ n ∈ S, f₂ n) +
        (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ S, fIa n) * (∑ n ∈ S, f₂ n)| < ε

/-- Divisor-interchanged Type Ia Bombieri-Vinogradov correlation over divisors `d ≤ U` coprime
to `W` with `U = ⌊N^(1/4)⌋ + 1`. -/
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
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) *
            ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
              Real.log ((n + m i₁) / d : ℕ) *
                ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1)| < ε

lemma coprime_of_dvd_of_isUnit_zmod {W n c d : ℕ} {r : ZMod W}
    (hn : (n : ZMod W) = r) (hunit : IsUnit (r + (c : ZMod W))) (hd : d ∣ n + c) :
    Nat.Coprime d W := by
  have hunit' : IsUnit ((n + c : ℕ) : ZMod W) := by
    rwa [Nat.cast_add, hn]
  have hcop : Nat.Coprime (n + c) W := (ZMod.isUnit_iff_coprime (n + c) W).mp hunit'
  exact hcop.coprime_dvd_left hd

lemma sum_typeIa_interchange (W U c : ℕ) (r : ZMod W) (hunit : IsUnit (r + (c : ZMod W)))
    (S : Finset ℕ) (hS : ∀ n ∈ S, (n : ZMod W) = r) (g : ℕ → ℝ) :
    ∑ n ∈ S,
      (if U < n + c then
        (W.totient : ℝ) / (W : ℝ) *
          ∑ d ∈ (n + c).divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n + c) / d : ℕ)
      else 0) * g n =
    ((W.totient : ℝ) / (W : ℝ)) *
      ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
        (μ d : ℝ) *
          ∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c),
            Real.log ((n + c) / d : ℕ) * g n := by
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  have hstep1 :
      ∑ n ∈ S,
        (if U < n + c then
          (W.totient : ℝ) / (W : ℝ) *
            ∑ d ∈ (n + c).divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n + c) / d : ℕ)
        else 0) * g n =
      ((W.totient : ℝ) / (W : ℝ)) *
        ∑ n ∈ S,
          ∑ d ∈ D,
            if U < n + c ∧ d ∣ n + c then
              (μ d : ℝ) * (Real.log ((n + c) / d : ℕ) * g n)
            else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hlt : U < n + c
    · simp only [hlt, ↓reduceIte, true_and]
      rw [mul_assoc, Finset.sum_mul, ← Finset.sum_filter]
      congr 1
      have hdiv : (n + c).divisors.filter (· ≤ U) = D.filter (fun d => d ∣ n + c) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, D]
        constructor
        · rintro ⟨⟨hd, hne⟩, hdU⟩
          have hdpos : 1 ≤ d := by
            rcases Nat.eq_zero_or_pos d with rfl | hpos
            · exact absurd (zero_dvd_iff.mp hd) hne
            · exact hpos
          exact ⟨⟨⟨hdpos, hdU⟩, coprime_of_dvd_of_isUnit_zmod (hS n hn) hunit hd⟩, hd⟩
        · rintro ⟨⟨⟨_, hdU⟩, _⟩, hd⟩
          exact ⟨⟨hd, by omega⟩, hdU⟩
      rw [hdiv]
      apply Finset.sum_congr rfl
      intro d _
      ring
    · simp [hlt]
  rw [hstep1, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.mul_sum]

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (by positivity)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (by positivity)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  have hWpos : 0 < W := mul_pos two_pos (Finset.prod_pos fun q _ => q.2.1.pos)
  have hWne : (W : ℝ) ≠ 0 := by positivity
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set gIa : ℕ → ℝ := fun n =>
    if U < n + m i₁ then
      (W.totient : ℝ) / (W : ℝ) *
        ∑ d ∈ (n + m i₁).divisors.filter (· ≤ U),
          (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)
    else 0
  set fIa : ℕ → ℝ := fun n => gIa n - 1
  set f₂ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1
  dsimp only at h1N h2N ⊢
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
    ∑ ξ ∈ Finset.Ico 1 (N + 1),
      (∑ n ∈ S, (fIa n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      starRingEnd ℂ
        (∑ n ∈ S, (f₂ n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε
  rw [OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.nonzero_freq_parseval
    W N S (Finset.filter_subset _ _) fIa f₂, Complex.norm_real, Real.norm_eq_abs]
  have hsplit : ∑ n ∈ S, fIa n * f₂ n = (∑ n ∈ S, gIa n * f₂ n) - (∑ n ∈ S, f₂ n) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [fIa]
    ring
  have hinter :
      ∑ n ∈ S, gIa n * f₂ n =
      ((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) *
            ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ n + m i₁),
              Real.log ((n + m i₁) / d : ℕ) * f₂ n :=
    sum_typeIa_interchange W U (m i₁) r (hr i₁) S (fun n hn => (Finset.mem_filter.mp hn).2) f₂
  set A : ℝ := ((W.totient : ℝ) / (N : ℝ)) *
    ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
      (μ d : ℝ) *
        ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ n + m i₁),
          Real.log ((n + m i₁) / d : ℕ) * f₂ n
  set B : ℝ := (W : ℝ) / (N : ℝ) * (∑ n ∈ S, f₂ n) +
    (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ S, fIa n) * (∑ n ∈ S, f₂ n)
  have hrew :
      (W : ℝ) / (N : ℝ) * (∑ n ∈ S, fIa n * f₂ n) -
        (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ S, fIa n) * (∑ n ∈ S, f₂ n) =
      A - B := by
    rw [hsplit, hinter]
    dsimp only [A, B]
    have hcoeff : (W : ℝ) / (N : ℝ) * ((W.totient : ℝ) / (W : ℝ)) = (W.totient : ℝ) / (N : ℝ) := by
      field_simp [hWne]
    rw [mul_sub, ← mul_assoc, hcoeff]
    ring
  rw [hrew]
  calc
    |A - B| ≤ |A| + |B| := abs_sub A B
    _ < ε / 2 + ε / 2 := add_lt_add h2N h1N
    _ = ε := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1: Type Ia Uniform O(N) Average Divisor-Interchange Reduction

This reduction interchanges the finite sums over `n ∈ S` and
`d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)` in the Type Ia average
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2`, separates out the bounded `-1`
linear term (`|S| / (N + 1) ≤ 1`), and splits the divisor-interchanged sum into:
- `H1`: Pure Möbius-log main-term `O(1)` bound over divisors `d ≤ U` coprime to `W`.
- `H2`: Elementary divisor-log integral/AP remainder `O(1)` bound.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Pure Möbius-log main-term `O(1)` bound for the Type Ia average over divisors `d ≤ U`
coprime to `W`. -/
def H1 : Prop :=
  ∀ (W : ℕ), 0 < W →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) * (((N : ℝ) / ((W : ℝ) * (d : ℝ))) *
            Real.log (((N : ℝ) + 2) / (d : ℝ)))| ≤ C

/-- Elementary divisor-log integral/AP remainder `O(1)` bound for the Type Ia average. -/
def H2 : Prop :=
  ∀ (W c : ℕ), 0 < W → ∀ (r : ZMod W), IsUnit (r + (c : ZMod W)) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      |((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) *
            ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c),
                Real.log ((n + c) / d : ℕ)) -
              ((N : ℝ) / ((W : ℝ) * (d : ℝ))) *
                Real.log (((N : ℝ) + 2) / (d : ℝ)))| ≤ C

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 W c hW r hunit
  obtain ⟨C₁, hC₁pos, h1ev⟩ := hH1 W hW
  obtain ⟨C₂, hC₂pos, h2ev⟩ := hH2 W c hW r hunit
  refine ⟨C₁ + C₂ + 1, by linarith, ?_⟩
  filter_upwards [h1ev, h2ev] with N h1N h2N
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  set gIa : ℕ → ℝ := fun n =>
    if U < n + c then
      (W.totient : ℝ) / (W : ℝ) *
        ∑ d ∈ (n + c).divisors.filter (· ≤ U),
          (μ d : ℝ) * Real.log ((n + c) / d : ℕ)
    else 0
  set M : ℕ → ℝ := fun d =>
    ((N : ℝ) / ((W : ℝ) * (d : ℝ))) * Real.log (((N : ℝ) + 2) / (d : ℝ))
  dsimp only at h1N h2N ⊢
  have hWne : (W : ℝ) ≠ 0 := by positivity
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hN1pos.ne'
  have hinter :
      ∑ n ∈ S, gIa n =
      ((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) *
          ∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c),
            Real.log ((n + c) / d : ℕ) := by
    have h :=
      OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.sum_typeIa_interchange
        W U c r hunit S (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ => (1 : ℝ))
    simpa only [mul_one] using h
  set T : ℝ := ((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
    ∑ d ∈ D, (μ d : ℝ) * M d
  set R : ℝ := ((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
    ∑ d ∈ D, (μ d : ℝ) *
      ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c),
          Real.log ((n + c) / d : ℕ)) - M d)
  have hrew :
      (∑ n ∈ S, (gIa n - 1)) / ((N + 1 : ℕ) : ℝ) =
      (T + R) - (S.card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, hinter]
    congr 1
    dsimp only [T, R]
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hsum :
        ∑ d ∈ D, ((μ d : ℝ) * M d +
          (μ d : ℝ) * ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c),
            Real.log ((n + c) / d : ℕ)) - M d)) =
        ∑ d ∈ D, (μ d : ℝ) *
          ∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c),
            Real.log ((n + c) / d : ℕ) := by
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hsum]
    field_simp [hWne, hN1ne]
  have hcard : |(S.card : ℝ) / ((N + 1 : ℕ) : ℝ)| ≤ 1 := by
    have hle_nat : S.card ≤ N + 1 := by
      have hsub : S.card ≤ (Finset.Ioc 0 N).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Ioc, Nat.sub_zero] at hsub
      omega
    have hle : (S.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN1pos.le)]
    exact (div_le_one hN1pos).mpr hle
  rw [hrew]
  calc
    |(T + R) - (S.card : ℝ) / ((N + 1 : ℕ) : ℝ)|
        ≤ |T + R| + |(S.card : ℝ) / ((N + 1 : ℕ) : ℝ)| := abs_sub _ _
    _ ≤ (|T| + |R|) + |(S.card : ℝ) / ((N + 1 : ℕ) : ℝ)| := by
          gcongr
          exact abs_add_le T R
    _ ≤ (C₁ + C₂) + 1 := by linarith
    _ = C₁ + C₂ + 1 := rfl

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

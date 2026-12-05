import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Reduction of the fixed-shift minor-arc bound via the two ranges of Möbius inversion.
-- Credit: @Alewawa

open Filter MeasureTheory
open scoped BigOperators Interval Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1

def H1 : Prop :=
  let F (N : ℕ) (θ : ℝ) :=
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)
  let A (N : ℕ) : Set ℝ :=
    Set.Icc 0 1 ∩ ⋃ b : ℕ, ⋃ a : ℕ,
      ⋃ (_ : 0 < b ∧ (b : ℝ) ≤ Real.log N ^ 2 ∧ a ≤ b ∧ Nat.Coprime a b),
        Set.Icc ((a : ℝ) / b - Real.log N ^ 2 / N) ((a : ℝ) / b + Real.log N ^ 2 / N)
  ∀ᶠ N : ℕ in atTop, (∫ θ in A N, F N θ) ≤ (3 : ℝ) * N / 4

def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, (3 : ℝ) * N / 5 ≤ 
    ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
      Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
        (fun d : ℕ => (d : ℝ) ≤ Real.log N ^ 2),
        (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d

def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop, -(N : ℝ) / 3 ≤ 
    ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
      Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
        (fun d : ℕ => (d : ℝ) > Real.log N ^ 2),
        (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d

lemma integral_cos_int (k : ℤ) :
    (∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * θ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hcoef : 2 * Real.pi * (k : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.cos hcoef, integral_cos]
  rw [mul_one, mul_zero, Real.sin_zero, sub_zero, if_neg hk]
  have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    convert Real.sin_int_mul_pi (2 * k) using 2
    push_cast
    ring
  rw [hsin, smul_zero]

/-- Orthogonality leaves exactly the pairs that satisfy the affine linear equation. -/
lemma orthogonality (N : ℕ) :
    (∫ θ in (0 : ℝ)..1,
      ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)) =
      ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
          if p + 1 = 2 * q then Real.log p * Real.log q else 0 := by
  classical
  rw [intervalIntegral.integral_finsetSum (fun p _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply Finset.sum_congr rfl
  intro p _
  rw [intervalIntegral.integral_finsetSum (fun q _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply Finset.sum_congr rfl
  intro q _
  rw [intervalIntegral.integral_const_mul]
  have hcast : ((p : ℝ) + 1 - 2 * q) = (((p : ℤ) + 1 - 2 * q : ℤ) : ℝ) := by
    push_cast
    rfl
  have heq : ((p : ℤ) + 1 - 2 * q = 0) ↔ p + 1 = 2 * q := by omega
  rw [hcast, integral_cos_int]
  simp only [heq]
  split <;> simp

lemma divisor_split (n : ℕ) (z : ℝ) :
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) +
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) > z),
      (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) =
    ArithmeticFunction.vonMangoldt n := by
  have hs := Finset.sum_filter_add_sum_filter_not n.divisors
    (fun d : ℕ => (d : ℝ) ≤ z) (fun d => (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d)
  simp only [not_le] at hs
  rw [hs]
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
  change (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log d) =
    -ArithmeticFunction.vonMangoldt n at h
  rw [h, neg_neg]

lemma diagonal (N : ℕ) :
    (∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then Real.log p * Real.log q else 0) =
    ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
      Real.log q * ArithmeticFunction.vonMangoldt (2 * q - 1) := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  have hqN := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  let n := 2 * q - 1
  have he (p : ℕ) : (p + 1 = 2 * q) ↔ p = n := by dsimp [n]; omega
  simp_rw [he, Finset.sum_ite_eq']
  by_cases hp : n.Prime
  · have hs := hp.squarefree
    have hle : n ≤ 2 * N := by dsimp [n]; omega
    change (if n ∈ _ then Real.log n * Real.log q else 0) =
      (if N ≤ n ∧ Squarefree n then Real.log q * ArithmeticFunction.vonMangoldt n else 0)
    simp only [Finset.mem_filter, Finset.mem_Icc, hle, hp, hs, and_true,
      ArithmeticFunction.vonMangoldt_apply_prime hp, mul_comm (Real.log n)]
  · have hz (hs : Squarefree n) : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun h =>
        hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, h⟩)
    change (if n ∈ _ then _ else _) = (if N ≤ n ∧ Squarefree n then _ else _)
    rw [if_neg (fun h => hp (Finset.mem_filter.mp h).2)]
    split_ifs with h
    · rw [hz h.2, mul_zero]
    · rfl

theorem main : H1 → H2 → H3 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1.H2 := by
  intro hmajor hsmall hlarge
  let F (N : ℕ) (θ : ℝ) :=
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)
  let A (N : ℕ) : Set ℝ :=
    Set.Icc 0 1 ∩ ⋃ b : ℕ, ⋃ a : ℕ,
      ⋃ (_ : 0 < b ∧ (b : ℝ) ≤ Real.log N ^ 2 ∧ a ≤ b ∧ Nat.Coprime a b),
        Set.Icc ((a : ℝ) / b - Real.log N ^ 2 / N) ((a : ℝ) / b + Real.log N ^ 2 / N)
  change ∀ᶠ N : ℕ in atTop, -(N : ℝ) / 2 < ∫ θ in Set.Icc 0 1 \ A N, F N θ
  change ∀ᶠ N : ℕ in atTop, (∫ θ in A N, F N θ) ≤ (3 : ℝ) * N / 4 at hmajor
  unfold H2 at hsmall
  unfold H3 at hlarge
  filter_upwards [hmajor, hsmall, hlarge, eventually_ge_atTop (1 : ℕ)] with N hM hS hL hN
  have meas : MeasurableSet (A N) := by
    apply measurableSet_Icc.inter
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => measurableSet_Icc
  have cont : Continuous (F N) := by unfold F; fun_prop
  rw [setIntegral_sdiff meas cont.integrableOn_Icc (show A N ⊆ Set.Icc 0 1 from Set.inter_subset_left),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [show (∫ θ in (0 : ℝ)..1, F N θ) = _ from orthogonality N, diagonal]
  have h := add_le_add hS hL
  rw [← Finset.sum_add_distrib] at h
  simp_rw [← mul_add, divisor_split] at h
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  linarith only [hM, h, hpos]

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1

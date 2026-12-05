import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2
import Mathlib.NumberTheory.AbelSummation

/-!
The zero angular moment has a direct proof route through the Chebyshev
function for primes congruent to one modulo four. It needs two independent
inputs, the explicit progression estimate of Bennett–Martin–O'Bryant–
Rechnitzer (Theorem 1.2, https://arxiv.org/abs/1802.00085) and the
normalization and variation of the fixed kernel.

The progression theorem has error x/(840 log x) for the usual undoubled
Chebyshev function at x ≥ 8·10⁹, so x/8000 is a weaker bound for the
doubled function. Abel summation supplies the transfer, with margin
1 - 20/8000 > 9963/10000. The other prime powers are nonnegative.

For the kernel input, write K(u) for the weight before division by t,
with u = log(t/(sqrt(2)*Y)). Integrating the series by the beta integral
gives integral K = 1. Positivity of the series coefficients shows K
increases up to u = 0 and then decreases. Thus the weighted variation
is at most integral (|K'| + K) = 2*K(0) + 1. The first six terms and a
geometric tail bound give disk(1) < 32. The first four terms of the Taylor
series give D > 5, and log(2)/2 > 1/4. These imply the stated bound 20.
-/

namespace OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2

open Finset MeasureTheory
open scoped BigOperators Classical

private theorem abelLowerBound {a b : ℝ} (c : ℕ → ℝ) (f : ℝ → ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b))
    (hfa : f a = 0) (hfb : f b = 0)
    (hmain_int : IntegrableOn (fun t => -(t * deriv f t)) (Set.Ioc a b))
    (hvar_int : IntegrableOn (fun t => t * |deriv f t|) (Set.Ioc a b))
    (hmain : (∫ t in Set.Ioc a b, -(t * deriv f t)) = 1)
    (hvar : (∫ t in Set.Ioc a b, t * |deriv f t|) ≤ 20)
    (hbound : ∀ t ∈ Set.Ioc a b, |(∑ n ∈ Icc 0 ⌊t⌋₊, c n) - t| ≤ t / 8000) :
    (9963 / 10000 : ℝ) ≤ ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n := by
  let C (t : ℝ) := ∑ n ∈ Icc 0 ⌊t⌋₊, c n
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf_diff hf_int
  change ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n =
    f b * C b - f a * C a - ∫ t in Set.Ioc a b, deriv f t * C t at hAbel
  rw [hfa, hfb, zero_mul, zero_mul, sub_self, zero_sub, ← integral_neg] at hAbel
  have hCI : IntegrableOn (fun t => -(deriv f t * C t)) (Set.Ioc a b) := by
    exact ((integrableOn_mul_sum_Icc c ha hf_int).mono_set Set.Ioc_subset_Icc_self).neg
  have hvar_div : IntegrableOn (fun t => (t * |deriv f t|) / 8000) (Set.Ioc a b) := by
    rw [show (fun t => (t * |deriv f t|) / 8000) =
        (fun t => (t * |deriv f t|) * (8000 : ℝ)⁻¹) by funext t; rw [div_eq_mul_inv]]
    exact hvar_int.mul_const _
  have hmono : (∫ t in Set.Ioc a b, (-(t * deriv f t)) - (t * |deriv f t|) / 8000) ≤
      ∫ t in Set.Ioc a b, -(deriv f t * C t) := by
    apply integral_mono_ae (hmain_int.sub hvar_div) hCI
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hlt := mul_le_mul_of_nonneg_right (hbound t ht) (abs_nonneg (deriv f t))
    have hz : (C t - t) * deriv f t ≤ (t * |deriv f t|) / 8000 := by
      calc
        _ ≤ |(C t - t) * deriv f t| := le_abs_self _
        _ = |C t - t| * |deriv f t| := abs_mul _ _
        _ ≤ (t / 8000) * |deriv f t| := hlt
        _ = _ := by ring
    change -(t * deriv f t) - (t * |deriv f t|) / 8000 ≤ -(deriv f t * C t)
    nlinarith only [hz]
  rw [integral_sub hmain_int hvar_div, hmain, integral_div] at hmono
  rw [hAbel]
  linarith only [hvar, hmono]

private theorem splitPrimesLower (Y : ℝ) (hY : 2 ≤ Y) (f : ℝ → ℝ)
    (hfb : f (2 * Y) = 0) (hpos : ∀ t ∈ Set.Icc Y (2 * Y), 0 ≤ f t) :
    let A := ((Icc 2 ⌊2 * Y⌋₊) ×ˢ (Icc 1 ⌊2 * Y⌋₊)).filter fun e : ℕ × ℕ =>
      e.1.Prime ∧ Y < (e.1 : ℝ) ^ e.2 ∧ (e.1 : ℝ) ^ e.2 < 2 * Y
    (∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        f n * (if n.Prime ∧ n % 4 = 1 then 2 * Real.log n else 0)) ≤
      ∑ e ∈ A, f ((e.1 ^ e.2 : ℕ) : ℝ) * Real.log e.1 *
        (if e.1 = 2 then 1 else if e.1 % 4 = 1 then 2 else if Even e.2 then 2 else 0) := by
  let A := ((Icc 2 ⌊2 * Y⌋₊) ×ˢ (Icc 1 ⌊2 * Y⌋₊)).filter fun e : ℕ × ℕ =>
    e.1.Prime ∧ Y < (e.1 : ℝ) ^ e.2 ∧ (e.1 : ℝ) ^ e.2 < 2 * Y
  let P : Finset ℕ := (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter fun p : ℕ =>
    (p.Prime ∧ p % 4 = 1) ∧ (p : ℝ) < 2 * Y
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun p => (p, 1), fun _ _ h => congrArg Prod.fst h⟩
  have hY0 : 0 ≤ Y := by linarith
  have hY2 : 0 ≤ 2 * Y := by linarith
  have hsum :
      (∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        f n * (if n.Prime ∧ n % 4 = 1 then 2 * Real.log n else 0)) =
      ∑ p ∈ P, f p * Real.log p * 2 := by
    simp only [P, sum_filter]
    refine sum_congr rfl fun p hp => ?_
    by_cases hsplit : p.Prime ∧ p % 4 = 1
    · by_cases hlt : (p : ℝ) < 2 * Y
      · simp only [hsplit, true_and, hlt, if_true]
        ring
      · have hp' : (p : ℝ) ≤ 2 * Y :=
          (Nat.cast_le.mpr (mem_Ioc.mp hp).2).trans (Nat.floor_le hY2)
        have heq : (p : ℝ) = 2 * Y := hp'.antisymm (le_of_not_gt hlt)
        simp [hsplit, heq, hfb]
    · simp [hsplit]
  have hPA : P.map emb ⊆ A := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_map.mp he
    obtain ⟨hpc, ⟨hpr, _⟩, hup⟩ := mem_filter.mp hp
    obtain ⟨hdown, hpup⟩ := mem_Ioc.mp hpc
    have hlo : Y < (p : ℝ) := (Nat.floor_lt hY0).mp hdown
    have hone : 1 ≤ ⌊2 * Y⌋₊ := by omega
    refine mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hpup⟩, mem_Icc.mpr ⟨le_rfl, hone⟩⟩,
        hpr, ?_, ?_⟩
    · change Y < (p : ℝ) ^ 1
      simpa using hlo
    · change (p : ℝ) ^ 1 < 2 * Y
      simpa using hup
  let g (e : ℕ × ℕ) :=
    f ((e.1 ^ e.2 : ℕ) : ℝ) * Real.log e.1 *
      (if e.1 = 2 then 1 else if e.1 % 4 = 1 then 2 else if Even e.2 then 2 else 0)
  change _ ≤ ∑ e ∈ A, g e
  rw [hsum]
  calc
    _ = ∑ e ∈ P.map emb, g e := by
      rw [sum_map]
      apply sum_congr rfl
      intro p hp
      have hp4 := (mem_filter.mp hp).2.1.2
      have hne : p ≠ 2 := by omega
      change f p * Real.log p * 2 = g (p, 1)
      simp [g, hne, hp4]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hPA
      intro e he _
      obtain ⟨_, hp, hlo, hup⟩ := mem_filter.mp he
      have hfe : 0 ≤ f ((e.1 ^ e.2 : ℕ) : ℝ) := by
        apply hpos
        simpa only [Nat.cast_pow] using (show (e.1 : ℝ) ^ e.2 ∈ Set.Icc Y (2 * Y) from
          ⟨hlo.le, hup.le⟩)
      have hlog : 0 ≤ Real.log (e.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      apply mul_nonneg (mul_nonneg hfe hlog)
      split
      · norm_num
      · split
        · norm_num
        · split <;> norm_num

/-- Explicit Chebyshev estimate for the split primes. -/
def H1 : Prop :=
  ∀ t : ℝ, 8000000000 ≤ t →
    |(∑ p ∈ Icc 0 ⌊t⌋₊, if p.Prime ∧ p % 4 = 1 then 2 * Real.log p else 0) - t| ≤ t / 8000

/-- The fixed normalized radial weight is nonnegative and has bounded
weighted variation on its supporting interval. -/
def H2 : Prop :=
  ∀ Y : ℝ, 8000000000 ≤ Y →
    let h := Real.log 2 / 2
    let b : ℝ := 13 / 2
    let D := (b * Real.cosh b - Real.sinh b) / b ^ 3
    let ρ (t : ℝ) := 1 - (Real.log (t / (Real.sqrt 2 * Y)) / h) ^ 2
    let disk (r : ℝ) := r * ∑' k : ℕ,
      ((b ^ 2 / 4) * r) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
    let f (t : ℝ) := disk (ρ t) / (4 * h * D) / t
    (∀ t ∈ Set.Icc Y (2 * Y), DifferentiableAt ℝ f t) ∧
      IntegrableOn (deriv f) (Set.Icc Y (2 * Y)) ∧
      f Y = 0 ∧ f (2 * Y) = 0 ∧
      (∀ t ∈ Set.Icc Y (2 * Y), 0 ≤ f t) ∧
      IntegrableOn (fun t => -(t * deriv f t)) (Set.Ioc Y (2 * Y)) ∧
      IntegrableOn (fun t => t * |deriv f t|) (Set.Ioc Y (2 * Y)) ∧
      (∫ t in Set.Ioc Y (2 * Y), -(t * deriv f t)) = 1 ∧
      (∫ t in Set.Ioc Y (2 * Y), t * |deriv f t|) ≤ 20

theorem main : H1 → H2 → OMA.R_oeis_a263979_R2_H2_R1_H2_R2.H2 := by
  intro htheta hkernel _ Y hY
  let h := Real.log 2 / 2
  let b : ℝ := 13 / 2
  let D := (b * Real.cosh b - Real.sinh b) / b ^ 3
  let ρ (t : ℝ) := 1 - (Real.log (t / (Real.sqrt 2 * Y)) / h) ^ 2
  let disk (r : ℝ) := r * ∑' k : ℕ,
    ((b ^ 2 / 4) * r) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
  let f (t : ℝ) := disk (ρ t) / (4 * h * D) / t
  let c (p : ℕ) := if p.Prime ∧ p % 4 = 1 then 2 * Real.log p else 0
  obtain ⟨hdiff, hint, hfa, hfb, hpos, hmain_int, hvar_int, hmain, hvar⟩ := hkernel Y hY
  have hlo := abelLowerBound c f (by linarith : 0 ≤ Y) (by linarith : Y ≤ 2 * Y)
    hdiff hint hfa hfb hmain_int hvar_int hmain hvar
    (fun t ht => htheta t (hY.trans ht.1.le))
  have hsum := hlo.trans (splitPrimesLower Y (by linarith) f hfb hpos)
  simpa only [f, Nat.cast_pow] using hsum

end OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2

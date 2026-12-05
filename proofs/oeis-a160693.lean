import OMAStatements.S_oeis_a160693
import Mathlib

namespace OMA.P_oeis_a160693

open Finset intervalIntegral

/-- inner integral of an even power of a difference -/
theorem inner1 (x : ℝ) (k : ℕ) :
    ∫ y in (0 : ℝ)..1, (x - y) ^ (2 * k) = (x ^ (2 * k + 1) - (x - 1) ^ (2 * k + 1)) / (2 * k + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) (fun t : ℝ => t ^ (2 * k)) x
  rw [h, integral_pow]
  push_cast
  ring

theorem outer1 (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (x ^ (2 * k + 1) - (x - 1) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1)
      = 1 / ((2 * (k : ℝ) + 1) * (k + 1)) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h := intervalIntegral.integral_comp_sub_right (a := (0:ℝ)) (b := 1) (fun t : ℝ => t ^ (2 * k + 1)) 1
  rw [h, integral_pow, integral_pow]
  have e : ((-1 : ℝ)) ^ (2 * k + 1 + 1) = 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; simp
  norm_num [e]
  field_simp
  ring

/-- generic step: integrate a finite combination of even powers of x - y over the unit square -/
theorem G {ι : Type} (s : Finset ι) (c : ι → ℝ) (k : ι → ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∑ t ∈ s, c t * (x - y) ^ (2 * k t)
      = ∑ t ∈ s, c t * (1 / ((2 * (k t : ℝ) + 1) * (k t + 1))) := by
  have hin : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, ∑ t ∈ s, c t * (x - y) ^ (2 * k t)
      = ∑ t ∈ s, c t * ((x ^ (2 * k t + 1) - (x - 1) ^ (2 * k t + 1)) / (2 * (k t : ℝ) + 1)) := by
    intro x
    rw [intervalIntegral.integral_finsetSum
      (fun t _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [intervalIntegral.integral_const_mul, inner1]
  simp_rw [hin]
  rw [intervalIntegral.integral_finsetSum
    (fun t _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [intervalIntegral.integral_const_mul, outer1]

/-- the index set -/
def idx (n : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range (n + 1)).sigma (fun i => range (n - i + 1))

def coef (n : ℕ) (t : Σ _ : ℕ, ℕ) : ℝ := (n.choose t.1 : ℝ) * ((n - t.1).choose t.2 : ℝ)

noncomputable def mm (k : ℕ) : ℝ := 1 / ((2 * (k : ℝ) + 1) * (k + 1))

theorem expand (n : ℕ) (a b c : ℝ) :
    (a ^ 2 + b ^ 2 + c ^ 2) ^ n
      = ∑ t ∈ idx n, (coef n t * a ^ (2 * t.1) * b ^ (2 * t.2)) * c ^ (2 * (n - t.1 - t.2)) := by
  rw [idx, Finset.sum_sigma, add_assoc, add_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [coef, ← pow_mul]
  ring

theorem moment_eq (n : ℕ) :
    OMA.S_oeis_a160693.moment n
      = ∑ t ∈ idx n, coef n t * mm t.1 * mm t.2 * mm (n - t.1 - t.2) := by
  unfold OMA.S_oeis_a160693.moment
  simp_rw [expand n]
  simp_rw [G]
  have r1 : ∀ x1 y1 x2 y2 : ℝ,
      ∑ t ∈ idx n, coef n t * (x1 - y1) ^ (2 * t.1) * (x2 - y2) ^ (2 * t.2) *
          (1 / ((2 * ((n - t.1 - t.2 : ℕ) : ℝ) + 1) * (((n - t.1 - t.2 : ℕ) : ℝ) + 1)))
        = ∑ t ∈ idx n, (coef n t * (x1 - y1) ^ (2 * t.1) * mm (n - t.1 - t.2)) *
          (x2 - y2) ^ (2 * t.2) := by
    intro x1 y1 x2 y2
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [mm]; ring
  simp_rw [r1]
  simp_rw [G]
  have r2 : ∀ x1 y1 : ℝ,
      ∑ t ∈ idx n, coef n t * (x1 - y1) ^ (2 * t.1) * mm (n - t.1 - t.2) *
          (1 / ((2 * (t.2 : ℝ) + 1) * ((t.2 : ℝ) + 1)))
        = ∑ t ∈ idx n, (coef n t * mm t.2 * mm (n - t.1 - t.2)) *
          (x1 - y1) ^ (2 * t.1) := by
    intro x1 y1
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [mm]; ring
  simp_rw [r2]
  simp_rw [G]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [mm]; ring

theorem term_eq (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n - i) :
    (n.choose i : ℝ) * ((n - i).choose j : ℝ) * mm i * mm j * mm (n - i - j)
      = (n.factorial : ℝ) * (1 / (((i + 1).factorial : ℝ) * ((j + 1).factorial : ℝ)
          * ((n - i - j + 1).factorial : ℝ)
          * (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1) * (2 * ((n - i - j : ℕ) : ℝ) + 1))) := by
  rw [Nat.cast_choose ℝ hi, Nat.cast_choose ℝ hj]
  simp only [mm, Nat.factorial_succ]
  push_cast
  field_simp

theorem moment_formula (n : ℕ) :
    OMA.S_oeis_a160693.moment n = (n.factorial : ℝ) *
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        1 / (((i + 1).factorial : ℝ) * ((j + 1).factorial : ℝ) * ((n - i - j + 1).factorial : ℝ)
          * (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1) * (2 * ((n - i - j : ℕ) : ℝ) + 1)) := by
  rw [moment_eq, idx, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hi hj
  exact term_eq n i j (by omega) (by omega)

end OMA.P_oeis_a160693

theorem OMA.solution : type_of% @OMA.S_oeis_a160693.main := by
  intro n
  refine ⟨(n.factorial : ℚ) *
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        1 / (((i + 1).factorial : ℚ) * ((j + 1).factorial : ℚ) * ((n - i - j + 1).factorial : ℚ)
          * (2 * (i : ℚ) + 1) * (2 * (j : ℚ) + 1) * (2 * ((n - i - j : ℕ) : ℚ) + 1)), ?_, ?_⟩
  · rw [OMA.P_oeis_a160693.moment_formula]
    push_cast
    rfl
  · exact Rat.num_div_den _

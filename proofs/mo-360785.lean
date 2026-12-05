import OMAStatements.S_mo_360785
import Mathlib
open Finset OMA.S_mo_360785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_360785.main := by
  classical
  intro n hn Ω inst w g hw ht h
  have evalF (f : Patch → ℚ) : (∑ s, w s * ∑ a, f (window (g s) a)) = (n:ℚ)^2 * (∑ p, f p) / 512 := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    have localF (a : Fin n × Fin n) : (∑ s, w s * f (window (g s) a)) = (∑ p, f p) / 512 := by
      calc
        _ = ∑ s, ∑ p : Patch, (if window (g s) a = p then w s else 0) * f p := by simp [ite_mul]
        _ = ∑ p, (∑ s, if window (g s) a = p then w s else 0) * f p := by rw [sum_comm]; simp_rw [sum_mul]
        _ = _ := by simp_rw [h]; rw [← mul_sum]; ring
    simp_rw [localF]
    rw [← Finset.mul_sum]
    simp [pow_two] <;> ring
  have A : (∑ p : Patch, if single p then (1:ℕ) else 0) = 32 := by decide +kernel
  have B : (∑ p : Patch, if rising p then (1:ℕ) else 0) = 4 := by decide +kernel
  have C : (∑ p : Patch, if falling p then (1:ℕ) else 0) = 4 := by decide +kernel
  have conv (f : Patch → Bool) (k : ℕ) (hk : (∑ p, if f p then (1:ℕ) else 0) = k) : (∑ p, if f p then (1:ℚ) else 0) = k := by exact_mod_cast hk
  constructor
  · rw [evalF (fun p => if single p then 1 else 0), conv _ _ A]; field_simp; ring
  · rw [evalF (fun p => (if rising p then 1 else 0) + (if falling p then 1 else 0)), sum_add_distrib, conv _ _ B, conv _ _ C]; field_simp; ring

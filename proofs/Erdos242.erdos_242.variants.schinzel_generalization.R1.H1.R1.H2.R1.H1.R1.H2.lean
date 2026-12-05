import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
The two residue classes come from vantawhiteout's reduction, PR 96988.
Cameron-Lyons also excludes 181 using the divisor 14 in PR 120762.
For the class 361, take x = (p + 14) / 5 and y = (p*x + 1) / 14.
Then 5/p - 1/x = 14/(p*x) splits using denominators y and p*x*y.
-/

private theorem three_units_mod_420 (k : ℕ) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / (420 * k + 361 : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  let p := 420 * k + 361
  let x := 84 * k + 75
  let y := 2520 * k ^ 2 + 4416 * k + 1934
  have hp : 1 < p := by dsimp [p]; omega
  have hx : 0 < x := by dsimp [x]; omega
  have hxy : x < y := by dsimp [x, y]; omega
  have hy : 0 < y := hx.trans hxy
  have hprod : 1 < p * x := hp.trans_le (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hx)
  refine ⟨x, y, p * x * y, hx, hxy, ?_, ?_⟩
  · simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hprod hy
  · change (5 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / ((p * x * y : ℕ) : ℚ)
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
    simp only [Nat.cast_mul]
    field_simp [hpq, hxq, hyq] <;>
      simp only [p, x, y, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> ring

theorem OMA.solution :
    OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1.H2 := by
  refine Filter.Eventually.of_forall ?_
  intro p _ hres hdiv
  rcases hres with h | h
  · exact False.elim (hdiv 14 (by decide) (by omega) (by omega) (by decide))
  · have hp : p = 420 * (p / 420) + 361 := by omega
    rw [hp]
    exact three_units_mod_420 (p / 420)

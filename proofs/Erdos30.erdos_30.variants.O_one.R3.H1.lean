import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R3
import Mathlib

open Filter
open scoped Asymptotics

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R3.H1 := by
  rintro ⟨C, hC⟩
  refine Asymptotics.IsBigO.of_bound ((C : ℝ) + 1) (Eventually.of_forall fun N => ?_)
  obtain ⟨h1, h2⟩ := hC N
  have s1 : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have s2 : Real.sqrt (N : ℝ) < ((Nat.sqrt N : ℕ) : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have h1' : (Erdos30.h N : ℝ) ≤ (Nat.sqrt N : ℝ) + C := by exact_mod_cast h1
  have h2' : (Nat.sqrt N : ℝ) ≤ (Erdos30.h N : ℝ) + C := by exact_mod_cast h2
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
  constructor <;> linarith

import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2
import Mathlib

-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H2: hypothesis H2 of
-- reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2

/-- Pairwise coprimality over the integers forces the iterated gcd to be one.

Each pairwise coprime pair has gcd one, and the gcd of one with any integer is one,
so the primitive condition of the (5,5,3) Beal leaf is discharged once the three
pairwise coprimalities are known. -/
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H2 := by
  intro x y z hxy hxz hyz
  have h1 : (Int.gcd x y : ℤ) = 1 := by
    exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp hxy
  rw [h1]
  have h2 : Int.gcd (1 : ℤ) z = 1 := Int.gcd_one_left z
  exact_mod_cast h2

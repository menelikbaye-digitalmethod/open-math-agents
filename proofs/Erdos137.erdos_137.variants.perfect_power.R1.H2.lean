import OMAReductions.R_Erdos137_erdos_137_variants_perfect_power_R1

/-! Bertrand's postulate isolates a prime factor that occurs just once.
The argument follows @Halldon (#2269) and @bigdegenenergy (#19820). -/

open Finset

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_perfect_power_R1.H2 := by
  intro k n hk noLargePrime
  obtain ⟨p, prime, lower, upper⟩ := Nat.bertrand ((n + k) / 2) (by omega)
  have : p < k := by grind
  refine ⟨p, prime, ?_⟩
  rw [Nat.factorization_prod_apply (by grind),
    sum_eq_single_of_mem p (by simp; omega), prime.factorization_self]
  intro m member different
  apply Nat.factorization_eq_zero_of_not_dvd
  rintro ⟨_ | _ | _, rfl⟩ <;> simp_all [Nat.mul_succ]
  omega

import OMAReductions.R_Erdos647_erdos_647_variants_lim_R1
import Mathlib

/-!
For n ≥ N the witness m < n gives a term of the finite supremum that is at least M, since
σ 0 m is the number of divisors of m.
-/

open Filter ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R1.H1 := by
  intro h
  rw [tendsto_atTop]
  intro M
  obtain ⟨N, hN⟩ := h M
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨m, hm, hle⟩ := hN n hn
  have hbdd : BddAbove (Set.range fun m : Fin n => σ 0 (m : ℕ) + (m : ℕ) - n) :=
    (Set.finite_range _).bddAbove
  refine le_trans ?_ (le_ciSup hbdd ⟨m, hm⟩)
  simp only [ArithmeticFunction.sigma_zero_apply]
  omega

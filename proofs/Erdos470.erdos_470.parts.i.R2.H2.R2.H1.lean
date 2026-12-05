import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R2
import Mathlib

-- Step Erdos470.erdos_470.parts.i.R2.H2.R2.H1
-- Credit: @soumynona-dev
--
-- A divisor of n is coprime to M whenever n is, and a positive summand is at
-- most the sum. So every divisor in a subsum of E lies in 0..E and is coprime to M.

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H1 := by
  intro n M E hcop S hsub hsum d hd
  have hdvd : d ∈ n.divisors := hsub hd
  have hdiv : d ∣ n := Nat.dvd_of_mem_divisors hdvd
  have hle : d ≤ E := by
    have hterm : d ≤ ∑ i ∈ S, i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
    simpa [hsum] using hterm
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [Finset.mem_range]
    omega
  · exact Nat.Coprime.coprime_dvd_left hdiv hcop

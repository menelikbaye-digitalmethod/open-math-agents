import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1
import Mathlib

open Finset
/-! Each `x` has a prime `x ^ 2 + d` with `d ≤ 200`: since `x ^ 2 + d < 2501 ^ 2`, it is prime as soon as it is
coprime to `2500 !`, which one `decide +kernel` checks with GMP-backed `Nat.gcd`. -/

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1.H1 := by
  have h : (List.range' 1001 1500).all (fun x => (List.range' 1 200).any fun d => Nat.gcd (x ^ 2 + d) (Nat.factorial 2500) == 1) = true := by
    decide +kernel
  intro x h0 _ h2
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range'_1, beq_iff_eq] at h
  obtain ⟨d, hd, hg⟩ := h x (by omega)
  have h3 : x ^ 2 + d < 2501 * 2501 := by nlinarith
  have h4 : 1 < x ^ 2 + d := by nlinarith
  refine ⟨x ^ 2 + d, Finset.mem_Ioo.2 ⟨by omega, by nlinarith⟩, ?_⟩
  generalize x ^ 2 + d = p at *
  by_contra hp
  have hm := Nat.minFac_prime h4.ne'
  have h5 := Nat.minFac_sq_le_self (by omega) hp
  have h6 : p.minFac ≤ 2500 := by nlinarith
  exact hm.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hg (Nat.minFac_dvd _) (Nat.dvd_factorial hm.pos h6))

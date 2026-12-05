import OMAStatements.S_mo_512538
import Mathlib

open OMA.S_mo_512538

theorem OMA.solution : type_of% @OMA.S_mo_512538.main := by
  intro p hp
  have h : Candidates p ⊆ Set.Icc (-(4*(p : ℤ))) (-1) := by
    intro D hD
    obtain ⟨hd,t,v,he⟩ := hD
    have hv : v ≠ 0 := by
      intro hz
      subst v
      have ht : t^2 = 4*(p : ℤ) := by linarith
      rcases Int.even_or_odd t with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · have hk2 : k^2 = (p : ℤ) := by nlinarith
        have hh : k.natAbs ^ 2 = p := by simpa using congrArg Int.natAbs hk2
        exact (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨k, by nlinarith⟩
      · have : 4 * (k*k + k - (p : ℤ)) = -1 := by nlinarith
        omega
    have hsq : 1 ≤ v^2 := by
      have := sq_pos_of_ne_zero hv
      omega
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ v^2 - 1 by omega) (show 0 ≤ -D by omega), sq_nonneg t]
    · omega
  exact ⟨h, Set.finite_Icc _ _ |>.subset h⟩

import OMAStatements.S_oeis_a248006
import Mathlib

open Nat

-- The totient gcd identity for n and n gives the exact totient of n squared.
theorem OMA.solution : type_of% @OMA.S_oeis_a248006.main := by
  intro n hn
  have h : (n * n).totient = n.totient * n :=
    Nat.eq_of_mul_eq_mul_left (totient_pos.mpr (show 0 < n by omega))
      (by simpa [gcd_self, mul_assoc] using totient_gcd_mul_totient_mul n n)
  obtain ⟨k, hk⟩ := totient_even hn
  have hm : n ∈ {m : ℕ | 0 < m ∧ m + n ∣ (m * n).totient} :=
    ⟨by omega, k, by rw [h, hk]; ring⟩
  exact ⟨⟨n, hm⟩, Nat.sInf_le hm⟩

import OMAStatements.S_oeis_a260119
import Mathlib

/-! The set is nonempty (it contains `2 ^ n - 1`), so `a n` lies in it. If `a n = j + j`, then
`(j + j) ^ n = 2 ^ n * j ^ n ≡ j ^ n` modulo `2 ^ n - 1`, so the smaller `j` lies in it too. -/

open OMA.S_oeis_a260119 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260119.main := by
  intro n hn
  have p : ∀ j, 0 < j → 1 ≤ j ^ n := fun j h => Nat.one_le_pow _ _ h
  have h2 := Nat.one_lt_two_pow (by omega : n ≠ 0)
  obtain ⟨hk, hc⟩ : a n ∈ {k | 0 < k ∧ Nat.Coprime (2 ^ n - 1) (k ^ n - 1)} :=
    Nat.sInf_mem ⟨2 ^ n - 1, by omega, ((Nat.coprime_self_sub_right (p _ (by omega))).2
      (Nat.coprime_one_right _)).coprime_dvd_left (dvd_pow_self _ (by omega))⟩
  by_contra ho
  obtain ⟨j, e⟩ := Nat.not_odd_iff_even.1 ho
  refine Nat.notMem_of_lt_sInf (by omega : j < a n) ⟨by omega, ?_⟩
  have q : (j + j) ^ n - 1 ≡ j ^ n - 1 [MOD 2 ^ n - 1] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (p _ (by omega)), Nat.sub_add_cancel (p _ (by omega)), ← two_mul,
      mul_pow]
    simpa using (Nat.modEq_sub h2.le).mul_right (j ^ n)
  rwa [Nat.Coprime, Nat.gcd_comm, ← q.gcd_eq, Nat.gcd_comm, ← e]

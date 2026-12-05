import OMAStatements.S_mo_503764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503764.main := by
  intro p hp
  haveI := Fact.mk hp
  have h2 := hp.two_le
  have hk : ∀ k ∈ Finset.Ico 1 p, ((k ^ (p - 1) : ℕ) : ZMod p) = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Nat.cast_pow]
    apply ZMod.pow_card_sub_one_eq_one
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hz : ((1 + ∑ k ∈ Finset.Ico 1 p, k ^ (p - 1) : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Finset.sum_congr rfl hk, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one]
    ring
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 hz)

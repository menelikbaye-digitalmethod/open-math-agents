import OMAStatements.S_mo_338256
import Mathlib

-- If n ∣ m then g^m = 1 since g^n = 1 in a group of order n. Conversely the cyclic group
-- Multiplicative (ZMod n) has an element of order n, so g^m = 1 forces n ∣ m.

open OMA.S_mo_338256 in
theorem OMA.solution : type_of% @OMA.S_mo_338256.main := by
  intro m n hn
  constructor
  · intro h
    haveI : NeZero n := ⟨hn.ne'⟩
    have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by simp
    have := h (Multiplicative (ZMod n)) hcard (Multiplicative.ofAdd 1)
    have hord : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one this
  · rintro ⟨k, rfl⟩ G _ _ hG g
    rw [pow_mul, ← hG, pow_card_eq_one, one_pow]

import OMAStatements.S_mo_227716
import Mathlib

namespace OMA.A_mo_227716

open OMA.S_mo_227716

lemma pent_ge (n : ℕ) (h : 15 ≤ n) : 330 ≤ pent n := by
  unfold pent
  have : 15 * (3 * 15 - 1) ≤ n * (3 * n - 1) := Nat.mul_le_mul h (by omega)
  omega

lemma finite_check : ∀ N ∈ Finset.range 15, ∀ m ∈ Finset.range 15, 1 ≤ N → 1 ≤ m →
    pent m = pent N + pent (N + 1) + pent (N + 2) + pent (N + 3) → 330 ≤ pent m := by
  decide +kernel

end OMA.A_mo_227716

open OMA.S_mo_227716 in
theorem OMA.solution : type_of% @OMA.S_mo_227716.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro N m hN hm h
  by_contra hlt
  push_neg at hlt
  have hm' : m < 15 := by
    by_contra hh
    have := OMA.A_mo_227716.pent_ge m (by omega)
    omega
  have hN' : N < 15 := by
    by_contra hh
    have := OMA.A_mo_227716.pent_ge N (by omega)
    omega
  exact absurd (OMA.A_mo_227716.finite_check N (Finset.mem_range.2 hN') m
    (Finset.mem_range.2 hm') hN hm h) (by omega)

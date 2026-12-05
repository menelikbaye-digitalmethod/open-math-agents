import OMAStatements.S_mo_231449
import Mathlib

open Equiv in
theorem OMA.aux231449 {n : ℕ} (σ : Perm (Fin n)) (hσ : σ ^ 2 = 1) (h1 : σ ≠ 1) :
    Perm.sign (Equiv.mulLeft σ) = (-1) ^ ((Nat.factorial n) / 2) := by
  have h2 : (Equiv.mulLeft σ) ^ 2 = 1 := by
    rw [pow_two, ← Equiv.mulLeft_mul, ← pow_two, hσ]; ext x; simp
  rw [Perm.sign_of_pow_two_eq_one h2]
  have hfix : Fintype.card (Function.fixedPoints (Equiv.mulLeft σ)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨x, hx⟩
    apply h1
    have : σ * x = x := hx
    simpa using this
  rw [hfix, Nat.sub_zero, Fintype.card_perm, Fintype.card_fin]

open Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_231449.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn g
    have hev : Even ((Nat.factorial n) / 2) := by
      have h4 : 4 ∣ Nat.factorial n := by
        have := Nat.factorial_dvd_factorial hn
        exact (show (4:ℕ) ∣ Nat.factorial 4 by decide).trans this
      obtain ⟨k, hk⟩ := h4
      refine ⟨k, ?_⟩
      rw [hk]; omega
    induction g using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [Equiv.mulLeft_mul, map_mul, ih, mul_one,
        OMA.aux231449 _ (by rw [pow_two, Equiv.swap_mul_self]) (by simpa using hxy), hev.neg_one_pow]
  · rw [OMA.aux231449 _ (by rw [pow_two, Equiv.swap_mul_self]) (by decide)]; decide
  · rw [OMA.aux231449 _ (by rw [pow_two, Equiv.swap_mul_self]) (by decide)]; decide


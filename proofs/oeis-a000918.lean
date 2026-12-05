import OMAStatements.S_oeis_a000918

-- First proof: @oh-meh. Statement: @rabdelaal.
open Nat

private theorem val (m : ℕ) : (catalan m).factorization 2 + 1 = (digits 2 (m+1)).sum := by
  have eq : catalan m * (m+1).factorial * m.factorial = (2*m).factorial := by
    rw [factorial_succ, ← mul_assoc (catalan m), mul_comm (catalan m) (m+1),
      succ_mul_catalan_eq_centralBinom, centralBinom_eq_two_mul_choose]
    simpa [two_mul] using add_choose_mul_factorial_mul_factorial m m
  have nz : catalan m ≠ 0 := by
    intro h
    exact factorial_ne_zero _ (by simpa [h] using eq.symm)
  have v := congrArg (fun z : ℕ => z.factorization 2) eq
  simp [nz, factorial_ne_zero, factorization_factorial_mul prime_two] at v
  have h := sub_one_mul_factorization_factorial (n := m+1) prime_two
  have b := digit_sum_le 2 (m+1)
  simp only [Nat.reduceSub, one_mul] at h
  omega

-- A bit list of weight s represents at least 2^s-1, even with leading zeros.
private theorem minBits (L : List ℕ) (h : ∀ d ∈ L, d < 2) : 2^L.sum ≤ ofDigits 2 L + 1 := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hb := h d (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    rcases (show d=0 ∨ d=1 by omega) with rfl | rfl <;>
      simp [ofDigits_cons, pow_add] <;> omega

private theorem witness (n : ℕ) : (digits 2 (2^n-1)).sum = n := by
  have e : ofDigits 2 (List.replicate n 1) + 1 = 2^n := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ofDigits_cons, pow_succ]; omega
  have h := sum_digits_ofDigits_eq_sum (by decide : 1 < 2)
    (L := List.replicate n 1) (l := n) (by simp)
  rw [show ofDigits 2 (List.replicate n 1) = 2^n-1 by omega] at h
  simpa using h

theorem OMA.solution : type_of% @OMA.S_oeis_a000918.main := by
  intro n hn
  have hp : 2 ≤ 2^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  symm
  apply IsLeast.csInf_eq
  constructor
  · have h := val (2^n-2)
    rw [show 2^n-2+1=2^n-1 by omega, witness] at h
    exact show (catalan (2^n-2)).factorization 2 = n-1 by omega
  · intro m hm
    have h := val m
    change (catalan m).factorization 2 = n-1 at hm
    have s : (digits 2 (m+1)).sum = n := by omega
    have b := minBits (digits 2 (m+1)) (fun _ => digits_lt_base (by decide))
    rw [s, ofDigits_digits] at b
    omega

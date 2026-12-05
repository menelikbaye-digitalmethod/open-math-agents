import OMAStatements.S_oeis_a105752

/-! The two parity sums obey a coupled recurrence. They coincide already at n=2,
so from then on their common value satisfies the factorial recurrence. -/

namespace OMA.S_oeis_a105752
open Finset Nat

private def parity (n b : ℕ) : ℕ := ∑ k ∈ range (n+1), stirlingFirst n (2*k+b)

private theorem evenStep (n : ℕ) :
    parity (n+1) 0 = n * parity n 0 + parity n 1 := by
  have h : (∑ k ∈ range (n+1), stirlingFirst n (2*(k+1))) + stirlingFirst n 0 = parity n 0 := by
    unfold parity
    simp only [add_zero]
    rw [sum_range_succ' (fun k => stirlingFirst n (2*k)) n, sum_range_succ _ n,
      stirlingFirst_eq_zero_of_lt (show n < 2*(n+1) by omega), add_zero]
  have h0 : n * stirlingFirst n 0 = 0 := by cases n <;> simp
  rw [← h, mul_add, h0, add_zero]
  unfold parity
  rw [sum_range_succ' _ (n+1), mul_sum, ← sum_add_distrib]
  simp only [add_zero, mul_zero, stirlingFirst_succ_zero]
  apply sum_congr rfl
  intro k _
  rw [show 2*(k+1)=2*k+1+1 by omega, stirlingFirst_succ_succ]

private theorem oddStep (n : ℕ) :
    parity (n+1) 1 = n * parity n 1 + parity n 0 := by
  unfold parity
  rw [sum_range_succ _ (n+1), stirlingFirst_eq_zero_of_lt (show n+1 < 2*(n+1)+1 by omega), add_zero,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => stirlingFirst_succ_succ n (2*k)

private theorem both (n : ℕ) :
    2 * parity (n+2) 0 = (n+2).factorial ∧ parity (n+2) 1 = parity (n+2) 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2 * parity (n+2+1) 0 = (n+2+1).factorial ∧
      parity (n+2+1) 1 = parity (n+2+1) 0
    rw [evenStep (n+2), oddStep (n+2), ih.2, factorial_succ]
    constructor
    · rw [← ih.1]; ring
    · ring

private theorem sign (n : ℕ) :
    (∑ k ∈ range (n+1), stirling1 n (2*k)) = (-1)^n * (parity n 0 : ℤ) := by
  rw [parity, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rcases le_or_gt (2*k) n with h | h
  · have e : (-1:ℤ)^n = (-1)^(n-2*k) := by
      conv_lhs => rw [← Nat.sub_add_cancel h]
      simp [pow_add,pow_mul]
    simp [stirling1,e]
  · simp [stirling1,stirlingFirst_eq_zero_of_lt h]

theorem result : type_of% @main := by
  intro n
  rcases n with _ | _ | n
  · decide
  · decide
  · rw [sign, a, if_neg (by omega : ¬ n+1+1 ≤ 1), zero_add]
    have e : 2 * (parity (n+2) 0 : ℤ) = ((n+2).factorial : ℤ) := by exact_mod_cast (both n).1
    change ((n+2).factorial : ℤ) * (-1)^(n+2) / 2 = _
    rw [← e]
    rw [show 2 * (parity (n+2) 0 : ℤ) * (-1)^(n+2) =
      ((-1)^ (n+2) * (parity (n+2) 0 : ℤ)) * 2 by ring]
    simp

end OMA.S_oeis_a105752

theorem OMA.solution : type_of% @OMA.S_oeis_a105752.main := OMA.S_oeis_a105752.result

import OMAStatements.S_oeis_a133307
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
The Narayana sum is a coefficient of a power of \(1+13X+42X^2\).
A single Euler-derivative identity gives the recurrence on those coefficients.
-/

namespace OMA.S_oeis_a133307

open Finset Polynomial

private abbrev R := ℚ[X]

private noncomputable def P : R := 1+13*Polynomial.X+42*Polynomial.X^2

private noncomputable def J (u : ℚ) : R := Polynomial.C u*Polynomial.X+1

private theorem j_coeff (u : ℚ) (n k : ℕ) :
    (J u^n).coeff k=u^k*(n.choose k : ℚ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ' (J u),show J u*J u^n = Polynomial.C u*Polynomial.X*J u^n+J u^n by
      nth_rw 1 [J]
      rw [add_mul,one_mul],coeff_add,mul_assoc,coeff_C_mul]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_X_mul,ih,ih,Nat.choose_succ_succ,pow_succ]
      push_cast
      ring

private theorem a_coeff (n : ℕ) (hn : 1≤n) :
    (n:ℚ)*a n=7*(P^n).coeff (n-1) := by
  have hp : P=J 6*J 7 := by
    unfold P J
    simp only [map_ofNat]
    ring
  rw [a,if_neg (by omega),show (n:ℚ) *
    ((∑ i ∈ range n, (n.choose i:ℚ)*(n.choose (i+1):ℚ)*6^i*7^(n-i))/(n:ℚ)) =
      ∑ i ∈ range n, (n.choose i:ℚ)*(n.choose (i+1):ℚ)*6^i*7^(n-i) by
        have hn' : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by omega)
        field_simp, hp,mul_pow,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (J 6^n).coeff i*(J 7^n).coeff j),
    show (n-1).succ=n by omega,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hb : n-1-i≤n := by omega
  simp only [j_coeff]
  rw [←Nat.choose_symm hb,show n-(n-1-i)=i+1 by omega,
    show n-i=(n-1-i)+1 by omega,pow_succ (7:ℚ)]
  ring

private theorem euler_zero (f : R) (k : ℕ) :
    (Polynomial.X*derivative f-Polynomial.C (k:ℚ)*f).coeff k=0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
    push_cast
    ring


private theorem recurrence_shifted (m : ℕ) :
    ((m : ℚ) + 4) * a (m + 3) - 13 * (2 * (m : ℚ) + 5) * a (m + 2) +
      ((m : ℚ) + 1) * a (m + 1) = 0 := by
  let Q : R := -C ((m : ℚ) + 4) - 13 * X + C (42 * ((m : ℚ) + 2)) * X ^ 2
  let g := Q * P ^ (m + 2)
  have hpoly :
      X * derivative g - C ((m : ℚ) + 2) * g =
        C (((m : ℚ) + 4) * ((m : ℚ) + 2)) * P ^ (m + 3) -
          C (13 * (2 * (m : ℚ) + 5) * ((m : ℚ) + 3)) * (X * P ^ (m + 2)) +
          C (((m : ℚ) + 2) * ((m : ℚ) + 3)) * (X ^ 2 * P ^ (m + 1)) := by
    unfold g
    rw [derivative_mul, derivative_pow_succ, pow_add P m 3, pow_add P m 2, pow_add P m 1]
    simp only [P, Q, derivative_neg, derivative_C,
      derivative_mul, derivative_pow, derivative_one, derivative_ofNat, derivative_X,
      map_add, map_mul, map_sub, map_one, map_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have he := euler_zero g (m + 2)
  rw [Nat.cast_add, Nat.cast_ofNat, hpoly] at he
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul] at he
  have h1 := a_coeff (m + 1) (by omega)
  have h2 := a_coeff (m + 2) (by omega)
  have h3 := a_coeff (m + 3) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.add_sub_cancel,
    show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] at h1 h2 h3
  apply mul_left_cancel₀ (show ((m : ℚ) + 2) * ((m : ℚ) + 3) ≠ 0 by positivity)
  linear_combination 7 * he + ((m : ℚ) + 4) * ((m : ℚ) + 2) * h3 -
    13 * (2 * (m : ℚ) + 5) * ((m : ℚ) + 3) * h2 + ((m : ℚ) + 2) * ((m : ℚ) + 3) * h1

end OMA.S_oeis_a133307

open OMA.S_oeis_a133307 in
theorem OMA.solution : type_of% @OMA.S_oeis_a133307.main := by
  intro n hn
  by_cases h : n = 2
  · subst n
    decide +kernel
  · let m := n - 3
    have hm : n = m + 3 := by omega
    rw [hm, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      Nat.cast_add, Nat.cast_ofNat]
    linear_combination recurrence_shifted m



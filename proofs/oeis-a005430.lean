import OMAStatements.S_oeis_a005430
import Mathlib.Tactic

/-! A shorter form of @KoaOkano's coefficient proof. Both marked sums use
the same identity for a binomial coefficient multiplied by its index. -/

open OMA.S_oeis_a005430 Finset Polynomial

namespace AperyMotzkin

private lemma lifted (p w : ℤ[X]) (c : ℤ) (m : ℕ) :
    (p*(w+C c*X)^m).coeff m =
      ∑ j ∈ range (m+1), (m.choose j : ℤ)*c^(m-j)*(p*w^j).coeff j := by
  rw [add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ m := by have := mem_range.mp hj; omega
  have rearrange : p * (w^j * (C c * X)^(m-j) * (m.choose j : ℤ[X])) =
      C ((m.choose j : ℤ)*c^(m-j)) * ((p*w^j)*X^(m-j)) := by
    simp only [mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [rearrange, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), show m-(m-j) = j by omega]

private lemma evenCoe (j d : ℕ) :
    (((1+X^2)^j : ℤ[X]).coeff d) = if 2 ∣ d then (j.choose (d/2) : ℤ) else 0 := by
  have e : (1+X^2)^j = expand ℤ 2 ((1+X)^j : ℤ[X]) := by simp [expand_X]
  rw [e, coeff_expand (by decide : 0 < 2), coeff_one_add_X_pow]

private lemma middle (j : ℕ) :
    (((1+X)*(1+X^2)^j : ℤ[X]).coeff j) = (j.choose (j/2) : ℤ) := by
  cases j with
  | zero => simp
  | succ m =>
    rw [add_mul, one_mul, coeff_add, coeff_X_mul, evenCoe, evenCoe]
    by_cases h : 2 ∣ m+1
    · have k : ¬ 2 ∣ m := by omega
      simp [h,k]
    · have k : 2 ∣ m := by omega
      simp [h,k,show m/2 = (m+1)/2 by omega]

private lemma firstCoe (j : ℕ) :
    (((1+X)*((1+X)^2)^j : ℤ[X]).coeff j) = ((2*j+1).choose j : ℤ) := by
  rw [← pow_mul, ← pow_succ', coeff_one_add_X_pow]

private lemma identity (m : ℕ) :
    (∑ j ∈ range (m+1), (m.choose j : ℤ)*(-1 : ℤ)^(m-j)*((2*j+1).choose j : ℤ)) =
      ∑ j ∈ range (m+1), (m.choose j : ℤ)*(j.choose (j/2) : ℤ) := by
  have lhs := lifted (1+X) ((1+X)^2) (-1) m
  have rhs := lifted (1+X) (1+X^2) 1 m
  simp only [firstCoe] at lhs
  simp only [middle, one_pow, mul_one] at rhs
  have same : ((1+X)^2 + C (-1)*X : ℤ[X]) = (1+X^2)+C 1*X := by simp; ring
  rw [← lhs, same, rhs]

private lemma central (j : ℕ) : ((2*(j+1)).choose (j+1) : ℤ) = 2*((2*j+1).choose j : ℤ) := by
  have h : (2*(j+1)).choose (j+1) = 2*(2*j+1).choose j := by
    rw [show 2*(j+1) = (2*j+1)+1 by omega, Nat.choose_succ_succ, Nat.choose_symm_half]
    omega
  exact_mod_cast h

private lemma weightedSum (m : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ range (m + 2), (j : ℤ) * ((m + 1).choose j : ℤ) * f j) =
      ((m : ℤ) + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℤ) * f (j + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro j _
  have h : ((m : ℤ) + 1) * (m.choose j : ℤ) =
      ((m + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m j
  push_cast
  linear_combination -f (j + 1) * h

private lemma reflected (m : ℕ) :
    (∑ j ∈ range (m + 1), (m.choose j : ℤ) * ((m - j).choose ((m - j) / 2) : ℤ)) =
      ∑ j ∈ range (m + 1), (m.choose j : ℤ) * (j.choose (j / 2) : ℤ) := by
  calc
    _ = ∑ j ∈ range (m + 1), (m.choose (m - j) : ℤ) *
          ((m - j).choose ((m - j) / 2) : ℤ) := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hj))]
    _ = _ := by simpa only [Nat.add_sub_cancel] using
      sum_range_reflect (fun j => (m.choose j : ℤ) * (j.choose (j / 2) : ℤ)) (m + 1)

end AperyMotzkin

open AperyMotzkin in
theorem OMA.solution : type_of% @OMA.S_oeis_a005430.main := by
  intro n
  cases n with
  | zero => simp [a, A132894]
  | succ m =>
    simp only [a, A132894]
    have signed :
        (∑ j ∈ range (m + 2), (-1 : ℤ) ^ (m + 1 - j) * ((m + 1).choose j : ℤ) *
          ((j : ℤ) * ((2 * j).choose j : ℤ))) =
          ∑ j ∈ range (m + 2), (j : ℤ) * ((m + 1).choose j : ℤ) *
            ((-1 : ℤ) ^ (m + 1 - j) * ((2 * j).choose j : ℤ)) := by
      apply sum_congr rfl
      intro j _
      ring
    rw [signed, weightedSum, weightedSum]
    simp only [Nat.succ_sub_succ_eq_sub]
    have signedCoeff :
        (∑ j ∈ range (m + 1), (m.choose j : ℤ) * ((-1 : ℤ) ^ (m - j) *
          ((2 * (j + 1)).choose (j + 1) : ℤ))) =
          2 * ∑ j ∈ range (m + 1), (m.choose j : ℤ) * (j.choose (j / 2) : ℤ) := by
      rw [← identity m, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [central]
      ring
    rw [signedCoeff, reflected]
    ring

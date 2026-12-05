import OMAStatements.S_oeis_a121782
import Mathlib

/-!
OEIS A121782. With `3 Σ_{j<N} (2j - c)^2 = 2(N-1)N(2N-1) - 6cN(N-1) + 3Nc^2` (induction on `N`)
one gets `3 side a = a(a+1)(a+2)`. Then `3 moment (i+1) (n-(i+1))` does not depend on `i`: for
`n = m + 2` it is `m^4 + 8m^3 + 26m^2 + 40m + 24 = (m+2)^2 (m^2+4m+6)`, so
`3 a(m+2) = (m+1)(m+2)^2((m+2)^2+2)`, the closed form. A degree-5 polynomial has vanishing sixth
difference, which gives the coefficients of `(1-x)^6` times the generating series for `n ≥ 6`;
the first six are computed from the closed form.
-/

namespace OMA.A121782

open OMA.S_oeis_a121782

lemma sq_sum (c : ℤ) (N : ℕ) :
    3 * ∑ j ∈ Finset.range N, (2 * (j : ℤ) - c) ^ 2 =
      2 * ((N : ℤ) - 1) * N * (2 * N - 1) - 6 * c * N * (N - 1) + 3 * N * c ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma side3 (a : ℕ) : 3 * side a = (a : ℤ) * (a + 1) * (a + 2) := by
  unfold side
  rw [sq_sum]
  push_cast
  ring

lemma term (i m : ℕ) (h : i ≤ m) :
    3 * moment (i + 1) (m + 2 - (i + 1)) = (m : ℤ) ^ 4 + 8 * m ^ 3 + 26 * m ^ 2 + 40 * m + 24 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = i + j := ⟨m - i, by omega⟩
  rw [show i + j + 2 - (i + 1) = j + 1 by omega]
  unfold moment
  have h1 := side3 (i + 1)
  have h2 := side3 (j + 1)
  push_cast at h1 h2 ⊢
  linear_combination ((i : ℤ) + 1 + (j + 1)) * h1 + ((i : ℤ) + 1 + (j + 1)) * h2

lemma closed (n : ℕ) : 3 * a n = (n : ℤ) ^ 2 * (n - 1) * (n ^ 2 + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    unfold a
    rw [show m + 2 - 1 = m + 1 by omega, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i hi => term i m (by simp at hi; omega))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

lemma a0 : a 0 = 0 := by have := closed 0; norm_num at this; linarith
lemma a1 : a 1 = 0 := by have := closed 1; norm_num at this; linarith
lemma a2 : a 2 = 8 := by have := closed 2; norm_num at this; linarith
lemma a3 : a 3 = 66 := by have := closed 3; norm_num at this; linarith
lemma a4 : a 4 = 288 := by have := closed 4; norm_num at this; linarith
lemma a5 : a 5 = 900 := by have := closed 5; norm_num at this; linarith

lemma big (k : ℕ) : productCoeff (k + 6) = 0 := by
  show (if 0 ≤ k + 6 then a (k + 6 - 0) else 0) - 6 * (if 1 ≤ k + 6 then a (k + 6 - 1) else 0) +
      15 * (if 2 ≤ k + 6 then a (k + 6 - 2) else 0) - 20 * (if 3 ≤ k + 6 then a (k + 6 - 3) else 0) +
      15 * (if 4 ≤ k + 6 then a (k + 6 - 4) else 0) - 6 * (if 5 ≤ k + 6 then a (k + 6 - 5) else 0) +
      (if 6 ≤ k + 6 then a (k + 6 - 6) else 0) = 0
  rw [if_pos (show 0 ≤ k + 6 by omega), if_pos (show 1 ≤ k + 6 by omega),
    if_pos (show 2 ≤ k + 6 by omega), if_pos (show 3 ≤ k + 6 by omega),
    if_pos (show 4 ≤ k + 6 by omega), if_pos (show 5 ≤ k + 6 by omega),
    if_pos (show 6 ≤ k + 6 by omega)]
  rw [show k + 6 - 0 = k + 6 by omega, show k + 6 - 1 = k + 5 by omega,
    show k + 6 - 2 = k + 4 by omega, show k + 6 - 3 = k + 3 by omega,
    show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega,
    show k + 6 - 6 = k by omega]
  have c0 := closed (k + 6)
  have c1 := closed (k + 5)
  have c2 := closed (k + 4)
  have c3 := closed (k + 3)
  have c4 := closed (k + 2)
  have c5 := closed (k + 1)
  have c6 := closed k
  push_cast at c0 c1 c2 c3 c4 c5 c6
  have H : 3 * (a (k + 6) - 6 * a (k + 5) + 15 * a (k + 4) - 20 * a (k + 3) + 15 * a (k + 2) -
      6 * a (k + 1) + a k) = 0 := by
    linear_combination c0 - 6 * c1 + 15 * c2 - 20 * c3 + 15 * c4 - 6 * c5 + c6
  omega

end OMA.A121782

open OMA.S_oeis_a121782 OMA.A121782 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121782.main := by
  refine ⟨closed, fun n => ?_⟩
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [productCoeff, numerator, a0, a1, a2, a3, a4, a5]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    rw [big]
    simp [numerator]

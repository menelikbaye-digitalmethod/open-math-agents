import OMAStatements.S_oeis_a101481
import Mathlib

/-!
# OEIS A101481: column 0 of the triangle T (row n = row n-1 of T^(n-1) followed by 1) equals the conjectured nested sums

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Leading blocks of a lower triangular matrix are compatible with powers, so one may work in any large
enough block M. Write M = I + S with S strictly lower triangular; the defining rule says S(d, j) =
(M^(d-1))(d-1, j) for d >= 1. Expanding M^(r+1) = (I + S) M^r gives, for d >= 1, (M^(r+1))(d,0) =
(M^r)(d,0) + (M^(r+d-1))(d-1,0). With F_d(r) = (M^r)(d,0): F_0 = 1, F_d(0) = 0 for d >= 1, so F_d(R)
= sum_{i<R} F_(d-1)(i+d-1), which is the recursion defining the nested sums. Finally a(n) =
(M^(n-1))(n-1,0) = F_(n-1)(n-1). The four displayed formulas are the cases n = 2..5 after shifting
each index by one.
-/

open OMA.S_oeis_a101481

namespace OMA.A101481Proof

-- The four blocks of the extension defining the triangle.
lemma triangle_castSucc_castSucc (n : ℕ) (i j : Fin (n + 1)) :
    triangle (n + 1) i.castSucc j.castSucc = triangle n i j := by
  simp [triangle, i.isLt, j.isLt]

lemma triangle_castSucc_last (n : ℕ) (i : Fin (n + 1)) :
    triangle (n + 1) i.castSucc (Fin.last (n + 1)) = 0 := by
  simp [triangle, i.isLt]

lemma triangle_last_castSucc (n : ℕ) (j : Fin (n + 1)) :
    triangle (n + 1) (Fin.last (n + 1)) j.castSucc =
      (triangle n ^ n) (Fin.last n) j := by
  simp [triangle, j.isLt]

lemma triangle_last_last (n : ℕ) :
    triangle (n + 1) (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
  simp [triangle]

-- The old leading block of every power is unchanged by extension.
lemma pow_castSucc (n r : ℕ) (i j : Fin (n + 1)) :
    (triangle (n + 1) ^ r) i.castSucc j.castSucc =
      (triangle n ^ r) i j := by
  induction r generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [triangle_castSucc_castSucc, triangle_castSucc_last, zero_mul, add_zero]
    simp_rw [ih]
    rw [← Matrix.mul_apply, ← pow_succ']

-- F d r is column zero in the last row of the r-th power of block d.
def F (d r : ℕ) : ℕ := (triangle d ^ r) (Fin.last d) 0

lemma triangle_zero : triangle 0 = 1 := by
  ext i j
  have h : i = j := Fin.ext (by omega)
  simp [triangle, Matrix.one_apply, h]

lemma F_zero (r : ℕ) : F 0 r = 1 := by
  simp [F, triangle_zero]

lemma F_succ_zero (d : ℕ) : F (d + 1) 0 = 0 := by
  have h : Fin.last (d + 1) ≠ (0 : Fin (d + 1 + 1)) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  simp [F, h]

-- Multiplying the last row by the next power gives the finite difference.
lemma F_succ_succ (d r : ℕ) :
    F (d + 1) (r + 1) = F (d + 1) r + F d (d + r) := by
  change (triangle (d + 1) ^ (r + 1)) (Fin.last (d + 1))
      (Fin.castSucc (0 : Fin (d + 1))) = _
  rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [triangle_last_castSucc, triangle_last_last, pow_castSucc, one_mul]
  rw [← Matrix.mul_apply, ← pow_add]
  exact Nat.add_comm _ _

lemma F_sum (d r : ℕ) :
    F (d + 1) r = ∑ i ∈ Finset.range r, F d (i + d) := by
  induction r with
  | zero => simp [F_succ_zero]
  | succ r ih =>
    rw [F_succ_succ, ih, Finset.sum_range_succ, Nat.add_comm d r]

lemma F_nested (d r : ℕ) : F d r = nested d r := by
  induction d generalizing r with
  | zero => exact F_zero r
  | succ d ih =>
    rw [F_sum, nested]
    apply Finset.sum_congr rfl
    intro i hi
    exact ih (i + d)

lemma a_succ (n : ℕ) : a (n + 1) = nested n n := by
  change triangle (n + 1) (Fin.last (n + 1)) (Fin.castSucc (0 : Fin (n + 1))) = _
  rw [triangle_last_castSucc]
  exact F_nested n n

lemma a_nested (n : ℕ) (hn : 1 ≤ n) : a n = nested (n - 1) (n - 1) := by
  cases n with
  | zero => omega
  | succ n => simpa using a_succ n

end OMA.A101481Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a101481.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact OMA.A101481Proof.a_nested n (by omega)
  · rw [OMA.A101481Proof.a_succ 1]
    decide
  · rw [OMA.A101481Proof.a_succ 2]
    decide
  · rw [OMA.A101481Proof.a_succ 3]
    decide
  · rw [OMA.A101481Proof.a_succ 4]
    decide

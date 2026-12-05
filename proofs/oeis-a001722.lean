import OMAStatements.S_oeis_a001722
import Mathlib

open Finset
open Function
open Nat

-- Proof of R. J. Mathar's conjecture in OEIS A001722 (statement by @ivillar).
-- Idea: by Crstici's formula, 5^2 * a(n) = Sum_j binomial(j,2)*5^j*c(n+2,j) with c the unsigned
-- Stirling numbers of the first kind. For B_V(m) = Sum_j V(j)*c(m+1,j), the triangle recurrence
-- c(m+2,j+1) = (m+1)*c(m+1,j+1) + c(m+1,j) gives B_V(m+1) - (m+1+r)*B_V(m) = B_(V(j+1) - r*V(j))(m).
-- The weight binomial(j,2)*5^j is killed by 3 applications of V(j) -> V(j+1) - 5*V(j), so the
-- operator F(m) -> F(m+1) - (m+1+5)*F(m), applied 3 times, kills B_W; expanded, that is the recurrence.

namespace OMAA001722Helpers

open OMA.S_oeis_a001722

/-- B V m = Σ_{j ≤ m+1} V j * c(m+1, j). -/
def B (V : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ range (m + 2), V j * (stirlingFirst (m + 1) j : ℤ)

/-- The difference operator V ↦ V(j+1) - r V(j) on weights. -/
def Δ (r : ℤ) (V : ℕ → ℤ) : ℕ → ℤ := fun j => V (j + 1) - r * V j

/-- The operator F ↦ F(m+1) - (m+1+r) F(m) on sequences. -/
def L (r : ℤ) (F : ℕ → ℤ) : ℕ → ℤ := fun m => F (m + 1) - ((m : ℤ) + 1 + r) * F m

theorem B_step (V : ℕ → ℤ) (m : ℕ) :
    B V (m + 1) = ((m : ℤ) + 1) * B V m + B (fun j => V (j + 1)) m := by
  have hlast : (stirlingFirst (m + 1) (m + 2) : ℤ) = 0 := by
    rw [stirlingFirst_eq_zero_of_lt (by omega)]; simp
  have e1 : ∑ j ∈ range (m + 2), V j * (stirlingFirst (m + 1) j : ℤ) =
      ∑ j ∈ range (m + 2), V (j + 1) * (stirlingFirst (m + 1) (j + 1) : ℤ) := by
    rw [sum_range_succ' (fun j => V j * (stirlingFirst (m + 1) j : ℤ)) (m + 1),
      sum_range_succ (fun j => V (j + 1) * (stirlingFirst (m + 1) (j + 1) : ℤ)) (m + 1),
      hlast, stirlingFirst_succ_zero]
    simp
  unfold B
  rw [sum_range_succ' (fun j => V j * (stirlingFirst (m + 1 + 1) j : ℤ)) (m + 2),
    stirlingFirst_succ_zero, e1, mul_sum, ← sum_add_distrib]
  simp only [stirlingFirst_succ_succ, cast_add, cast_mul, cast_zero, mul_zero,
    add_zero, cast_one]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

theorem B_lin (r : ℤ) (V : ℕ → ℤ) (m : ℕ) : B (Δ r V) m = L r (B V) m := by
  have h : B (Δ r V) m = B (fun j => V (j + 1)) m - r * B V m := by
    unfold B Δ
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  simp only [L]
  rw [h, B_step]
  ring

theorem B_iter (r : ℤ) (d : ℕ) : ∀ V : ℕ → ℤ, B ((Δ r)^[d] V) = (L r)^[d] (B V) := by
  induction d with
  | zero => intro V; rfl
  | succ d ih =>
    intro V
    rw [iterate_succ_apply, iterate_succ_apply, ih]
    congr 1
    funext m
    exact B_lin r V m

theorem B_zero (m : ℕ) : B (fun _ => 0) m = 0 := by simp [B]

/-- The weight binomial(j, 2) * 5^j. -/
def W (j : ℕ) : ℤ := (choose j 2 : ℤ) * 5 ^ j

theorem W_kill : (Δ 5)^[3] W = fun _ => 0 := by
  have c2 : ∀ n : ℕ, (n + 1).choose 2 = n + n.choose 2 := fun n => by
    have h := choose_succ_succ' n 1
    rw [choose_one_right] at h
    exact h
  funext j
  simp only [iterate_succ_apply', iterate_zero_apply, Δ, W, c2]
  push_cast
  ring

theorem ha (i : ℕ) : (25 : ℤ) * a i = B W (i + 1) := by
  unfold B a W
  conv_rhs => rw [sum_range_succ', sum_range_succ']
  simp only [zero_add, reduceAdd, show choose 0 2 = 0 by decide, show choose 1 2 = 0 by decide, cast_zero, zero_mul, add_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  have hs : (-1 : ℤ) ^ (i + k) * (-1) ^ (i + 2 + (k + 2)) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨i + k + 2, by ring⟩
  unfold s
  simp only [add_assoc, reduceAdd]
  linear_combination (25 * (choose (k + 2) 2 : ℤ) * 5 ^ k * (stirlingFirst (i + 2) (k + 2) : ℤ)) * hs

end OMAA001722Helpers

open OMA.S_oeis_a001722 OMAA001722Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a001722.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
  have hz : (L 5)^[3] (B W) (k + 1) = 0 := by rw [← B_iter, W_kill, B_zero]
  simp only [iterate_succ_apply', iterate_zero_apply, L, add_assoc,
    reduceAdd] at hz
  have e0 : (25 : ℤ) * a (k + 3) = B W (k + 4) := ha _
  have e1 : (25 : ℤ) * a (k + 2) = B W (k + 3) := ha _
  have e2 : (25 : ℤ) * a (k + 1) = B W (k + 2) := ha _
  have e3 : (25 : ℤ) * a (k) = B W (k + 1) := ha _
  apply mul_left_cancel₀ (show (25 : ℤ) ≠ 0 by norm_num)
  linear_combination (norm := (push_cast; ring)) e0 + 3 * (-((k + 3 : ℕ) : ℤ) - 5) * e1 + (3 * ((k + 3 : ℕ) : ℤ) ^ 2 + 27 * ((k + 3 : ℕ) : ℤ) + 61) * e2 + (-(((k + 3 : ℕ) : ℤ) + 4) ^ 3) * e3 + hz

import OMAStatements.S_oeis_a106391
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a106391 Finset

def b (j : ℕ) : ℤ := (2*j).choose (j+1)
def W (x : ℤ) n := ∑ j ∈ range (n+1), x^j * n.choose j * b j
def T (x : ℤ) (m j : ℕ) := (j^2-1:ℤ)*x^j*(m+2).choose j*b j

theorem E (x : ℤ) (n N : ℕ) (h : n < N := by omega) : W x n = ∑ j ∈ range N, x^j*n.choose j*b j :=
  sum_subset (range_subset_range.2 h) fun i _ hi => by simp_all [Nat.choose_eq_zero_of_lt]

theorem L (x : ℤ) (m : ℕ) : (W x (m+2) : ℚ) = ((1+2*x)*(m+2)*(2*m+3)*W x (m+1) - (1+4*x)*(m+2)*(m+1)*W x m) / ((m+1)*(m+3)) := by
  rw [eq_div_iff (by positivity)]
  norm_cast
  rw [E x m (m+3), E x (m+1) (m+3), E x (m+2) (m+3), ← sub_eq_zero, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  trans ∑ j ∈ range (m+3), (T x m j - T x m (j+1))
  · refine sum_congr rfl ?_
    rintro j -
    have := Nat.add_one_mul_choose_eq m j
    have := Nat.add_one_mul_choose_eq (m+1) j
    have := Nat.add_one_mul_choose_eq (m+2) j
    have := Nat.choose_succ_succ' (m+1) j
    have := Nat.choose_succ_succ' (m+2) j
    have := Nat.add_one_mul_choose_eq (2*j) j
    have := Nat.add_one_mul_choose_eq (2*j+1) (j+1)
    have := Nat.choose_succ_succ' (2*j) j
    zify at *
    simp only [b, T]
    push_cast
    grind
  · rw [sum_range_sub']
    simp [T, b]

theorem Q (g : ℕ → ℤ) : ∀ n, ∑ i ∈ range (n+1), g i * (1+(-1)^i) = (∑ k ∈ range (n/2+1), g (2*k)) * 2
  | 0 | 1 => by simp [sum_range_succ]
  | n+2 => by
    rw [sum_range_succ, sum_range_succ, Q g n, show (n+2)/2 = n/2+1 by omega, sum_range_succ]
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [sum_range_succ, pow_succ, pow_mul, show 2*t/2 = t by omega, show (2*t+1)/2 = t by omega] <;> ring_nf

theorem A (n : ℕ) : (a n : ℚ) = (W 1 n + (-1)^n * W (-1) n) / 2 := by
  have := Q (fun i => n.choose i * b (n-i)) n
  rw [← sum_range_reflect] at this
  rw [eq_div_iff two_ne_zero]
  norm_cast
  erw [← this, W, W, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hj)
  have : (-1:ℤ)^j*(-1)^j = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨j, rfl⟩
  simp [pow_add]
  rw [Nat.choose_symm_add]
  linear_combination (-(-1)^d*((j+d).choose d:ℤ)*b j) * this

theorem OMA.solution : type_of% @OMA.S_oeis_a106391.main := by
  constructor <;> intro n h <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h <;> qify <;> simp [A, L] <;> field_simp <;> ring

import OMAStatements.S_oeis_a369580
import Mathlib

/-!
Proof of the formula 9*a(n) - a(n+1) = 2*A162326(n) of A369580.

Sketch: f(n,m) + f(m,n) = 3^(n+m-1) + D(n-1,m-1) for n, m > 0, where D is the weighted Delannoy
table D(n,m) = D(n,m-1) + D(n-1,m) + 3*D(n-1,m-1) with boundary 1. Hence 2*a(n) = 3^(2n-1) + c(n-1)
with c(n) = D(n,n), and 9*a(n) - a(n+1) = (9*c(n-1) - c(n))/2. The contiguous relation
(n+1)*D(n+1,m) = (n+m+1)*D(n,m) + 3*m*D(n,m-1) (double induction) gives
(n+2)*c(n+2) = (10n+15)*c(n+1) - 9*(n+1)*c(n), from which (9*c(n-1) - c(n))/4 satisfies the
recurrence defining A162326.
-/

namespace OMA.P_oeis_a369580

open OMA.S_oeis_a369580

/-- Weighted Delannoy numbers (diagonal steps of weight 3). -/
def D : ℕ → ℕ → ℚ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | n + 1, m + 1 => D (n + 1) m + D n (m + 1) + 3 * D n m

theorem D_zero (m : ℕ) : D 0 m = 1 := by rw [D]
theorem D_zero' (n : ℕ) : D n 0 = 1 := by cases n <;> rw [D]
theorem D_succ (n m : ℕ) : D (n + 1) (m + 1) = D (n + 1) m + D n (m + 1) + 3 * D n m := by rw [D]

theorem f_zero_succ (k : ℕ) : f 0 (k + 1) = 0 := by rw [f]
theorem f_succ_zero (k : ℕ) : f (k + 1) 0 = 3 ^ k := by rw [f]
theorem f_succ (n m : ℕ) : f (n + 1) (m + 1) = f (n + 1) m + f n (m + 1) + 3 * f n m := by rw [f]
theorem f_zero_zero : f 0 0 = 1 / 3 := by rw [f]

theorem b_succ (n : ℕ) : b (n + 2) =
    (2 * (-7 + 5 * ((n : ℚ) + 2)) * b (n + 1) + 9 * (2 - ((n : ℚ) + 2)) * b n) /
      ((n : ℚ) + 2) := by
  rw [b]

theorem D_symm : ∀ n m : ℕ, D n m = D m n := by
  intro n
  induction n with
  | zero => intro m; rw [D_zero, D_zero']
  | succ n ih =>
    intro m
    induction m with
    | zero => rw [D_zero, D_zero']
    | succ m ihm => rw [D_succ, D_succ, ihm, ih (m + 1), ih m]; ring

theorem D_one (n : ℕ) : D n 1 = 4 * n + 1 := by
  induction n with
  | zero => rw [D_zero]; norm_num
  | succ n ih => rw [D_succ, D_zero', D_zero', ih]; push_cast; ring

theorem D_one' (m : ℕ) : D 1 m = 4 * m + 1 := by rw [D_symm, D_one]

/-- Contiguous relation. -/
theorem Q : ∀ m n : ℕ, ((n : ℚ) + 1) * D (n + 1) (m + 1) =
    ((n : ℚ) + m + 2) * D n (m + 1) + 3 * ((m : ℚ) + 1) * D n m := by
  intro m
  induction m with
  | zero =>
    intro n
    rw [D_one, D_one, D_zero']; push_cast; ring
  | succ m ih =>
    intro n
    induction n with
    | zero =>
      rw [D_one', D_zero, D_zero]; push_cast; ring
    | succ n ihn =>
      have E1 := D_succ (n + 1) (m + 1)
      have H1 := ih (n + 1)
      have rec2 := D_succ n m
      have rec1 := D_succ n (m + 1)
      have Hy := ih n
      push_cast at *
      linear_combination ((n : ℚ) + 2) * E1 + H1 - 3 * ((m : ℚ) + 1) * rec2
        - ((n : ℚ) + m + 3) * rec1 + ihn + 3 * Hy

theorem c_rec (n : ℕ) : ((n : ℚ) + 2) * D (n + 2) (n + 2) =
    (10 * (n : ℚ) + 15) * D (n + 1) (n + 1) - 9 * ((n : ℚ) + 1) * D n n := by
  have h := Q n (n + 1)
  have r1 := D_succ (n + 1) (n + 1)
  have r0 := D_succ n n
  have s1 := D_symm (n + 1) (n + 2)
  have s0 := D_symm n (n + 1)
  push_cast at *
  linear_combination ((n : ℚ) + 2) * r1 + ((n : ℚ) + 2) * s1 + 2 * h
    - 3 * ((n : ℚ) + 1) * r0 - 3 * ((n : ℚ) + 1) * s0

theorem f_one : ∀ m : ℕ, f 1 (m + 1) + f (m + 1) 1 = 3 ^ (m + 1) + 1 := by
  intro m
  induction m with
  | zero => rw [f_succ, f_succ_zero, f_zero_succ, f_zero_zero]; norm_num
  | succ m ih =>
    rw [f_succ 0 (m + 1), f_succ (m + 1) 0, f_zero_succ, f_zero_succ, f_succ_zero, f_succ_zero]
    linear_combination ih

theorem f_sym : ∀ n m : ℕ, f (n + 1) (m + 1) + f (m + 1) (n + 1) = 3 ^ (n + m + 1) + D n m := by
  intro n
  induction n with
  | zero => intro m; rw [D_zero, show 0 + m + 1 = m + 1 by omega]; exact f_one m
  | succ n ih =>
    intro m
    induction m with
    | zero =>
      rw [D_zero']
      have := f_one (n + 1)
      rw [add_zero]
      linear_combination this
    | succ m ihm =>
      have h1 := ih (m + 1)
      have h0 := ih m
      rw [f_succ (n + 1) (m + 1), f_succ (m + 1) (n + 1), D_succ]
      linear_combination ihm + h1 + 3 * h0

theorem a_eq (k : ℕ) : 2 * a (k + 1) = 3 ^ (2 * k + 1) + D k k := by
  have := f_sym k k
  unfold a
  rw [← two_mul] at this
  linear_combination this

theorem key : ∀ k : ℕ, 9 * D k k - D (k + 1) (k + 1) = 4 * b (k + 1) ∧
    9 * D (k + 1) (k + 1) - D (k + 2) (k + 2) = 4 * b (k + 2) := by
  have d0 : D 0 0 = 1 := D_zero 0
  have d1 : D 1 1 = 5 := by rw [D_one]; norm_num
  have d2 : D 2 2 = 33 := by
    have := c_rec 0
    norm_num at this
    rw [d1, d0] at this
    linarith
  have b1 : b 1 = 1 := by rw [b]
  have b0 : b 0 = 1 := by rw [b]
  have b2 : b 2 = 3 := by
    have := b_succ 0
    rw [b1, b0] at this
    norm_num at this
    exact this
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [d0, d1, b1]; norm_num
    · rw [d1, d2, b2]; norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hb := b_succ (k + 1)
    have hk : ((k : ℚ) + 1 + 2) ≠ 0 := by positivity
    push_cast at hb
    rw [eq_div_iff hk] at hb
    have s3 := c_rec (k + 1)
    have s2 := c_rec k
    push_cast at s3
    obtain ⟨i1, i2⟩ := ih
    have hk' : ((k : ℚ) + 3) ≠ 0 := by positivity
    apply mul_right_cancel₀ hk'
    linear_combination (-1 : ℚ) * s3 + 9 * s2 - 4 * hb + 2 * (-7 + 5 * ((k : ℚ) + 3)) * i2
      + 9 * (2 - ((k : ℚ) + 3)) * i1

end OMA.P_oeis_a369580

theorem OMA.solution : type_of% @OMA.S_oeis_a369580.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := OMA.P_oeis_a369580.a_eq k
  have h2 := OMA.P_oeis_a369580.a_eq (k + 1)
  have h3 := (OMA.P_oeis_a369580.key k).1
  linear_combination (9 / 2 : ℚ) * h1 - (1 / 2 : ℚ) * h2 + (1 / 2 : ℚ) * h3

import Mathlib

namespace OMA.S_oeis_a360753

def A : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => A n k + ((k : ℤ) + 2) * A n (k + 1)

def B : ℕ → ℕ → ℤ
  | r, c =>
    if r < c then 0
    else if r = c then 1
    else - ∑ j : Fin r, if c ≤ j.1 then A r j.1 * B j.1 c else 0
termination_by r _ => r
decreasing_by exact j.isLt

def T (m k : ℕ) : ℤ :=
  if m = 0 ∧ k = 0 then 1
  else if k = 0 ∨ m < k then 0
  else ∑ i ∈ Finset.range (m - k + 1), B (m - k) i * A (m - 1 + i) (m - 1)

def T_inv : ℕ → ℕ → ℤ
  | n, k =>
    if n < k then 0
    else if n = k then 1
    else - ∑ j : Fin n, if k ≤ j.1 then T n j.1 * T_inv j.1 k else 0
termination_by n _ => n
decreasing_by exact j.isLt

def t : ℕ → ℕ → ℤ
  | n, k =>
    if n < k then 0
    else if n = k then 1
    else if k = 0 then 0
    else
      ((n : ℤ) - 1) * t (n - 2) (k - 1) - ((n : ℤ) - 1 - k) * t (n - 1) k + t (n - 1) (k - 1)
termination_by n _ => n
decreasing_by all_goals omega

def A354795 (n k : ℕ) : ℤ :=
  if n < k then 0 else (-1 : ℤ) ^ (n - k) * t n k

theorem main :
    ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      T_inv n k = A354795 n k - ((n : ℤ) - 1) * A354795 (n - 1) k := by
  sorry

end OMA.S_oeis_a360753

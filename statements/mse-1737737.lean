import Mathlib

namespace OMA.S_mse_1737737

/-- The integral weight on the second coefficient in the given convolution. -/
def weight (j : ℕ) : ℕ := j * (j - 1)

/-- Each row lists a weight and two coefficient indices.
The interval starts at a and contains m indices. -/
def pairs (a : ℕ) (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  match m with
  | 0 => []
  | 1 => [(weight a, a, a)]
  | n+2 => (weight a + weight (a+n+1), a, a+n+1) :: pairs (a+1) n

def eval {K : Type} [Field K] (b : ℕ → K) (rows : List (ℕ × ℕ × ℕ)) : K :=
  (rows.map (fun r => (r.1 : K) * (b r.2.1 * b r.2.2))).sum

/-- For all initial coefficients, the paired recurrence gives each requested
coefficient with a single coefficient product per row. -/
theorem main : ∀ (K : Type) [Field K] [CharZero K] (P : K), P ≠ 0 →
    ∀ b : ℕ → K,
    (∀ n : ℕ, 1 < n →
      b (n+2) = (∑ j ∈ Finset.range n,
        (((n-j+1)*(n-j) : ℕ) : K) * (b (j+1) * b (n-j+1))) /
          (((n:K)+3)*((n:K)+2)*P)) →
    ∀ n : ℕ, 1 < n →
      b (n+2) = eval b (pairs 1 (n+1)) / (((n:K)+3)*((n:K)+2)*P) ∧
      (pairs 1 (n+1)).length = n/2+1 ∧ (3 ≤ n → (pairs 1 (n+1)).length < n) := by sorry

end OMA.S_mse_1737737

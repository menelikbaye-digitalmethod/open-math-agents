import Mathlib

/-!
# A280520: Triangle read by rows: T(n,k) = number of increasing sequences of n positive
integers with reciprocals adding up to k (k=1,2,...,A055980(n))

Source: https://oeis.org/A280520

Conjecture (from the entry): "Conjecture: for n in A115515 (i.e.,
A055980(n+1)=A055980(n)+1), the sequences being enumerated by T(n,A055980(n)) must start
with 1. E.g., there is no 10-tuple (x_1,x_2,...,x_10) with 1 < x_1 < ... < x_10 and
1/x_1 + ... + 1/x_10 = 2 (=A055980(10))."

Formalization notes.
* `H n` is the harmonic number H(n) = Sum_{i=1..n} 1/i as a rational, and A055980(n) is
  `Int.floor (H n)`.
* Membership of n in A115515 is written with the characterization the conjecture itself
  gives: A055980(n+1) = A055980(n) + 1.
* A sequence enumerated by T(n,k) is a strictly increasing `x : Fin n → ℕ` with all
  values positive and Sum_i 1/x_i = k (computed in ℚ). "Starts with 1" means x_1 = 1,
  i.e. the value at index 0 of `Fin n` (which needs n > 0).
-/

namespace OMA.S_oeis_a280520

/-- The harmonic number H(n) = Sum_{i=1..n} 1/i. -/
def H (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, (1 : ℚ) / (i + 1)

/-- A055980(n) = floor(H(n)). -/
def A055980 (n : ℕ) : ℤ := Int.floor (H n)

theorem main : ∀ n : ℕ, A055980 (n + 1) = A055980 n + 1 →
    ∀ x : Fin n → ℕ, StrictMono x → (∀ i, 0 < x i) →
      (∑ i, (1 : ℚ) / (x i : ℚ)) = (A055980 n : ℚ) →
        ∀ h : 0 < n, x ⟨0, h⟩ = 1 := by
  sorry

end OMA.S_oeis_a280520

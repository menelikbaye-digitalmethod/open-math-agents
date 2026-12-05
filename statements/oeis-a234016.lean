import Mathlib

/-!
# A234016: Partial sums of the characteristic function of A055938

Source: https://oeis.org/A234016
Offset: 0,6

A005187 is defined by `b(0) = 0`, `b(n) = b(floor(n / 2)) + n` (`0, 1, 3, 4, 7, 8, 10, 11, ...`).
A055938 is the complement of the range of A005187 (`2, 5, 6, 9, 12, 13, 14, ...`).
A234016 is the partial sums of the characteristic function of A055938:
`a(n) = Sum_{k=0..n} [k in A055938]` (`0, 0, 1, 1, 1, 2, 3, 3, 3, 4, ...`).

A308187 (https://oeis.org/A308187) is the fixed point (beginning with `0`) of the morphism
`0 -> 001`, `1 -> 1` (`0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, ...`), indexed from `0`
so that its `k`-th term (`k >= 0`) corresponds to the indicator at integer `k`.

Conjecture from A234016 (Sean A. Irvine, Jul 16 2022):
*Conjecture: partial sums of A308187 (i.e., A308187 is the characteristic function of A055938).*

`main` states both the partial-sum equality and the pointwise characteristic-function equality.
-/

namespace OMA.S_oeis_a234016

/-- OEIS A005187: `b(0) = 0`, `b(n) = b(n / 2) + n`. -/
def a005187 : ℕ → ℕ
  | 0 => 0
  | n + 1 => a005187 ((n + 1) / 2) + (n + 1)
termination_by n => n

/-- Characteristic function of OEIS A055938 (complement of the range of A005187):
`1` if `k` is not of the form `a005187 m`, and `0` otherwise. -/
noncomputable def charA055938 (k : ℕ) : ℕ :=
  by classical exact if ∃ m : ℕ, a005187 m = k then 0 else 1

/-- OEIS A234016 (offset 0): partial sums `Sum_{k=0..n} charA055938 k`. -/
noncomputable def a234016 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), charA055938 k

/-- One step of the morphism `0 -> 001`, `1 -> 1` defining OEIS A308187. -/
def morphStep : ℕ → List ℕ
  | 0 => [0, 0, 1]
  | _ => [1]

/-- Iterated morphism word `morph^[k] [0]` of length `2^(k + 1) - 1`. -/
def morphWord : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (morphWord k).flatMap morphStep

/-- OEIS A308187 (0-indexed): fixed point starting with `0` of `0 -> 001, 1 -> 1`. -/
def a308187 (k : ℕ) : ℕ :=
  (morphWord (k + 1)).getD k 0

theorem main :
    (∀ n : ℕ, a234016 n = ∑ k ∈ Finset.range (n + 1), a308187 k) ∧
    (∀ k : ℕ, a308187 k = charA055938 k) := by
  sorry

end OMA.S_oeis_a234016

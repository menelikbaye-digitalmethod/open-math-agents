import Mathlib

/-!
# OEIS A367467: lexicographically earliest sequence with distinct a(n + a(n))

Source: https://oeis.org/A367467
Credit: Sudharsan Rajendiran

A367467 is the lexicographically earliest infinite sequence of positive integers (offset 1) such
that the values `a(n + a(n))`, `n >= 1`, are pairwise distinct. Thomas Scheuerle conjectured
(Nov 26 2023), with `c(n) = A083051(n)` (`n >= 0`):
1. `a(n) = A049472(n) = floor(n (1 + 1/sqrt 2)) - n` if `n` is not in A083051;
2. `a(c(n)) = A184119(n+1) - c(n)`;
3. `a(a(c(n)) + c(n)) + a(c(n)) + c(n) = A328987(n) = floor((a(c(n)) + c(n)) (1 + 1/sqrt 2))
   = floor(A184119(n+1) (1 + 1/sqrt 2))`.
All three are stated as one conjunction.

Conventions:
* `Valid f`: `f n >= 1` for `n >= 1`, and `n ↦ f (n + f n)` is injective on `n >= 1`. The sequence is
  characterized by `IsLexEarliest` (each term is the least value admitting a valid continuation of
  the earlier terms); this determines it uniquely by strong induction. A greedy computation of this
  sequence reproduces the 89 listed terms, and all three claims hold for `n` up to about 20000.
* A083051(n) = `floor(n sqrt 2 / (sqrt 2 - 1)) + 1` (its formula; first column of A083050).
* A184119(m), the upper s(n)-Wythoff sequence for s(n) = 2n - 1, is used in its closed form
  `floor((2 + sqrt 2) m - sqrt 2 / 2)` (Michel Dekking's formula in A184119, via Fraenkel).
* A328987(n) (offset 0) is `C[n]` of the triple `A[0] = 1, B[0] = 2, C[0] = 3`; for `n >= 1`,
  `A[n]` is the least positive integer not yet among the terms of `A, B, C`, then `B[n]` likewise
  (with `A[n]` now included), and `C[n] = n + A[n] + B[n]`.
-/

namespace OMA.S_oeis_a367467

/-- A sequence of positive integers (from index `1`) with `f (n + f n)` pairwise distinct. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 1 ≤ f n) ∧
    ∀ m n, 1 ≤ m → 1 ≤ n → f (m + f m) = f (n + f n) → m = n

/-- `a` is the lexicographically earliest valid sequence (this characterizes A367467). -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → a n = sInf {v : ℕ | ∃ f, Valid f ∧ (∀ i, 1 ≤ i → i < n → f i = a i) ∧ f n = v}

/-- A083051(n) = floor(n sqrt 2 / (sqrt 2 - 1)) + 1, `n >= 0`. -/
noncomputable def c (n : ℕ) : ℕ := ⌊(n : ℝ) * Real.sqrt 2 / (Real.sqrt 2 - 1)⌋₊ + 1

/-- A184119(m) = floor((2 + sqrt 2) m - sqrt 2 / 2), `m >= 1`. -/
noncomputable def U (m : ℕ) : ℤ := ⌊(2 + Real.sqrt 2) * m - Real.sqrt 2 / 2⌋

/-- The least positive integer not in the list `L`. -/
noncomputable def mex (L : List ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ m ∉ L}

/-- The triples `(A[i], B[i], C[i])` for `i = n, n - 1, ..., 0`, newest first. -/
noncomputable def trip : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(1, 2, 3)]
  | n + 1 =>
    let L := trip n
    let used := L.flatMap fun t => [t.1, t.2.1, t.2.2]
    let A := mex used
    let B := mex (A :: used)
    (A, B, n + 1 + A + B) :: L

/-- A328987(n) = C[n]. -/
noncomputable def C (n : ℕ) : ℕ := ((trip n).headD (0, 0, 0)).2.2

theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a →
    (∀ n : ℕ, 1 ≤ n → (∀ k : ℕ, c k ≠ n) →
      (a n : ℤ) = ⌊(n : ℝ) * (1 + 1 / Real.sqrt 2)⌋ - n) ∧
    (∀ n : ℕ, (a (c n) : ℤ) = U (n + 1) - c n) ∧
    (∀ n : ℕ, a (a (c n) + c n) + a (c n) + c n = C n ∧
      (C n : ℤ) = ⌊((a (c n) + c n : ℕ) : ℝ) * (1 + 1 / Real.sqrt 2)⌋ ∧
      (C n : ℤ) = ⌊(U (n + 1) : ℝ) * (1 + 1 / Real.sqrt 2)⌋) := by
  sorry

end OMA.S_oeis_a367467

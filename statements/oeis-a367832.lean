import Mathlib

/-!
# OEIS A367832: the dispersion array of A367467

Source: https://oeis.org/A367832
Credit: Sudharsan Rajendiran

A367832 is the array T(n, k) (n, k >= 1, read by ascending antidiagonals) that is the dispersion based
on A367467: column 1 lists, in increasing order, the positive numbers that cannot be represented as
`A367467(m) + m` (m >= 1), and `T(n, k+1) = A367467(T(n, k)) + T(n, k)`. The entry (Thomas
Scheuerle) conjectures that `T(n, 3) = A328987(n-1)`.

Conventions:
* A367467 is the lexicographically earliest infinite sequence of positive integers (offset 1) such
  that the values `a(n + a(n))`, `n >= 1`, are pairwise distinct; it is characterized by `Valid` and
  `IsLexEarliest` (each term is the least value admitting a valid continuation of the earlier terms),
  and the statement quantifies over the (unique) such `a`.
* Column 1 is `Nat.nth` (0-indexed) of the set of non-representable positive numbers, and
  `T a n k` iterates `t ↦ a t + t` on it `k - 1` times.
* A328987(n) (offset 0) is `C[n]` of the triple `A[0] = 1, B[0] = 2, C[0] = 3`; for `n >= 1`,
  `A[n]` is the least positive integer not yet among the terms of `A, B, C`, then `B[n]` likewise
  (with `A[n]` now included), and `C[n] = n + A[n] + B[n]`.
* With a greedy computation of A367467 this reproduces the listed terms of A367832, and the
  conjecture holds for the first 2929 rows.
-/

namespace OMA.S_oeis_a367832

/-- A sequence of positive integers (from index `1`) with `f (n + f n)` pairwise distinct. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 1 ≤ f n) ∧
    ∀ m n, 1 ≤ m → 1 ≤ n → f (m + f m) = f (n + f n) → m = n

/-- `a` is the lexicographically earliest valid sequence (this characterizes A367467). -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → a n = sInf {v : ℕ | ∃ f, Valid f ∧ (∀ i, 1 ≤ i → i < n → f i = a i) ∧ f n = v}

/-- T(n, 1): the `n`-th positive number not of the form `a m + m` with `m >= 1`. -/
noncomputable def col1 (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.nth (fun x => 1 ≤ x ∧ ∀ m, 1 ≤ m → a m + m ≠ x) (n - 1)

/-- T(n, k) of the dispersion array based on `a`. -/
noncomputable def T (a : ℕ → ℕ) (n k : ℕ) : ℕ := (fun t => a t + t)^[k - 1] (col1 a n)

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

theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ n : ℕ, 1 ≤ n → T a n 3 = C (n - 1) := by
  sorry

end OMA.S_oeis_a367832

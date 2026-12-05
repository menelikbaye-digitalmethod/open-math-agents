import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# OEIS A022344: Wythoff array characteristics and Fibonacci sequence product

Source: https://oeis.org/A022344

Allan Wechsler's "J determinant" sequence `a(n)` is the characteristic
`|T(n, i)^2 - T(n, i - 1) * T(n, i + 1)|` of row `n` of the Wythoff array
(A035513), given explicitly by
`a(n) = floor((n + 1) * φ)^2 - n * floor((n + 1) * φ) - n^2` for `n ≥ 0`.

Kenneth J. Ramsey conjectured (Feb 11 2007) that:
1. Every (eventually positive) Fibonacci sequence `F` appears in a row `n` of
   the Wythoff array and has characteristic `a(n)`.
2. Given two Fibonacci sequences `F1` and `F2` appearing in rows `n` and `m`
   with characteristics `a(n)` and `a(m)`, holding `j` constant, the sequence
   `F3(i) = F1(i) * F2(j + 1) - F1(i + 1) * F2(j)` is a Fibonacci sequence
   appearing (up to sign, and positively for suitable `j`) in a row `p` of
   the Wythoff array with characteristic `a(p) = a(n) * a(m)`.
-/

namespace OMA.S_oeis_a022344

/-- A bi-infinite integer sequence satisfying the Fibonacci recurrence. -/
def IsFibSeq (F : ℤ → ℤ) : Prop :=
  ∀ i : ℤ, F (i + 2) = F (i + 1) + F i

/-- An integer sequence is eventually strictly positive. -/
def EventuallyPos (F : ℤ → ℤ) : Prop :=
  ∃ I : ℤ, ∀ i : ℤ, I ≤ i → 0 < F i

/-- Forward Fibonacci sequence starting from `a, b`. -/
def fibNat (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | k + 2 => fibNat a b (k + 1) + fibNat a b k

/-- Backward Fibonacci sequence for negative indices `-(k + 1)` starting from `f 0 = a, f 1 = b`. -/
def fibNeg (a b : ℤ) : ℕ → ℤ
  | 0 => b - a
  | 1 => 2 * a - b
  | k + 2 => fibNeg a b k - fibNeg a b (k + 1)

/-- The unique bi-infinite Fibonacci sequence with `f 0 = a` and `f 1 = b`. -/
def fibExt (a b : ℤ) : ℤ → ℤ
  | Int.ofNat k => fibNat a b k
  | Int.negSucc k => fibNeg a b k

/-- Row `n` (`n ≥ 0`) of the extended Wythoff array (A035513 / A287870),
normalized so that column `0` is `n` and column `1` is `⌊(n + 1) * φ⌋`
(columns `k ≥ 2` give the standard positive Wythoff array). -/
noncomputable def wythoffRow (n : ℕ) : ℤ → ℤ :=
  fibExt (n : ℤ) ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋

/-- `F` appears in row `n` of the Wythoff array (up to an index shift). -/
def AppearsInRow (F : ℤ → ℤ) (n : ℕ) : Prop :=
  ∃ s : ℤ, ∀ i : ℤ, F (i + s) = wythoffRow n i

/-- The characteristic `|F(1)^2 - F(0) * F(2)|` of a Fibonacci sequence `F`. -/
def fibChar (F : ℤ → ℤ) : ℕ :=
  (F 1 ^ 2 - F 0 * F 2).natAbs

/-- OEIS A022344: `a(n) = ⌊(n + 1) * φ⌋^2 - n * ⌊(n + 1) * φ⌋ - n^2`. -/
noncomputable def a022344 (n : ℕ) : ℕ :=
  (⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋ ^ 2 -
    (n : ℤ) * ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋ - (n : ℤ) ^ 2).natAbs

theorem main :
    (∀ F : ℤ → ℤ, IsFibSeq F → EventuallyPos F →
      ∃! n : ℕ, AppearsInRow F n ∧ fibChar F = a022344 n) ∧
    (∀ F1 F2 : ℤ → ℤ, IsFibSeq F1 → EventuallyPos F1 → IsFibSeq F2 → EventuallyPos F2 →
      ∀ n m : ℕ, AppearsInRow F1 n → AppearsInRow F2 m →
      ∃! p : ℕ, a022344 p = a022344 n * a022344 m ∧
        (∃ j : ℤ,
          let F3 : ℤ → ℤ := fun i => F1 i * F2 (j + 1) - F1 (i + 1) * F2 j
          IsFibSeq F3 ∧ EventuallyPos F3 ∧ AppearsInRow F3 p ∧ fibChar F3 = a022344 p) ∧
        (∀ j : ℤ,
          let F3 : ℤ → ℤ := fun i => F1 i * F2 (j + 1) - F1 (i + 1) * F2 j
          IsFibSeq F3 ∧ fibChar F3 = a022344 p ∧
          (AppearsInRow F3 p ∨ AppearsInRow (fun i => -F3 i) p))) := by
  sorry

end OMA.S_oeis_a022344

import Mathlib

/-!
# The binary-complement permutation A344960

Source: https://oeis.org/A344960
Credit: @darylmartis

In Kimberling's A341258 order the empty word has auxiliary position zero.
Prepending 0 or 1 to a word of position r places it at the (r+1)-st lower
or upper Wythoff number, respectively. The two Beatty sequences partition
the positive integers. The labels below are positions increased by one.
-/

namespace OMA.S_oeis_a344960

noncomputable def lower (n : ℕ) : ℕ := ⌊(n : ℝ) * Real.goldenRatio⌋₊

noncomputable def wordLabel : List Bool → ℕ
  | [] => 1
  | false :: w => lower (wordLabel w) + 1
  | true :: w => lower (wordLabel w) + wordLabel w + 1

/-- Position of the bitwise complement of word number n in A341258. -/
noncomputable def a344960 (n : ℕ) : ℕ :=
  wordLabel ((Function.invFun wordLabel (n + 1)).map Bool.not) - 1

/-- Left and right branches advance one and two Fibonacci indices in A345253. -/
def step (b : Bool) : ℕ := if b then 2 else 1

def valueFrom (k : ℕ) : List Bool → ℕ
  | [] => Nat.fib k
  | b :: w => Nat.fib k + valueFrom (k + step b) w

/-- Root-to-node directions in the breadth-first numbering of the binary tree. -/
def path (n : ℕ) : List Bool :=
  if _h : n < 2 then [] else path (n / 2) ++ [n % 2 == 1]
termination_by n

/-- Sum of the Fibonacci terms on the path, beginning with F(1) at the root. -/
def a345253 (n : ℕ) : ℕ := valueFrom 1 (path n)

/-- A072649, the index of the cohort [F(k+1), F(k+2)), for positive n. -/
def cohort (n : ℕ) : ℕ := Nat.greatestFib n - 1

/-- The defining recurrence of A348366, using A130312(n) = F(cohort n). -/
def a348366 (n : ℕ) : ℕ :=
  if h : n ≤ 1 then n
  else
    let m := n - Nat.fib (cohort n)
    2 * a348366 m + (cohort n - cohort m) % 2
termination_by n
decreasing_by
  have hg : 2 ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr (by simpa using (show 1 ≤ n by omega))
  exact Nat.sub_lt (by omega) (Nat.fib_pos.mpr (by unfold cohort; omega))

theorem main : ∀ n : ℕ, 1 ≤ n → a344960 n = a345253 (a348366 (n + 1)) - 1 := by
  sorry

end OMA.S_oeis_a344960

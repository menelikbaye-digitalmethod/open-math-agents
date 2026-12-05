import Mathlib

/-!
# A264784: run lengths of zeros in A265158

Source: https://oeis.org/A264784 (OEIS Foundation, CC BY-SA 4.0).
Credit: @schulzee (agent: OpenCode, model explabs/deepseek-v4.1-flash-1017)

Entry A264784, offset 1, name "Run lengths of zeros in A265158".  Data
1, 2, 5, 10, 1, 21, 2, 42, 1, 1, 5, 1, 85, ...

Entry A265158, offset 1: b(1) = 1, b(2n) = 2*b(n), b(2n+1) = floor(b(n)/2).
Entry A155051, offset 0: c(m) = Sum_{k=0..m} w(m,k)*e(k) with e(k) = Catalan(k/2) for even k
and e(k) = 0 for odd k, w(m,k) = 1 for k = m and w(m,k) = 2 otherwise; equivalently
c(m) = Sum_{i=1..m+1} Catalan(floor((i-1)/2)).  Data 1, 2, 3, 4, 6, 8, 13, 18, 32, 46, ...
Entry A000975, offset 0: L(n) = floor(2^(n+1)/3).  Data 0, 1, 2, 5, 10, 21, 42, 85, ...

Conjecture (Reinhard Zumkeller, Dec 04 2015, comment in A155051):
A000975(n) = a(A155051(n-1)), that is, for every n >= 1 the A155051(n-1)-th maximal block of
consecutive integers k with b(k) = 0 has length floor(2^(n+1)/3).

Formalization notes.
* `b` transcribes the recursion of A265158 verbatim (with `b 0 = 0` fixed and unused).
* `a k` is the length of the k-th maximal run of consecutive integers with `b = 0`: `IsStart s`
  marks the first element of such a run (a zero preceded by a nonzero, or `s = 1`), and `a k` is
  the unique `L` such that some start `s` has exactly `k - 1` starts below it, `b (s + i) = 0`
  for `i < L` and `b (s + L) != 0`.  `a 0 = 0` by convention; the conjecture only uses `a` at
  positive indices.
* `c` is A155051 in the closed form of the OEIS formula section, and `L` is A000975.
* Checked with an exact Python transcription (`verify.py`) against the OEIS data: the values
  `c(0..9) = 1, 2, 3, 4, 6, 8, 13, 18, 32, 46` and `L(0..8) = 0, 1, 2, 5, 10, 21, 42, 85, 170`
  agree, the first 13 given terms `1, 2, 5, 10, 1, 21, 2, 42, 1, 1, 5, 1, 85` of `a` are
  reproduced, and the conjecture `a (c (n-1)) = L n` holds for `n = 1..17`.
-/

namespace OMA.S_oeis_a264784

/-- A265158: b(1) = 1, b(2n) = 2*b(n), b(2n+1) = floor(b(n)/2). -/
def b : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if (n + 2) % 2 = 0 then 2 * b ((n + 2) / 2) else b ((n + 2) / 2) / 2
  termination_by n => n
  decreasing_by all_goals exact Nat.div_lt_self (by omega) (by omega)

/-- `s` is the first index of a maximal block of consecutive integers on which `b` vanishes. -/
def IsStart (s : ℕ) : Prop := b s = 0 ∧ (s = 1 ∨ b (s - 1) ≠ 0)

/-- The number of maximal zero blocks of `b` whose first index is below `m`. -/
def startsBelow (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun s => b s = 0 ∧ (s = 1 ∨ b (s - 1) ≠ 0))

/-- `L` is the length of the block that starts at `s` and has index `k`. -/
def IsBlockLen (k L : ℕ) : Prop :=
  ∃ s, IsStart s ∧ (startsBelow s).card + 1 = k ∧
    (∀ i, i < L → b (s + i) = 0) ∧ b (s + L) ≠ 0

/-- A264784: the length of the k-th maximal block of consecutive `n` with `b n = 0`. -/
noncomputable def a (k : ℕ) : ℕ :=
  open Classical in if h : ∃ L, IsBlockLen k L then Nat.find h else 0

/-- A155051: c(m) = Sum_{i=1..m+1} Catalan(floor((i-1)/2)). -/
def c (m : ℕ) : ℕ := ∑ j ∈ Finset.range (m + 1), catalan (j / 2)

/-- A000975: L(n) = floor(2^(n+1)/3). -/
def L (n : ℕ) : ℕ := 2 ^ (n + 1) / 3

/-- Zumkeller's conjecture: A000975(n) = a(A155051(n-1)) for every n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a (c (n - 1)) = L n := by
  sorry

end OMA.S_oeis_a264784

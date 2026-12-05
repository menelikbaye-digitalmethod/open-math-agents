import Mathlib

/-!
# OEIS A378421: First appearances of tetration phase shifts

Sources: https://oeis.org/A378421 and https://oeis.org/A377124
The definitions through a376446 are adapted from the Apache-2.0 statement by xor2k at
https://github.com/lefttosolve2/open-math-agents/pull/69996.
The secondary claim uses A377124 in the fallback named in the opening clause
of the source comment. Its formula is expressed by lastNonzero.
-/

namespace OMA.S_oeis_a378421

/-- Tetration n^^k: tet n 0 = 1, tet n (k + 1) = n ^ (tet n k). -/
def tet (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => n ^ tet n k

/-- Initial hyperexponent b = 2 + v(n) from OEIS A376446. -/
noncomputable def initHeight (n : ℕ) : ℕ :=
  if n % 5 = 1 then padicValNat 5 (n - 1) + 2
  else if n % 5 = 2 ∨ n % 5 = 3 then padicValNat 5 (n ^ 2 + 1) + 2
  else if n % 5 = 4 then padicValNat 5 (n + 1) + 2
  else padicValNat 2 (n ^ 2 - 1) + 1

/-- The rightmost non-stable digit difference modulo 10 between n^^k and n^^(k + 1),
namely ((n^^k - n^^(k + 1)) / 10^d) mod 10 where 10^d || (n^^(k + 1) - n^^k). -/
noncomputable def phaseDigit (n k : ℕ) : ℕ :=
  let diff := tet n (k + 1) - tet n k
  let d := min (padicValNat 2 diff) (padicValNat 5 diff)
  (10 - (diff / 10 ^ d) % 10) % 10

/-- Period compression and decimal juxtaposition of the 4 phase digits [s1, s2, s3, s4]. -/
def compressDigits (s1 s2 s3 s4 : ℕ) : ℕ :=
  if s1 = s3 ∧ s2 = s4 then
    if s1 = s2 then s1 else 10 * s1 + s2
  else
    1000 * s1 + 100 * s2 + 10 * s3 + s4

/-- OEIS A376446(n) for n >= 2. -/
noncomputable def a376446 (n : ℕ) : ℤ :=
  if n % 10 = 0 then -1
  else
    let b := initHeight n
    (compressDigits (phaseDigit n b) (phaseDigit n (b + 1))
      (phaseDigit n (b + 2)) (phaseDigit n (b + 3)) : ℤ)

/-- The rightmost nonzero decimal digit of a positive integer. -/
def lastNonzero (n : ℕ) : ℕ :=
  if n < 10 ∨ n % 10 ≠ 0 then n % 10
  else lastNonzero (n / 10)
termination_by n
decreasing_by omega

/-- A377124(k), using the last nonzero digit formula in the source. -/
def a377124 (k : ℕ) : ℤ :=
  let d := lastNonzero k
  if d = 5 then 5 else if d % 2 = 0 then 6 else 1

noncomputable def combined (n : ℕ) : ℤ :=
  if n % 10 = 0 then a377124 (n * 10) else a376446 n

/-- First occurrence at a base at least two, restricted to positive outputs. -/
def FirstAt (f : ℕ → ℤ) (n : ℕ) (x : ℤ) : Prop :=
  2 ≤ n ∧ 0 < x ∧ f n = x ∧ ∀ k, 2 ≤ k → k < n → f k ≠ x

def primaryFirst : List (ℕ × ℤ) :=
  [(2, 8), (3, 64), (4, 2486), (5, 5), (6, 4268),
   (7, 8426), (9, 2), (11, 4), (13, 4862), (16, 46),
   (18, 82), (19, 6248), (27, 6842), (28, 8624), (32, 2684),
   (33, 28), (52, 6), (101, 9), (301, 7139), (701, 3179),
   (901, 19), (3001, 1397), (7001, 1793), (9001, 91), (30001, 3971),
   (70001, 7931), (300001, 9713), (700001, 9317)]

def combinedFirst : List (ℕ × ℤ) :=
  [(2, 8), (3, 64), (4, 2486), (5, 5), (6, 4268),
   (7, 8426), (9, 2), (10, 1), (11, 4), (13, 4862),
   (16, 46), (18, 82), (19, 6248), (20, 6), (27, 6842),
   (28, 8624), (32, 2684), (33, 28), (101, 9), (301, 7139),
   (701, 3179), (901, 19), (3001, 1397), (7001, 1793), (9001, 91),
   (30001, 3971), (70001, 7931), (300001, 9713), (700001, 9317)]

theorem main :
    (∀ n x, FirstAt a376446 n x ↔ (n, x) ∈ primaryFirst) ∧
    (∀ n x, FirstAt combined n x ↔ (n, x) ∈ combinedFirst) := by
  sorry

end OMA.S_oeis_a378421

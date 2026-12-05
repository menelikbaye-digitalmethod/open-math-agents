import Mathlib

/-!
# A370204: smallest k whose SRS(k) has a central width-0 extent of length 2n

Source: https://oeis.org/A370204
-- Credit: @julianibarz

Statement:
a(n) is the smallest number k for which the length of the central extent of width 0
in the symmetric representation of sigma, SRS(k), equals 2*n and is -1 if there is
no such extent of length 2*n.  Formula line: a(n) = min( k : A368945(k) = 2*n ),
0 <= n, if the minimum exists, a(n) = -1 otherwise.
Conjecture (comment line): a(n) != -1 for all n >= 0.

Conventions:
- Offset of A370204 is 0; the conjecture is claimed for every n >= 0.
- A368945 (offset 1): a(n) is the length of the central extent of width 0 of SRS(n)
  when SRS(n) has an even number of parts, otherwise -1.  It is defined here by the
  formula of A368945, which is also its Mathematica program extent0 (the program that
  A370204 itself uses): A368945(n) = 2*ceiling((n+1)/(s+1) - (s+1)/2) - 2, where s is
  the position of the rightmost 1 in row n of A249223, provided the last entry of
  that row is 0; otherwise -1.
- Row n of A249223 has length A003056(n) = floor((sqrt(8n+1)-1)/2), computed as
  (Nat.sqrt (8n+1) - 1)/2; T(n,k) = Sum_{j=1..k} (-1)^(j+1) * A237048(n,j), where
  A237048(n,j) = 1 if j is odd and j divides n, or j is even and j divides n - j/2,
  and 0 otherwise (n - j/2 is never truncated since j*(j+1)/2 <= n on the row).
- The search for k runs over k >= 1 (offset of A368945).  The values A368945(1..80)
  and A370204(0..50) computed from these definitions agree with the OEIS data.
-/

namespace OMA.S_oeis_a370204

/-- A003056(n) = floor((sqrt(8n+1)-1)/2), the length of row n of A249223. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A237048(n, k). -/
def A237048 (n k : ℕ) : ℤ :=
  if k % 2 = 1 then (if k ∣ n then 1 else 0)
  else (if k ∣ (n - k / 2) then 1 else 0)

/-- A249223(n, k): partial alternating sums of row n of A237048. -/
def A249223 (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * A237048 n j

/-- Position of the rightmost 1 in row n of A249223 (row index k from 1 to rowLen n). -/
def lastOne (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (rowLen n)).filter (fun k => A249223 n k = 1)).sup id

/-- A368945(n): length of the central extent of width 0 of SRS(n), or -1. -/
def A368945 (n : ℕ) : ℤ :=
  if A249223 n (rowLen n) = 0 then
    2 * ⌈((n + 1 : ℚ) / (lastOne n + 1) - (lastOne n + 1 : ℚ) / 2)⌉ - 2
  else -1

/-- A370204(n) = min( k >= 1 : A368945(k) = 2*n ), or -1 if no such k exists. -/
noncomputable def a (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ A368945 k = 2 * (n : ℤ) then (Nat.find h : ℤ) else -1

theorem main : ∀ n : ℕ, a n ≠ -1 := by
  sorry

end OMA.S_oeis_a370204

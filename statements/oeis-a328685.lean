import Mathlib

/-!
# A328685: row sums of A309038

Sources: https://oeis.org/A328685 and https://oeis.org/A309038
Credit: @rgoldman73-dev (Codex).

We use the explicit four-piece formula for T(n,k) given in A309038,
also used by the Mathematica definition of A328685. The integer-valued
cos(n*pi) and sin(n*pi/2) are written as their residue-class values.
The formula section has a self-reference typo in h1; the executable
source and the displayed h-table both give h1 = n^2 - h2 - h3 - h4.
This defines the row sums from that published formula; no conjectured
generating function or recurrence is used to define the sequence.

The three claims are Barker's generating function and recurrence
(October 25, 2019), and Spezia's asymptotic (September 8, 2021).
-/

namespace OMA.S_oeis_a328685

def c (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1
def s (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

def h4 (n : ℕ) : ℕ :=
  if n ≤ 2 then n else
    ((2 * (n : ℤ)^2 + 12*n - 29 - 3*c n - 12*s n) / 8).toNat

def h3 (n : ℕ) : ℕ :=
  (2 * (if n = 4 then (1 : ℤ) else 0) -
    4 * (if n = 1 then (1 : ℤ) else 0) + 1 - c n + 2*s n).toNat

def h2 (n : ℕ) : ℕ :=
  if n ≤ 4 then 2 * ((if n = 2 then 1 else 0) + (if n = 4 then 1 else 0))
  else ((2 * (n : ℤ)^2 - 20*n + 71 + 25*c n + 4*s n) / 8).toNat

def h1 (n : ℕ) : ℕ := n^2 - (h2 n + h3 n + h4 n)

def T (n k : ℕ) : ℤ :=
  if k ≤ h1 n then 2 * (2*(n : ℤ) + k)
  else if k ≤ h1 n + h2 n then 2 * (2*(n : ℤ) + h1 n)
  else if k ≤ h1 n + h2 n + h3 n then
    2 * (2*((n : ℤ) + h1 n) + h2 n - k)
  else 2 * (2*((n : ℤ) + h2 n - k) + 3*h1 n + h3 n)

def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n^2 + 1), T n k

noncomputable def G : PowerSeries ℤ := PowerSeries.mk a

open PowerSeries in
theorem main :
    (1-X)^5 * (1+X)^3 * (1+X^2)^3 * G =
      4*X*(1+5*X+17*X^2+27*X^3+46*X^4+52*X^5+54*X^6+
        28*X^7+29*X^8-7*X^9+5*X^10-17*X^11+4*X^12-
        6*X^13+12*X^14-14*X^15+8*X^16-4*X^17) ∧
    (∀ n : ℕ, 18 < n → a n =
      2*a (n-1)-a (n-2)+3*a (n-4)-6*a (n-5)+3*a (n-6)-
      3*a (n-8)+6*a (n-9)-3*a (n-10)+a (n-12)-2*a (n-13)+a (n-14)) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 5*(n : ℝ)^4/8) := by
  sorry

end OMA.S_oeis_a328685

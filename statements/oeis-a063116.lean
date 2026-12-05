import Mathlib

/-!
# A063116: the difference of the greater members of successive pairs of odd triangular numbers

Source: https://oeis.org/A063116

Status: recorded in the entry as a conjecture; no proof or verification is noted there. It follows
from the formula recorded in the entry, which is used as the definition here.

A063116 (offset 1): Dimension of the space of weight 2n cusp forms for Gamma_0( 48 ).
Data 3, 18, 34, 50, 66, 82, 98, 114, 130, 146, 162, 178, ...

Conjecture (David James Sycamore, Sep 12 2019): For n>=2, a(n) is the difference between the
greater of successive pairs of odd triangular numbers(A000217), namely A(B(n-1)+1) - A(B(n-2)+1),
where A=A000217 and B=A016813. This reduces to a(n)=2*(8*n-7) (see Formula). (1,3),(15,21) are the
first consecutive pairs of odd triangular numbers, and 21-3=18, which is a(2).

Formalization: the entry records a(n) = 2*(8*n-7) for n>1 (Colin Barker, Jun 09 2019), and a(1) = 3
is the first term; these values, in ℤ, are the definition of a(n) used here (a(0) = 0 is a filler
outside the offset). A000217 is the triangular numbers A(m) = m*(m+1)/2 (offset 0) and A016813 is
B(m) = 4*m+1 (offset 0). The conjecture is stated as the identity given after namely: for every
n ≥ 2, a(n) = A(B(n-1)+1) - A(B(n-2)+1), with the triangular numbers cast to ℤ.
-/

namespace OMA.S_oeis_a063116

/-- a(1) = 3 and a(n) = 2*(8n - 7) for n > 1, the formula recorded in the entry; a(0) = 0. -/
def a (n : ℕ) : ℤ := if n = 0 then 0 else if n = 1 then 3 else 2 * (8 * (n : ℤ) - 7)

/-- A000217: the triangular numbers, A(m) = m*(m+1)/2. -/
def A (m : ℕ) : ℕ := m * (m + 1) / 2

/-- A016813: B(m) = 4*m + 1. -/
def B (m : ℕ) : ℕ := 4 * m + 1

/-- For n ≥ 2, a(n) = A(B(n-1)+1) - A(B(n-2)+1). -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n = (A (B (n - 1) + 1) : ℤ) - (A (B (n - 2) + 1) : ℤ) := by
  sorry

end OMA.S_oeis_a063116

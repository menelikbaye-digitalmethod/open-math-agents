import Mathlib

/-!
# Barry's Narayana sum in residue class one

A119366 counts rooted plane trees with n edges whose number of leaves is
congruent to one modulo three. We use Paul Barry's published Narayana-number
formula of January 25, 2007, including the zero term at n=0. The coefficient
function gives the eight multipliers of R. J. Mathar's February 3, 2025
recurrence in order, beginning with the multiplier of a(n).

Source: https://oeis.org/A119366 .
-/

namespace OMA.S_oeis_a119366
open Finset

def kernel (n k : ℕ) : ℚ := (n.choose k:ℚ) * (n.choose (k+1):ℚ)

def a (n : ℕ) : ℚ :=
  (∑ i ∈ range (n/3+1), kernel n (3*i))/n

def coefficient (n : ℚ) : ℕ → ℚ
  | 0 => n*(881*n-4580)*(n-2)*(n+1)
  | 1 => -3*n*(612*n^3-2827*n^2-2988*n+10135)
  | 2 => 3*(-3088*n^4+42803*n^3-190361*n^2+313702*n-167988)
  | 3 => 43042*n^4-600920*n^3+2924411*n^2-5860777*n+4115562
  | 4 => 3*(-38600*n^4+558681*n^3-2904370*n^2+6389913*n-4965528)
  | 5 => 3*(-14776*n^4+162695*n^3-434711*n^2-415064*n+1878084)
  | 6 => -9*(n-6)*(10835*n^3-106831*n^2+290611*n-173519)
  | 7 => 54*(n-6)*(n-7)*(593*n-1429)*(2*n-13)
  | _ => 0

def Statement : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∑ j ∈ range 8, coefficient n j * a (n-j) = 0

theorem main : Statement := by sorry

end OMA.S_oeis_a119366

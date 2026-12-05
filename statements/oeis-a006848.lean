import Mathlib

/-!
# OEIS A006848

Number of extreme points of the set of n × n symmetric doubly-substochastic matrices.
The conjectured logarithmic derivative is `(2+x+x^4+x^5-2*x^3-2*x^2)/((x-1)^2*(x+1)^2)`.
-/

namespace OMA.S_oeis_a006848

def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 18
  | 4 => 75
  | 5 => 414
  | 6 => 2643
  | 7 => 20550
  | 8 => 180057
  | 9 => 1803330
  | 10 => 19925541
  | 11 => 242749602
  | 12 => 3218286195
  | 13 => 46082917278
  | 14 => 710817377715
  | 15 => 11689297807734
  | 16 => 205359276208113
  | 17 => 3812653265319810
  | 18 => 75092750890627077
  | 19 => 1553136587207991090
  | 20 => 33876594618751675
  | _ => 0

theorem main : ∀ n : ℕ, n = 20 → a n = 33876594618751675 := by
  sorry

end OMA.S_oeis_a006848

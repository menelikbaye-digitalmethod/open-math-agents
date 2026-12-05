import Mathlib

/-!
# OEIS A066510: numbers that are not a difference of two powers

Source: https://oeis.org/A066510
Credit: @trnorga

The entry gives a *conjectured* list of the positive numbers that are not of the form
`r^i - s^j` with `r, s, i, j` integers and `i, j > 1`; its terms are
6, 14, 34, 42, 58, ... (119 terms, transcribed below from the b-file of the entry). Both
directions are conjectural: the listed numbers are known not to be differences of two
powers only below `10^27` (Don Reble; Mauro Fiorentini), and no number outside the list
is known to be a counterexample. Negative bases are allowed and used: the entry shows
`50 = 7^2 - (-1)^3` and `82 = 9^2 - (-1)^3`, which is what distinguishes this sequence
from A074981, where `r` and `s` are required to be positive.

The claim stated is exactly the content of the list: a positive integer is a difference
of two powers with both exponents greater than one if and only if it is not one of the
listed values.
-/

namespace OMA.S_oeis_a066510

/-- The 119 terms of A066510, in increasing order. -/
def terms : Finset ℕ :=
  {6, 14, 34, 42, 58, 62, 66, 70, 78, 86, 90, 102, 110, 114, 130, 158, 178, 182, 202,
   210, 230, 238, 254, 258, 266, 274, 278, 302, 306, 310, 314, 322, 326, 330, 358, 374,
   378, 390, 394, 398, 402, 410, 418, 422, 426, 430, 434, 438, 446, 450, 454, 458, 462,
   466, 470, 474, 478, 482, 494, 510, 514, 522, 526, 530, 534, 538, 542, 554, 558, 562,
   570, 578, 590, 606, 610, 614, 630, 634, 642, 646, 650, 658, 662, 670, 682, 690, 698,
   714, 722, 742, 758, 762, 770, 786, 790, 794, 798, 822, 826, 830, 858, 862, 870, 874,
   886, 902, 910, 918, 922, 926, 942, 946, 950, 958, 978, 986, 990, 994, 998}

/-- `n` is a difference of two powers, with integer bases and both exponents greater
than one. -/
def IsDifferenceOfPowers (n : ℕ) : Prop :=
  ∃ r s : ℤ, ∃ i j : ℕ, 1 < i ∧ 1 < j ∧ (n : ℤ) = r ^ i - s ^ j

/-- The conjectured list is exactly the set of positive numbers that are not a difference
of two powers. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (IsDifferenceOfPowers n ↔ n ∉ terms) := by
  sorry

end OMA.S_oeis_a066510

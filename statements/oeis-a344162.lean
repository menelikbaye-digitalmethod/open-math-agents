import Mathlib

/-!
# A344162: a(n) is the position in A342910 of the base-2 representation of n.

Source: https://oeis.org/A344162
Credit: @xor2k

Clark Kimberling (Jun 01 2021), in the comments of A344162:
  Conjecture: ((a(n)-2)/3) is a permutation of the nonnegative integers.

Conventions:
* A342910 (Clark Kimberling, May 11 2021) is the concatenation of the words w(1), w(2), ... of the
  s-induced ordering of all 01-words, with s = A032766 and t = A016789: s is the strictly
  increasing sequence of the positive integers congruent to 0 or 1 mod 3 (1, 3, 4, 6, 7, ...;
  the comments of A342910 require s to consist of positive integers, and the program of A342910
  uses s = floor(3n/2), n >= 1), and t = 2, 5, 8, ... is its complement in the positive
  integers. For n >= 1, s'(n) (resp. t'(n)) is the number of terms of s (resp. t) that are
  <= n - 1. Then w(1) = 0, w(t(1)) = w(2) = 1, and for the other n, w(n) = 0 w(s'(n)) if n is in
  s and w(n) = 1 w(t'(n)) if n is in t. Words are lists of digits 0/1, first letter first.
  The value `w 0 = []` is a junk value outside the definition (offset 1); it is never used by
  the recursion for n >= 3, since there s'(n) >= 1 and t'(n) >= 1.
* a(n) for n >= 1 is the position of the binary representation of n (most significant digit
  first) in the list w(1), w(2), ...: the least m >= 1 with w(m) = that word.
* The conjecture is stated with the entry's offset 1: n |-> (a(n) - 2)/3 is a bijection from the
  positive integers onto the nonnegative integers. Remark, not part of `main`: a(n) is congruent
  to 2 mod 3 for every n >= 1 (so the natural-number division by 3 is exact; this is also the
  formula of Hugo Pfoertner, Jun 02 2021); it is proved as a lemma in the proof file.

Numerical check: a Python copy of these definitions reproduces all 86 terms of the DATA of
A342910, and gives a(1..40) = 2, 5, 8, 11, 14, 17, 26, 20, 23, 29, 41, 35, 44, 53, 80, 32, 38,
47, 65, 56, 68, 83, 122, 62, 71, 89, 125, 107, 134, 161, 242, 50, 59, 74, 101, 86, 104, 128,
185, 95. Compared with DATA (59 terms): identical for n = 1..30. From n = 31 on the DATA differs
from the definition: it is the list of the a(n), n = 1..80, with a(n) <= 200, in order of n, i.e.
it silently drops the terms a(n) > 200 (an artifact of the Mathematica program, which searches
only the first 200 words), e.g. a(31) = 242 is missing and the 31st DATA term 50 is a(32).
The 21 dropped indices n <= 80 are 31, 45, 46, 47, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 71,
74, 75, 76, 77, 78, 79 (with a(31) = 242, a(45) = 203, a(46) = 245, a(47) = 365, ...).
This statement uses the definition in the name, not the truncated DATA.
-/

namespace OMA.S_oeis_a344162

/-- Membership in s = A032766 (positive terms): positive integers congruent to 0 or 1 mod 3. -/
def sMem (i : ℕ) : Prop := 1 ≤ i ∧ i % 3 ≠ 2

instance (i : ℕ) : Decidable (sMem i) := by unfold sMem; infer_instance

/-- Membership in t = A016789: numbers congruent to 2 mod 3. -/
def tMem (i : ℕ) : Prop := i % 3 = 2

instance (i : ℕ) : Decidable (tMem i) := by unfold tMem; infer_instance

/-- s'(n): the number of terms of s that are <= n - 1. -/
def sp (n : ℕ) : ℕ := ((Finset.range n).filter sMem).card

/-- t'(n): the number of terms of t that are <= n - 1. -/
def tp (n : ℕ) : ℕ := ((Finset.range n).filter tMem).card

/-- The s-induced ordering of all 01-words (A342910); `w 0 = []` is a junk value. -/
def w : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | n + 3 =>
    if sMem (n + 3) then 0 :: w (sp (n + 3)) else 1 :: w (tp (n + 3))
termination_by n => n
decreasing_by
  · unfold sp
    calc ((Finset.range (n + 3)).filter sMem).card
        ≤ ((Finset.range (n + 3)).erase 0).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range, sMem] at hi
          simp only [Finset.mem_erase, Finset.mem_range]
          omega
      _ < n + 3 := by simp
  · unfold tp
    calc ((Finset.range (n + 3)).filter tMem).card
        ≤ ((Finset.range (n + 3)).erase 0).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range, tMem] at hi
          simp only [Finset.mem_erase, Finset.mem_range]
          omega
      _ < n + 3 := by simp

/-- A344162 (offset 1): the position in A342910 of the base-2 representation of n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ w m = (Nat.digits 2 n).reverse}

/-- Kimberling's conjecture: (a(n)-2)/3 is a permutation of the nonnegative integers. -/
theorem main : Set.BijOn (fun n => (a n - 2) / 3) (Set.Ici 1) Set.univ := by
  sorry

end OMA.S_oeis_a344162

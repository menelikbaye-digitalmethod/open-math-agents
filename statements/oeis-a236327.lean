import Mathlib

/-!
# OEIS A236327: the curves of half circles on 5 center points close up, and the length after n rotations of the curve on 1, 2, 3, 4, 5 (pattern 2) satisfies Barker's recurrence and g.f. and Fried's formula

Source: https://oeis.org/A236327 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A236327: a(n)*Pi is the total length of irregular spiral (center points: 1, 2, 3, 4, 5; pattern 2) after n rotations.
The conjecture, as the entry gives it:
  Conjecture: All forms of 120 permutations 5 center points are non-expanded loops.
  Conjectures from Colin Barker, Jul 12 2014: a(n) = a(n-1)+a(n-4)-a(n-5). G.f.: x*(11*x^3+11*x^2+6*x+2) / ((x-1)^2*(x+1)*(x^2+1)).
  a(n) = 2*n + 9*floor(n/4) + 9*floor((n+1)/4) + 4*floor((n+2)/4). In particular, Barker's conjectures are true (see Fried link).
The entry itself records (Sela Fried, May 08 2026, with a linked proof) that Barker's conjectures
are true. This file states all the claims above as one conjunction.

Definition (comment of the entry): "Let points 1, 2, 3, 4 & 5 be placed on a straight line at
intervals of 1 unit. At point 1 make a half unit circle then at point 2 make another half circle;
by selecting radius point on the right hand side of point 1 (pattern 2); at point 3 make another
half circle and maintain continuity of circumferences. Continue using this procedure at point 4,
5, 1, ... and so on."

Formalization notes:
* The line is the integer line and point j sits at coordinate j (`place`). The half circles are
  numbered k = 0, 1, 2, ...; half circle k is centered at point (k mod 5) + 1, that is, at points
  1, 2, 3, 4, 5, 1, ... (`ctr`).
* A half circle centered on the line begins and ends on the line, and its end is the mirror image
  of its beginning in its center. The curve is continuous, so each half circle begins where the
  one before it ends: `start c s (k + 1) = 2 * c k - start c s k`. The radius of half circle k is
  the distance from its beginning to its center, and its length is radius * Pi.
* Pattern 2: the first half circle has center point 1 (coordinate 1) and radius 1, and the second
  half circle, centered at point 2, begins at the end of the first one that lies on the right
  hand side of point 1, which is coordinate 2. So the first half circle begins at coordinate 0.
* Rotations. The radii of this curve are 1, 0, 1, 0, 1, 5, 6, 5, 6, 5, repeating with period 10:
  the second half circle begins at its own center, so its radius is 0 and it is a single point.
  The program of the entry (Small Basic, with n = 5, pt = 1, i = 12345) settles how rotations are
  counted: it adds |r| to the running sum for every half circle, counts a half circle only
  "If math.Abs(r[k1])>0", and prints the sum at every second counted half circle. So one rotation
  is two consecutive half circles of nonzero radius, and a(n) is the sum of the radii of the first
  2n half circles of nonzero radius; the half circles of radius 0 in between add nothing to the
  length. (Counting the half circles of radius 0 as well would give a(1) = 1, not the listed 2.)
  `nz i` is the number of the i-th half circle of nonzero radius (i = 0, 1, 2, ...; `Nat.nth`
  counts from 0; there are infinitely many such half circles). Offset 1; `a 0` is the empty sum 0
  and is not a term. The definition gives the listed terms 2, 8, 19, 30, 32, 38, 49, 60, 62, ...
  (all 66 listed terms and the 10000 terms of the b-file were checked by computation).
* First conjecture. A form of 5 center points is an order in which the points 1, ..., 5 are
  placed on the line: for a permutation σ of {0, ..., 4}, point j + 1 sits at coordinate σ(j) + 1
  (the form 1, 2, 3, 4, 5 of this entry is σ = 1); these are the 120 permutations. A non-expanded
  loop, as opposed to the expanded spiral of A235088 whose radii grow without bound, is read as:
  the curve closes up and repeats itself, that is, for some p > 0 every half circle k + p has the
  same beginning, the same center and the same side of the line as half circle k (half circles
  alternate sides of the line, so the side is the parity of k). Every curve of the entry begins
  with a half unit circle at point 1, so its first half circle begins at the coordinate of point 1
  plus 1 or minus 1. Pattern 2 is the start s = (coordinate of point 1) - 1: the first half circle
  then ends on the right hand side of point 1, as in the definition above. Pattern 1 (A236326, and
  pt = -1 in the program of this entry) is the mirror start s = (coordinate of point 1) + 1. The
  entry's sentence does not name a pattern, so the conjecture is stated for both starts, for
  every form.
* Barker's recurrence is stated for n >= 6, so that every index is a term (offset 1). His g.f. is
  stated with the denominator cleared, as an identity of formal power series over the rationals
  for the series of a(n) x^n over n >= 1 (coefficient 0 at x^0):
  (sum_{n >= 1} a(n) X^n) * ((X - 1)^2 * (X + 1) * (X^2 + 1)) = X * (11*X^3 + 11*X^2 + 6*X + 2).
* Fried's formula is stated for n >= 1; floor((n + j)/4) is the natural-number quotient
  (n + j) / 4.
* The proof file proves the first listed terms a(1..12) = 2, 8, 19, 30, 32, 38, 49, 60, 62, 68,
  79, 90 from the definition as controls.
-/

namespace OMA.S_oeis_a236327

/-- `start c s k` is the coordinate where half circle k begins, for the curve whose half circles
have centers `c 0, c 1, ...` and whose first half circle begins at `s`: a half circle ends at the
mirror image of its beginning in its center, and the next half circle begins there. -/
def start (c : ℕ → ℤ) (s : ℤ) : ℕ → ℤ
  | 0 => s
  | (k + 1) => 2 * c k - start c s k

/-- `ctr p k` is the center of half circle k when point j + 1 sits at coordinate `p j`
(j = 0, ..., 4): the half circles are centered at points 1, 2, 3, 4, 5, 1, 2, ... -/
def ctr (p : Fin 5 → ℤ) (k : ℕ) : ℤ := p ⟨k % 5, Nat.mod_lt k (by norm_num)⟩

/-- The form 1, 2, 3, 4, 5 of A236327: point j sits at coordinate j. -/
def place : Fin 5 → ℤ := ![1, 2, 3, 4, 5]

/-- A236327: the radius of half circle k; the first half circle begins at coordinate 0. -/
def radius (k : ℕ) : ℤ := |start (ctr place) 0 k - ctr place k|

/-- `nz i` is the number of the i-th half circle of nonzero radius, i = 0, 1, 2, ... -/
noncomputable def nz (i : ℕ) : ℕ := Nat.nth (fun k => radius k ≠ 0) i

/-- A236327 (offset 1): the total length of the first n rotations divided by Pi. One rotation is
two consecutive half circles of nonzero radius, so this is the sum of the radii of the first 2n
half circles of nonzero radius. -/
noncomputable def a (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n), radius (nz i)

/-- The form given by a permutation σ of {0, ..., 4}: point j + 1 sits at coordinate σ(j) + 1. -/
def form (σ : Equiv.Perm (Fin 5)) : Fin 5 → ℤ := fun j => ((σ j : ℕ) : ℤ) + 1

open PowerSeries in
/-- The conjecture of the entry's comment (every form of 5 center points, in pattern 1 and in
pattern 2, gives a curve that closes up), Barker's recurrence and generating function, and
Fried's formula. -/
theorem main :
    (∀ σ : Equiv.Perm (Fin 5), ∀ s : ℤ, s = form σ 0 + 1 ∨ s = form σ 0 - 1 →
      ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ,
        start (ctr (form σ)) s (k + p) = start (ctr (form σ)) s k ∧
          ctr (form σ) (k + p) = ctr (form σ) k ∧ (k + p) % 2 = k % 2) ∧
    (∀ n : ℕ, 6 ≤ n → a n = a (n - 1) + a (n - 4) - a (n - 5)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 1)) =
      X * (11 * X ^ 3 + 11 * X ^ 2 + 6 * X + 2) ∧
    (∀ n : ℕ, 1 ≤ n →
      a n = 2 * (n : ℤ) + 9 * ((n / 4 : ℕ) : ℤ) + 9 * (((n + 1) / 4 : ℕ) : ℤ) +
        4 * (((n + 2) / 4 : ℕ) : ℤ)) := by
  sorry

end OMA.S_oeis_a236327

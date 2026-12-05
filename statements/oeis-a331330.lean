import Mathlib

/-!
# A331330: Sparse rulers with a unique first segment length

Source: https://oeis.org/A331330
-- Credit: @julianibarz

Statement:
Conjecture: a(n) ~ 2^n / (n * log(2)).

Conventions:
- The OEIS offset is 0; in particular a(0) = 0.
- As stated in the source, a(n) also counts compositions of n whose first
  part is unique: ordered lists of positive integers summing to n.
  The empty composition has no first part and is excluded.
- compositions enumerates these lists: starting with the empty composition
  of 0, increase the total by 1 by either prepending 1 or increasing the
  first part. For the empty list, only prepending 1 is possible.
- The parts are the successive segment lengths of the ruler, whose marks
  begin at 0 and end at n. Unique means that no later part equals the first;
  rulers are counted in their given orientation, without identifying reflections.
- The relation ~ means asymptotic equivalence as natural n tends to infinity,
  with real arithmetic and the natural logarithm.
- Live entry and b-file requests returned HTTP 403; the supplied OEIS internal
  entry, including its definition, offset, conjecture, and terms, is used.
-/

namespace OMA.S_oeis_a331330

def compositions : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (compositions n).biUnion fun parts =>
      match parts with
      | [] => {[1]}
      | k :: ks => {1 :: k :: ks, (k + 1) :: ks}

def uniqueFirstPart : List ℕ → Bool
  | [] => false
  | k :: ks => !ks.contains k

def a (n : ℕ) : ℕ :=
  ((compositions n).filter (fun parts => uniqueFirstPart parts)).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2)) := by
  sorry

end OMA.S_oeis_a331330

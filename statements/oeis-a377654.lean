import Mathlib

/-!
# A377654: Squares with a central SRS part of width one and area its square root

Source: https://oeis.org/A377654
-- Credit: @julianibarz

Statement:
Conjectures (true for all a(n) <= 10^8):
(1) The central part of SRS(a(n)) is the minimum of all parts of SRS(a(n)),
    1 <= n.
(2) The terms in this sequence are the squares of the terms in A244579.

Conventions:
- Both sequences have offset 1. They enumerate their defining positive integers
  in increasing order. Values at index zero are unused.
- SRS parts are represented by their integer areas, in order across the diagonal.
  Widths, leg lengths, grouping and the central diagonal correction translate
  the Mathematica definitions in A377654. Signed arithmetic and rational
  ceilings preserve its subtraction and division conventions.
- A377654 selects squares m^2 whose central part has width 1 everywhere and
  area m. Width 1 means that the central nonzero run of distinct widths is [1].
- A244579 is defined independently by its number of SRS parts equaling its
  number of positive divisors, as in https://oeis.org/A244579.
- Both conjectures are unrestricted; 10^8 is only the reported checking bound.
  Nat.nth is zero indexed, so index n uses n - 1; its default zero if there
  are too few terms is the library convention, never used for these sequences.
-/

namespace OMA.S_oeis_a377654

/-- The number of columns in one half of the SRS diagram. -/
def row (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- Prepend to a decomposition into maximal consecutive runs of the same key. -/
def prependRun {β : Type} [BEq β] (key : ℤ → β) (x : ℤ) :
    List (List ℤ) → List (List ℤ)
  | [] => [[x]]
  | [] :: rest => [x] :: rest
  | (y :: ys) :: rest =>
    if key x == key y then (x :: y :: ys) :: rest
    else [x] :: (y :: ys) :: rest

def runsBy {β : Type} [BEq β] (key : ℤ → β) : List ℤ → List (List ℤ)
  | [] => []
  | x :: xs => prependRun key x (runsBy key xs)

/-- Row n of A249223, using the source's FoldList recurrence. -/
def widths (n : ℕ) : List ℤ :=
  if n = 0 then [] else
    ((List.range (row n - 1)).map (· + 2)).scanl (fun w k =>
      if ((n : ℤ) - (k * (k + 1) / 2 : ℕ)) % (k : ℤ) = 0 then
        w + if k % 2 = 1 then 1 else -1
      else w) 1

/-- The source's t237591 leg lengths, with ceilings taken before subtraction. -/
def legs (n : ℕ) : List ℤ :=
  (List.range (row n)).map fun i =>
    let k : ℚ := (i + 1 : ℕ)
    Int.ceil (((n : ℚ) + 1) / k - (k + 1) / 2) -
      Int.ceil (((n : ℚ) + 1) / (k + 1) - (k + 2) / 2)

/-- The source's partsSRS: areas of the connected parts of SRS(n). -/
def partsSRS (n : ℕ) : List ℤ :=
  let w := widths n
  let half := List.zipWith (· * ·) w (legs n)
  let groups := (runsBy (fun x => x != 0) (half ++ half.reverse)).filter
    (fun g => g.headD 0 != 0)
  let areas := groups.map List.sum
  areas.modify ((areas.length - 1) / 2) (fun s => s - w.getLastD 0)

def centralArea (n : ℕ) : ℤ :=
  let parts := partsSRS n
  parts.getD ((parts.length - 1) / 2) 0

/-- Consecutive equal widths are compressed, exactly as in widthPattern. -/
def widthPattern (n : ℕ) : List ℤ :=
  let w := widths n
  (runsBy id (w ++ w.reverse)).map (fun g => g.headD 0)

def centralWidthOne (n : ℕ) : Bool :=
  let groups := runsBy (fun x => x != 0) (widthPattern n)
  groups.getD ((groups.length - 1) / 2) [] == [1]

/-- Membership of the positive root m, using the definition, not a conjecture. -/
def rootQualifies (m : ℕ) : Bool :=
  decide (0 < m) && centralWidthOne (m ^ 2) &&
    (centralArea (m ^ 2) == (m : ℤ))

/-- A377654, with its OEIS offset of one. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Nat.nth (fun m => rootQualifies m = true) (n - 1)) ^ 2

/-- The independent defining condition of A244579. -/
def qualifiesA244579 (m : ℕ) : Bool :=
  decide (0 < m) && ((partsSRS m).length == m.divisors.card)

/-- A244579, also with offset one. -/
noncomputable def b (n : ℕ) : ℕ :=
  Nat.nth (fun m => qualifiesA244579 m = true) (n - 1)

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      IsLeast {s : ℤ | s ∈ partsSRS (a n)} (centralArea (a n))) ∧
    (∀ n : ℕ, 1 ≤ n → a n = (b n) ^ 2) := by
  sorry

end OMA.S_oeis_a377654

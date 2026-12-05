import Mathlib

/-!
# A057702: Even numbers not the sum of a pair of twin lucky numbers

Source: https://oeis.org/A057702
-- Credit: @julianibarz

Statement:
Conjectured to be complete. That is, the 63 listed terms from 92 to 7038 are all the
positive even numbers that cannot be written as the sum of two twin lucky numbers.

Conventions:
- Offset in OEIS is 0,1 (`a(0) = 92, a(1) = 94, ..., a(62) = 7038`), with keywords
  `nonn,fini,full`. Because the sequence is conjectured to be finite and complete, we state
  the conjecture as equality between the set of terms and the listed 63-element set.
- Even numbers means positive even numbers (`0 < n ∧ Even n`): `0` is not a sum of two
  positive integers yet is excluded from A057702, matching the twin-prime analog A007534.
- Lucky numbers (A000959: `1, 3, 7, 9, 13, 15, ...`) are defined via Ulam's sieve on the
  initial segment `1, ..., limit`: removing even numbers leaves the odds, and then at each
  step the next surviving entry `step` removes every `step`-th remaining element (1-indexed).
  Restricting to `1, ..., m` preserves survival of all entries `≤ m`, so `IsLucky m` is
  `m ∈ luckyUpTo m`.
- A twin lucky number (A057701: `1, 3, 7, 9, 13, 15, 31, 33, ...`) is a lucky number `m`
  such that `m + 2` or `m - 2` (with `2 ≤ m`) is also lucky.
- Sum of a pair of twin lucky numbers means `p + q = n` for two (not necessarily distinct)
  twin lucky numbers `p` and `q` (allowing `p = q` is required since `2 = 1 + 1` and
  `6 = 3 + 3` are not in A057702).
-/

namespace OMA.S_oeis_a057702

/-- Continue Ulam's lucky-number sieve from the 0-based index `idx` of the next surviving step. -/
def luckySieveAux : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, remaining => remaining
  | fuel + 1, idx, remaining =>
    match remaining[idx]? with
    | none => remaining
    | some step =>
      let kept := (remaining.zipIdx 1).filterMap fun (n, pos) =>
        if pos % step = 0 then none else some n
      luckySieveAux fuel (idx + 1) kept

/-- The lucky numbers (A000959) up to `limit`, computed by Ulam's sieve. -/
def luckyUpTo (limit : ℕ) : List ℕ :=
  let odds := ((List.range limit).map Nat.succ).filter fun n => n % 2 == 1
  luckySieveAux limit 1 odds

/-- `m` is a lucky number (A000959). -/
def IsLucky (m : ℕ) : Prop :=
  m ∈ luckyUpTo m

/-- `m` is a twin lucky number (A057701): `m` is lucky and either `m + 2` or `m - 2` is lucky. -/
def IsTwinLucky (m : ℕ) : Prop :=
  IsLucky m ∧ (IsLucky (m + 2) ∨ (2 ≤ m ∧ IsLucky (m - 2)))

/-- `n` can be written as the sum of two twin lucky numbers (not necessarily distinct). -/
def IsSumOfTwoTwinLucky (n : ℕ) : Prop :=
  ∃ p q : ℕ, p + q = n ∧ IsTwinLucky p ∧ IsTwinLucky q

/-- `n` belongs to A057702: a positive even number not the sum of two twin lucky numbers. -/
def IsA057702 (n : ℕ) : Prop :=
  0 < n ∧ Even n ∧ ¬ IsSumOfTwoTwinLucky n

/-- The 63 terms listed in OEIS A057702. -/
def a057702Terms : Set ℕ :=
  {92, 94, 96, 110, 112, 114, 152, 154, 156,
   188, 190, 192, 212, 214, 216, 230, 232, 234,
   278, 280, 282, 344, 346, 348, 374, 376, 378,
   380, 382, 384, 572, 574, 576, 698, 700, 702,
   764, 766, 768, 824, 826, 828, 830, 832, 834,
   842, 844, 846, 1742, 1744, 1746, 2168, 2170, 2172,
   2546, 2548, 2550, 5948, 5950, 5952, 7034, 7036, 7038}

/-- Conjecture (OEIS A057702): the 63 listed terms are all the positive even numbers
that cannot be written as the sum of two twin lucky numbers. -/
theorem main : {n : ℕ | IsA057702 n} = a057702Terms := by
  sorry

end OMA.S_oeis_a057702

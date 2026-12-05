import Mathlib

/-!
# A321480: Zeroless analog of triangular numbers (version 2): a(0) = 0, and for any n > 0, a(n) = noz(1 + noz(2 + ... + noz((n-1) + n))), where noz(n) = A004719(n) omits the zeros from n.

Source: https://oeis.org/A321480
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A321480 (Rémy Sigrist, Nov 11 2018), second comment:
This sequence is conjectured to be bounded.

Conventions:
* The sequence has offset 0 (data 0, 1, 3, 6, 1, 15, 3, 28, 9, 18, 19, 39, ...).
* noz(m) omits the zeros from the decimal expansion of m: `Nat.ofDigits 10` of the digit list
  `Nat.digits 10 m` with the zeros removed (helper `noz`; Nat.digits lists digits least
  significant first, and removing zeros commutes with that order). a(n) = noz(1 + noz(2 + ... +
  noz((n-1) + n))) is computed from the inside out, starting from n and applying acc -> noz(k +
  acc) for k = n-1, ..., 1 (helper `a`; a(0) = 0). Bounded means that some B bounds every a(n).
-/

namespace OMA.S_oeis_a321480

/-- Omit the zeros from the decimal expansion of m. -/
def noz (m : ℕ) : ℕ := Nat.ofDigits 10 ((Nat.digits 10 m).filter (fun d => d ≠ 0))

/-- a(n) = noz(1 + noz(2 + ... + noz((n-1) + n))). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (List.range (n - 1)).foldl (fun acc i => noz (n - 1 - i + acc)) n

/-- The conjecture recorded in A321480. -/
theorem main : ∃ B : ℕ, ∀ n : ℕ, a n ≤ B := by
  sorry

end OMA.S_oeis_a321480

import Mathlib

namespace OMA.S_oeis_a353736

/-!
# OEIS A353736

Number of n-digit terms in A353007.

Here A353007 is the set of nonnegative integers whose base-10 representation has the property
that every odd digit (1, 3, 5, 7, 9), if present, occurs an even number of times, and every
even digit (0, 2, 4, 6, 8), if present, occurs an odd number of times.
Note that 0 is a 1-digit term in A353007 (digit 0 occurs once), so a(1) = 5 (for 0, 2, 4, 6, 8).

OEIS Comments (Bernard Schott, Jul 14 2022):
  Conjecture 1: lim_{n->oo} a(2n+1)/a(2n-1) = 100.
  Conjecture 2: lim_{n->oo} a(2n+2)/a(2n) = 81.
-/

/-- Base-10 digits of a nonnegative integer `m`, with `digits10 0 = [0]`. -/
def digits10 (m : ℕ) : List ℕ :=
  if m = 0 then [0] else Nat.digits 10 m

/-- Membership predicate for OEIS A353007: every odd digit occurs an even number of times,
and every even digit occurs either 0 times or an odd number of times. -/
def IsA353007 (m : ℕ) : Prop :=
  ∀ d : ℕ, d < 10 →
    let c := (digits10 m).count d
    if d % 2 = 1 then Even c else c = 0 ∨ Odd c

instance (m : ℕ) : Decidable (IsA353007 m) := by
  unfold IsA353007
  infer_instance

/-- OEIS A353736: number of `n`-digit terms in A353007 (`n >= 1`). -/
def a353736 (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun m => (digits10 m).length = n ∧ IsA353007 m)).card

/-- Bernard Schott's Conjectures 1 and 2 on OEIS A353736:
`a(2n+1) / a(2n-1) -> 100` and `a(2n+2) / a(2n) -> 81` as `n -> oo`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a353736 (2 * n + 1) : ℝ) / (a353736 (2 * n - 1) : ℝ))
      Filter.atTop (nhds 100) ∧
    Filter.Tendsto (fun n : ℕ => (a353736 (2 * n + 2) : ℝ) / (a353736 (2 * n) : ℝ))
      Filter.atTop (nhds 81) := by
  sorry

end OMA.S_oeis_a353736

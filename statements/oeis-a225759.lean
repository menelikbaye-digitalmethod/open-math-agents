import Mathlib

/-!
# OEIS A225759: Lear Young's cycle-length primality conjectures

Source: https://oeis.org/A225759
Credit: Sudharsan Rajendiran

A225759 lists the primes `p` with `A179382((p+1)/2) = (p-1)/16`. For `n` coprime to 10, the
cycle length `c` of `n` is defined in the entry by iterating `b ↦ oddpart(n + b)` starting from
`b = 1` and counting the steps until `1` recurs (for `n = 73`: `1 → 37 → 55 → 1`, so `c = 3`;
this equals `A179382((n+1)/2)`). Lear Young (with contributions from Peter Košinár, Giovanni
Resta and Charles R Greathouse IV, May 22 2013) conjectured:

1. If `n - 1 = 2^x * c` for some `x < 5`, then `n` is prime. If `x > 4`, the relative density of
   primes in such numbers is 1.
2. If the period of the decimal expansion of `1/n` is `n - 1` or a divisor of `n - 1`, and if
   `n - 1 = 2^x * c` or `n + 1 = 2^x * c` for some `x`, then `n` is prime.

Conventions: `n` ranges over natural numbers coprime to 10. The cycle length is the least `k ≥ 1`
with `step^[k] 1 = 1` (with junk value 0 if none exists; for odd `n` it always exists). The odd part
of `m` is `m / 2 ^ m.factorization 2`. The period of the decimal expansion of `1/n` is
`orderOf (10 : ZMod n)`. In part 2 we require `n > 1` (for `n = 1` the hypotheses hold trivially
while 1 is not prime). The relative density statement reads: among the numbers `n` coprime to 10 with
`n - 1 = 2^x * c` for some `x > 4`, the proportion of primes up to `N` tends to 1 as `N → ∞`.
-/

namespace OMA.S_oeis_a225759

/-- The odd part of `m`. -/
def oddPart (m : ℕ) : ℕ := m / 2 ^ m.factorization 2

/-- One step of the pseudo-arithmetic progression with difference `n`: `b ↦ oddpart(n + b)`. -/
def step (n b : ℕ) : ℕ := oddPart (n + b)

open Classical in
/-- The cycle length of `n`: the least `k ≥ 1` with `step n` iterated `k` times sending 1 to 1. -/
noncomputable def cyc (n : ℕ) : ℕ :=
  if h : ∃ k, 0 < k ∧ (step n)^[k] 1 = 1 then Nat.find h else 0

/-- The numbers `n` coprime to 10 with `n - 1 = 2^x * c` for some `x > 4`. -/
def S (n : ℕ) : Prop := Nat.Coprime n 10 ∧ ∃ x : ℕ, 4 < x ∧ n - 1 = 2 ^ x * cyc n

open Classical in
theorem main :
    (∀ n x : ℕ, Nat.Coprime n 10 → x < 5 → n - 1 = 2 ^ x * cyc n → n.Prime) ∧
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range (N + 1)).filter (fun n => S n ∧ n.Prime)).card : ℝ) /
        (((Finset.range (N + 1)).filter (fun n => S n)).card : ℝ))
      Filter.atTop (nhds 1) ∧
    (∀ n x : ℕ, 1 < n → Nat.Coprime n 10 → orderOf (10 : ZMod n) ∣ n - 1 →
      (n - 1 = 2 ^ x * cyc n ∨ n + 1 = 2 ^ x * cyc n) → n.Prime) := by
  sorry

end OMA.S_oeis_a225759

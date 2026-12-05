import Mathlib

/-!
# A307628: Primes p such that 2 is a primitive root modulo p while 32 is not.

Source: https://oeis.org/A307628
Credit: @Jakeybakeypants

The sequence lists the primes `p` such that `2` is a primitive root modulo `p` while `32` is not.
Here an integer `g` is a primitive root modulo `p` when its residue class has multiplicative
order `p - 1` in `ZMod p` (a class that is not a unit has order `0`, so it never qualifies).

Claim in the entry: according to Artin's conjecture, the number of terms `<= N` is roughly
`((4/19) * C) * PrimePi(N)`, where `C = prod_{p prime} (1 - 1 / (p * (p - 1)))` is Artin's
constant (A005596) and `PrimePi(N)` is the number of primes `<= N`.

Formalization: `roughly` is read as asymptotic equivalence, that is
`count N / ((4/19) * C * PrimePi(N))` tends to `1` as `N` tends to infinity, where `count N` is
the number of terms of the sequence that are `<= N`.
-/

namespace OMA.S_oeis_a307628

/-- Membership in A307628. -/
def InSeq (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧ orderOf (32 : ZMod p) ≠ p - 1

/-- The number of terms of the sequence that are at most `N`. -/
noncomputable def count (N : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ≤ N ∧ InSeq p}

/-- Artin's constant (A005596). -/
noncomputable def artinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))

theorem main :
    Filter.Tendsto
      (fun N : ℕ => (count N : ℝ) / ((4 / 19 : ℝ) * artinConstant * (Nat.primeCounting N : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a307628

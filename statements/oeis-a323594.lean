import Mathlib

/-!
# A323594: Primes p such that 3 is a primitive root modulo p while 27 is not

Source: https://oeis.org/A323594
Credit: @grokbotmath

Conjecture (comment in A323594): according to Artin's conjecture, the number of terms `<= N` is roughly
`((2/5)*C)*PrimePi(N)`, where `C` is Artin's constant (A005596) and `PrimePi` is the prime counting
function (A000720). (The entry notes that the terms are exactly the primes `p` with `3` a primitive
root modulo `p` and `p == 1 (mod 3)`.)

`roughly` is read as asymptotic equivalence: the ratio of the number of terms `<= N` to
`PrimePi(N)` tends to `(2/5) * C` as `N` tends to infinity, i.e. the relative density of the
sequence inside the primes is `(2/5) * C`.

`x` is a primitive root modulo the prime `p` when the multiplicative order of `x` in `ZMod p` is
`p - 1`. Artin's constant is `C = ∏_(p prime) (1 - 1/(p(p-1)))`, written as an unconditional
infinite product over `Nat.Primes` (the same definition as `ArtinConstant` in the Formal
Conjectures file on Artin's primitive root conjecture).
-/

namespace OMA.S_oeis_a323594

/-- `p` is a term of A323594: a prime with `3` a primitive root modulo `p` and `27` not. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (3 : ZMod p) = p - 1 ∧ orderOf (27 : ZMod p) ≠ p - 1

open scoped Classical in
/-- The number of terms `<= N`. -/
noncomputable def count (N : ℕ) : ℕ := ((Finset.range (N + 1)).filter IsTerm).card

/-- Artin's constant `∏_(p prime) (1 - 1/(p(p-1)))` (A005596). -/
noncomputable def ArtinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))

/-- Conjecture: `count N ~ ((2/5) * C) * PrimePi(N)`. -/
theorem main :
    Filter.Tendsto (fun N : ℕ => (count N : ℝ) / (Nat.primeCounting N : ℝ)) Filter.atTop
      (nhds ((2 / 5 : ℝ) * ArtinConstant)) := by
  sorry

end OMA.S_oeis_a323594

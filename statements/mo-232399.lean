import Mathlib

/-!
# Bounded partial sums for the sifted characters induced from `χ₃`

Source: https://mathoverflow.net/questions/232399
Credit: @MBMMurad

Let `χ₃` be the nonprincipal character modulo 3. For the `N`-th prime `P_N`, the character
`χ^{P_N}` induced modulo `3·P_1⋯P_N` agrees with `χ₃` on integers coprime to `P_1⋯P_N` and
vanishes on the others. The asker's feeling: "for a fixed constant M (big enough) we can find an
infinity of induced characters with this maximum lower than M", where the maximum is
`max_x |∑_{n=1}^{x} χ^{P_N}(n)|`. We state this positive answer.

Conventions: the character indexed by the prime `y = P_N` is `chi y`, which zeroes the multiples of
every prime `≤ y` (`primeProduct y = P_1⋯P_N`). `chi y` is periodic with period dividing
`3 · primeProduct y` and has sum `0` over a period, so the partial sums are periodic and their
maximum over all `x ≥ 0` equals the maximum over `0 ≤ x ≤ 3 · primeProduct y` (`maxAbsSum y`).
"Infinitely many induced characters" means primes `y` beyond every bound `B`.
-/

namespace OMA.S_mo_232399

/-- The product of all primes at most `y` (`1` if there are none). -/
def primeProduct (y : ℕ) : ℕ :=
  ((Finset.range (y + 1)).filter Nat.Prime).prod id

/-- `χ₃` with the values at multiples of the primes `≤ y` replaced by `0`. -/
def chi (y n : ℕ) : ℤ :=
  if Nat.gcd n (primeProduct y) = 1 then
    if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
  else 0

/-- The partial sum `∑_{n=1}^{x} chi y n`. -/
def characterSum (y x : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 x, chi y n

/-- `max_x |∑_{n=1}^{x} chi y n|`, computed over one full period of the partial sums. -/
def maxAbsSum (y : ℕ) : ℕ :=
  (Finset.range (3 * primeProduct y + 1)).sup fun x => (characterSum y x).natAbs

theorem main : ∃ M : ℕ, ∀ B : ℕ, ∃ y : ℕ, y.Prime ∧ B ≤ y ∧ maxAbsSum y < M := by
  sorry

end OMA.S_mo_232399

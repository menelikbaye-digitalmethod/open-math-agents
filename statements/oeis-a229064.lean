import Mathlib.Data.Nat.Prime.Basic

/-!
# A229064: Lesser of Fermi-Dirac twin primes: both a(n)(>=5) and a(n)+2 are in A050376.

Source: https://oeis.org/A229064
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a229064

-- A050376: the Fermi-Dirac primes are `p ^ (2 ^ k)` for a prime `p`.
def IsFermiDiracPrime (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ n = p ^ (2 ^ k)

/-- Fermat primes are the primes `2 ^ (2 ^ k) + 1`. -/
def IsFermatPrime (n : ℕ) : Prop :=
  n.Prime ∧ ∃ k : ℕ, n = 2 ^ (2 ^ k) + 1

/-- The special Fermat primes in the source: both `F - 1` and `F` are in A050376. -/
def IsSpecialFermatPrime (F : ℕ) : Prop :=
  IsFermatPrime F ∧ IsFermiDiracPrime (F - 1) ∧ IsFermiDiracPrime F

/-- The corresponding consecutive pairs, with `(3, 4)` adjoined as in the source. -/
def IsSpecialPair (q : ℕ × ℕ) : Prop :=
  q = (3, 4) ∨ ∃ F : ℕ, IsSpecialFermatPrime F ∧ q = (F - 1, F)

theorem main :
    ({F : ℕ | IsSpecialFermatPrime F} : Set ℕ) = {3, 5, 17, 257, 65537} ∧
      ({q : ℕ × ℕ | IsSpecialPair q} : Set (ℕ × ℕ)) =
        {(2, 3), (3, 4), (4, 5), (16, 17), (256, 257), (65536, 65537)} := by
  sorry

end OMA.S_oeis_a229064


import Mathlib

/-!
# OEIS A216371: odd primes with one coach

Source: https://oeis.org/A216371
Credit: Sudharsan Rajendiran

A216371 lists the odd primes `p` with A135303((p-1)/2) = 1, where
A135303(n) = phi(2n+1) / (2 A003558(n)) is the number of coaches of `2n+1` and A003558(n) is the
least `m > 0` with `2^m ≡ ±1 (mod 2n+1)`. The entry states the conjecture relating to odd integers:
iff an integer is in A216371 and is of the form `4q - 1` or `4q + 1` (`q > 0`), then the top row of
its coach (cf. A003558) is composed of a permutation of the first `q` odd integers
(examples: 11 = 4*3 - 1 has top row `[1, 5, 3]`; 13 = 4*3 + 1 has top row `[1, 3, 5]`).

Conventions: we read the conjecture as a biconditional over odd integers `b ≥ 3` (every such `b`
is `4q - 1` or `4q + 1` with `q = (b + 1) / 4`, integer division): `b` is in A216371 iff the top
row of the coach of `b` is a permutation of `1, 3, ..., 2q - 1`. The top row of the coach of `b`
(Hilton and Pedersen) is obtained by starting at `1` and repeatedly replacing `x` by the odd part
of `b - x` (e.g. for `b = 11`: `11 - 1 = 2*5`, `11 - 5 = 2*3`, `11 - 3 = 2^3*1`), until `1`
returns; its length is the minimal period of `1` under this map.
-/

namespace OMA.S_oeis_a216371

/-- A003558(n): the least `m > 0` with `2^m ≡ 1` or `2^m ≡ -1 (mod 2n+1)`. -/
noncomputable def A003558 (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (2 ^ m ≡ 1 [MOD 2 * n + 1] ∨ (2 * n + 1) ∣ 2 ^ m + 1)}

/-- A135303(n) = phi(2n+1) / (2 A003558(n)): the number of coaches of `2n+1`. -/
noncomputable def A135303 (n : ℕ) : ℕ := Nat.totient (2 * n + 1) / (2 * A003558 n)

/-- Membership in A216371: odd primes `p` with A135303((p-1)/2) = 1. -/
def InA216371 (p : ℕ) : Prop := p.Prime ∧ Odd p ∧ A135303 ((p - 1) / 2) = 1

/-- The odd part of `x`. -/
def oddPart (x : ℕ) : ℕ := x / 2 ^ (x.factorization 2)

/-- One step of the coach of `b`: `x ↦` the odd part of `b - x`. -/
def step (b x : ℕ) : ℕ := oddPart (b - x)

/-- The top row of the coach of `b`: `1, step 1, step (step 1), ...` over one full period. -/
noncomputable def topRow (b : ℕ) : List ℕ :=
  (List.range (Function.minimalPeriod (step b) 1)).map (fun i => (step b)^[i] 1)

/-- Conjecture: an odd integer `b = 4q ± 1 ≥ 3` is in A216371 iff the top row of its coach is a
permutation of the first `q` odd integers. -/
theorem main :
    ∀ b : ℕ, Odd b → 3 ≤ b →
      (InA216371 b ↔ (topRow b).Perm ((List.range ((b + 1) / 4)).map (fun i => 2 * i + 1))) := by
  sorry

end OMA.S_oeis_a216371

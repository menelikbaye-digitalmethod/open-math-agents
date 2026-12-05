import Mathlib

/-!
# A307864: a(n) is the number of natural bases b < 2n+1 such that b^n == 1 (mod 2n+1).

Status: open conjecture (Thomas Ordowski, May 02 2019).

Source: https://oeis.org/A307864

Thomas Ordowski's sequence (offset 0, data 0, 1, 2, 3, 2, 5, 6, 1, 8, ...). The natural bases are 1, 2, ..., 2n
(as in the programs of the entry; this reproduces a(0) = 0).
Conjecture (in the entry): if 2n+1 is an absolute Euler pseudoprime, then a(n) = phi(2n+1).
Absolute Euler pseudoprimes are defined in A033181: odd composite numbers m such that b^((m-1)/2) == +-1 (mod m)
for every b coprime to m. Here the congruences are stated in ZMod m, and composite means m > 1 and not prime.
-/

namespace OMA.S_oeis_a307864

/-- a(n): the number of bases 1 ≤ b ≤ 2n with b^n ≡ 1 (mod 2n+1). -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (2 * n + 1)).filter (fun b => b ^ n ≡ 1 [MOD 2 * n + 1])).card

/-- Absolute Euler pseudoprimes (A033181): odd composite numbers m with b^((m-1)/2) ≡ ±1 (mod m) for every b
coprime to m. -/
def IsAbsEulerPsp (m : ℕ) : Prop :=
  Odd m ∧ 1 < m ∧ ¬ m.Prime ∧
    ∀ b : ℕ, Nat.Coprime b m → ((b : ZMod m) ^ ((m - 1) / 2) = 1 ∨ (b : ZMod m) ^ ((m - 1) / 2) = -1)

theorem main : ∀ n : ℕ, IsAbsEulerPsp (2 * n + 1) → a n = Nat.totient (2 * n + 1) := by
  sorry

end OMA.S_oeis_a307864

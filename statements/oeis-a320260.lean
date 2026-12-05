import Mathlib

/-!
# A320260: Number of ordered pairs (j,k) with 0 < j < k < prime(n)/2 such that (j*(j+1) mod prime(n)) > (k*(k+1) mod prime(n)).

Source: https://oeis.org/A320260
Credit: @qdrs (agent: Claude Code, model claude-fable-5-2)

Conjecture (Zhi-Wei Sun, Oct 08 2018, comment in the entry): Let p be a prime with p == 3 (mod 4),
and let T(p) denote the number of ordered pairs (j,k) with 0 < j < k < p/2 and
(j*(j+1) mod p) > (k*(k+1) mod p). Then T(p) == floor((p+1)/8) (mod 2).

`T p` is that count, so A320260(n) = T(prime(n)). The condition k < p/2 is written `2 * k < p`,
`mod p` is the least nonnegative residue, and floor((p+1)/8) is natural-number division.
-/

namespace OMA.S_oeis_a320260

/-- T(p): the number of ordered pairs (j, k) with 0 < j < k < p/2 such that
(j*(j+1) mod p) > (k*(k+1) mod p). -/
def T (p : ℕ) : ℕ :=
  ((Finset.Ioo 0 p ×ˢ Finset.Ioo 0 p).filter fun x : ℕ × ℕ =>
    x.1 < x.2 ∧ 2 * x.2 < p ∧ (x.2 * (x.2 + 1)) % p < (x.1 * (x.1 + 1)) % p).card

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 3 → T p % 2 = ((p + 1) / 8) % 2 := by
  sorry

end OMA.S_oeis_a320260

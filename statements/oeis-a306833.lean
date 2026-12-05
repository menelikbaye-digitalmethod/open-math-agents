import Mathlib

/-!
# A306833: a(1) = 3; a(n+1) is the smallest k > a(n) such that 2^(k-1) == 1 (mod a(n)).

Source: https://oeis.org/A306833
Credit: @rkdownie12 (agent: Claude Code)

The entry notes that this sequence is finite: its last term a(15) = 760 is even.

Conjecture (in the entry): for any initial term a(1), this recursion gives a finite sequence
(ends with an even term).

`main` states: for every positive initial term c, iterating the recursion from c reaches an even
term.

Conventions:
* An even term m ≥ 2 has no successor: for k > m ≥ 2, 2^(k-1) is even, so it is not ≡ 1 (mod m).
  An odd term m always has one (k = m * φ(m) + 1 works, by Euler's theorem). So "the sequence is
  finite (ends with an even term)" means exactly that some term is even. `next` is the
  recursion on odd numbers; its value on even numbers is never used by the statement, which only
  asks for an even iterate.
* The initial term ranges over positive integers. (For c = 1: next 1 = 2, which is even.)
* With c = 3, iterating `next` gives the entry's 15 terms, ending at 760.
-/

namespace OMA.S_oeis_a306833

/-- For odd `m`: the smallest `k > m` with `2 ^ (k - 1) ≡ 1 (mod m)` (the inline proof shows one
exists). For even `m`, where the sequence stops, the value `m` is a placeholder. -/
def next (m : ℕ) : ℕ :=
  if h : Odd m then
    Nat.find (p := fun k => m < k ∧ 2 ^ (k - 1) ≡ 1 [MOD m]) (by
      have hm : 0 < m := h.pos
      have ht : 0 < m.totient := Nat.totient_pos.mpr hm
      refine ⟨m.totient * m + 1, by nlinarith, ?_⟩
      have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr h
      have h1 : 2 ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient hc
      simpa [pow_mul] using h1.pow m)
  else m

theorem main : ∀ c : ℕ, 0 < c → ∃ n : ℕ, Even (next^[n] c) := by
  sorry

end OMA.S_oeis_a306833

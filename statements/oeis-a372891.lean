import Mathlib

/-!
# A372891: anti-elite primes that are not prime factors of Fermat numbers

Source: https://oeis.org/A372891
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A prime `p` is anti-elite (A128852) if only finitely many Fermat numbers `F_n = 2^(2^n) + 1`
are quadratic non-residues modulo `p`. A372891 lists the anti-elite primes that do not divide
any Fermat number (A023394 lists the prime factors of Fermat numbers):
2, 13, 97, 193, 241, 673, 769, 2689, 5953, 8929, 12289, ...

Conjecture (OEIS comment): all terms `>= 97` are congruent to 1 modulo 8. (The entry notes
that every factor of Fermat numbers `>= 17` is congruent to 1 modulo 8.)

Formalization notes:
* `AntiElite p` says that `F_n` is a square in `ZMod p` for all sufficiently large `n`. For a
  prime that divides no Fermat number, `F_n` is never 0 modulo `p`, so this is the same as
  `F_n` being a quadratic residue for all large `n`.
* With this definition the primes below 120000 that are anti-elite and divide no Fermat
  number are exactly the first terms of the entry.
-/

namespace OMA.S_oeis_a372891

/-- `p` is anti-elite: `F_n = 2^(2^n) + 1` is a square modulo `p` for all large `n`. -/
def AntiElite (p : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSquare ((Nat.fermatNumber n : ℕ) : ZMod p)

/-- Every anti-elite prime `p ≥ 97` dividing no Fermat number is `≡ 1 (mod 8)`. -/
theorem main :
    ∀ p : ℕ, p.Prime → 97 ≤ p → AntiElite p → (∀ m : ℕ, ¬ p ∣ Nat.fermatNumber m) →
      p % 8 = 1 := by
  sorry

end OMA.S_oeis_a372891

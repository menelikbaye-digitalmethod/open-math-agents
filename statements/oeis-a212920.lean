import Mathlib

/-!
# OEIS A212920: Carmichael numbers in the residue classes 1729 mod 126m and 1729 mod 234m

Source: https://oeis.org/A212920
A212920 lists the Carmichael numbers divisible by 1729 (1729, 63973, 126217, 188461, 748657,
997633, ...). The entry states (Marius Coman, May 31 2012):
Conjecture 1: if `m*126 + n = 1729` and `m*126 > n`, then there are infinitely many Carmichael
numbers `C` with `C mod m*126 = n`.
Conjecture 2: if `m*234 + n = 1729` and `m*234 > n`, then there are infinitely many Carmichael
numbers `C` with `C mod m*234 = n`.
(Its note (5) only says that the case `m = 7` of Conjecture 2, `C mod 1638 = 91`, is the case
`m = 13` of Conjecture 1.) We state Conjectures 1 and 2 together.

Conventions. A Carmichael number (A002997) is a composite `C > 1` with `b^(C-1) ≡ 1 (mod C)` for
every `b` coprime to `C`. `m` and `n` are natural numbers, as the entry says in its Conjecture 4,
so the hypotheses leave `m = 7, ..., 13` in Conjecture 1 and `m = 4, ..., 7` in Conjecture 2,
which are exactly the cases the entry works out. "There exists a series with infinitely many
Carmichael terms of the form C mod M = n" is read as: the set of Carmichael numbers `C` with
`C % M = n` is infinite. The entry's sentence for Conjecture 1 writes the modulus as `m*234`,
but its hypothesis uses `m*126` and all seven worked cases use `m*126` (`C mod 882 = 847` for
`m = 7`, ..., `C mod 1638 = 91` for `m = 13`), each containing 1729; with modulus `m*234`
the number 1729 itself would not lie in the class (e.g. `1729 mod 1638 = 91 ≠ 847`). So we take
the modulus `m*126` in Conjecture 1. The entry's Conjecture 3 (moduli `m*342`) and its
generalization Conjecture 4 are not part of this statement.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a212920

/-- Carmichael numbers (A002997): composite `C > 1` with `b ^ (C - 1) ≡ 1 [MOD C]` for every
`b` coprime to `C`. -/
def IsCarmichael (C : ℕ) : Prop :=
  1 < C ∧ ¬ C.Prime ∧ ∀ b : ℕ, Nat.Coprime b C → b ^ (C - 1) ≡ 1 [MOD C]

theorem main :
    (∀ m n : ℕ, m * 126 + n = 1729 → n < m * 126 →
      {C : ℕ | IsCarmichael C ∧ C % (m * 126) = n}.Infinite) ∧
    (∀ m n : ℕ, m * 234 + n = 1729 → n < m * 234 →
      {C : ℕ | IsCarmichael C ∧ C % (m * 234) = n}.Infinite) := by
  sorry

end OMA.S_oeis_a212920

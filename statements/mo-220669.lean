import Mathlib

/-!
# Recovering a residue from two coprime moduli

The question asks whether `N mod M` can be computed from the residues of `N` modulo prime powers without
the Chinese Remainder Theorem. Formalized here: the two-modulus Chinese Remainder Theorem those residues
rest on: for coprime `m` and `n`, any residues `a mod m` and `b mod n` have a common lift `x`.

Source: https://mathoverflow.net/questions/220669
-/

namespace OMA.S_mo_220669

theorem main : ∀ m n a b : ℕ, Nat.Coprime m n → ∃ x : ℕ, x % m = a % m ∧ x % n = b % n := by
  sorry

end OMA.S_mo_220669

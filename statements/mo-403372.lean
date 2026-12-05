import Mathlib

/-!
# Exact survivor count over one period of a two-modulus sieve

Source: https://mathoverflow.net/questions/403372
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question's product approximation becomes exact over a complete
period. We verify this for two positive coprime moduli, deleting two
distinct residue classes for each. The two coordinates of the Chinese
remainder map are reduction modulo the respective moduli.
-/

namespace OMA.S_mo_403372

def survivors (p q : ℕ) [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (a b : ZMod p) (c d : ZMod q) : Finset (ZMod (p*q)) :=
  Finset.univ.filter fun x =>
    let r := ZMod.chineseRemainder hpq x
    r.1 ≠ a ∧ r.1 ≠ b ∧ r.2 ≠ c ∧ r.2 ≠ d

theorem main : ∀ (p q : ℕ) [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (a b : ZMod p) (c d : ZMod q), a ≠ b → c ≠ d →
    (survivors p q hpq a b c d).card = (p-2)*(q-2) := by
  sorry

end OMA.S_mo_403372
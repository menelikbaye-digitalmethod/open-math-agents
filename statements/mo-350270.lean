import Mathlib

/-!
# Exact residue counts for the twin-prime sieve model

Source: https://mathoverflow.net/questions/350270/is-there-a-link-with-the-probabilistic-model-for-prime-numbers
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the twin-prime example, we verify the full-period residue
count. A residue survives when both it and its translate by two
are units. Counts multiply at coprime moduli and equal one at
two, or p minus two at an odd prime p.
-/

namespace OMA.S_mo_350270

def surviving (n : ℕ) :=
  {a : ZMod n // IsUnit a ∧ IsUnit (a+2)}

noncomputable def count (n : ℕ) : ℕ := Nat.card (surviving n)

theorem main :
    (∀ m n : ℕ, m.Coprime n → count (m*n) = count m * count n) ∧
    (∀ p : ℕ, p.Prime → count p = if p=2 then 1 else p-2) := by
  sorry

end OMA.S_mo_350270
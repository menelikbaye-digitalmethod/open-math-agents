import Mathlib

/-!
# A parity obstruction for prime polynomial pairs

Source: https://mathoverflow.net/questions/48669
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

If an integer polynomial takes an even value at 1, its only
possible positive prime value at an odd prime input is 2. Thus
the set of prime outputs in the question has at most the two
candidates 2 and the output at input 2.
-/

namespace OMA.S_mo_48669

theorem main : ∀ (f : Polynomial ℤ) (he : 2 ∣ f.eval 1) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : f.eval (p:ℤ) = q), p = 2 ∨ q = 2 := by
  sorry

end OMA.S_mo_48669

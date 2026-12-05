import Mathlib

/-!
# The Artin–Schreier finiteness hypothesis over finite rings

Source: https://mathoverflow.net/questions/10449/artin-schreier-theorem-for-rings
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We exclude finite base rings from the proposed ring analogue. Every
nontrivial commutative algebra that is a finite module over a finite
ring has a monic polynomial without a root in the algebra. Thus it
cannot have the monic-root property of a total integral closure.
-/

namespace OMA.S_mo_10449

theorem main : ∀ (A B : Type) [CommRing A] [Finite A] [CommRing B] [Nontrivial B] [Algebra A B] [Module.Finite A B],
    ∃ p : Polynomial B, p.Monic ∧ ∀ b : B, p.eval b ≠ 0 := by
  sorry

end OMA.S_mo_10449

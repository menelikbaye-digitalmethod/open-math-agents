import Mathlib

/-!
# Finite-dimensional irreducible representations of a p-adic group

Source: https://mathoverflow.net/questions/336313
Credit: @harryxo

The question asks for examples of finite-dimensional irreducible complex representations of
$\mathrm{SL}_2(\mathbb{Q}_p)$. The assertion below gives a two-dimensional example for every prime.

Formalization notes
* The prime parameter is encoded by `Fact p.Prime`. The p-adic field and the determinant-one
  matrix group are Mathlib's `Padic p` and `Matrix.SpecialLinearGroup`.
* The representation acts on the two-dimensional complex space `Fin 2 → ℂ`.
  The source asks for examples of abstract representations and does not impose smoothness.
* Irreducibility is Mathlib's condition that the zero and full subrepresentations
  are distinct and are the only subrepresentations. A disproof would rule out
  every two-dimensional irreducible example for some prime.
-/

namespace OMA.S_mo_336313

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ∃ ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ),
      ρ.IsIrreducible := by
  sorry

end OMA.S_mo_336313

import Mathlib

/-!
Source: https://mathoverflow.net/questions/439858
Formalization: AI-generated with Codex, submitted by @Genbox.

If two members of a family of complex-valued functions satisfy a nonzero
polynomial relation, the entire family does too. This is the forward
implication in the question for any common domain, including a domain on
which the elliptic functions are finite. The converse is not addressed.
-/

namespace OMA.S_mo_439858

theorem main : ∀ (n : ℕ) (D : Type) (e : Fin 2 ↪ Fin n) (f : Fin n → D → ℂ)
    (P : MvPolynomial (Fin 2) ℂ), P ≠ 0 →
    (∀ z : D, MvPolynomial.eval (fun i => f (e i) z) P = 0) →
    ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧ ∀ z : D, MvPolynomial.eval (fun i => f i z) Q = 0 := by
  sorry

end OMA.S_mo_439858
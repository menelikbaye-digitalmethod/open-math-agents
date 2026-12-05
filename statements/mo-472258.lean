import Mathlib

/-!
# Effective computation of square roots of algebraic numbers

Source: https://mathoverflow.net/questions/472258
-- Credit: @max-otc

An algebraic number `α` is represented by a tuple `(f, x, y, r) ∈ ℚ[x] × ℚ³`, where `f` is the
minimal polynomial of `α` and `α` is the unique root of `f` inside the circle centred at
`(x, y)` (that is, `x + y i`) of radius `r` in the complex plane.

Question: can we effectively compute the square roots of an algebraic number? That is, given
such a finite representation of an algebraic number, can we find a square root of it expressed
in the same finite representation?

Conventions: a polynomial is given by its list of rational coefficients, lowest degree first
(`poly`). A tuple `(c, x, y, r)` represents `α` when `poly c` is monic and irreducible (so it is
the minimal polynomial of `α`), `α` is a root of it, `α` lies in the open disk of radius `r`
around `x + y i`, and every other root of `poly c` lies outside this open disk. Tuples are
encoded as natural numbers via `Encodable`. The claim is that some computable `g : ℕ → ℕ` sends
the code of any representation of `α` to the code of a representation of some square root of `α`.
-/

namespace OMA.S_mo_472258

/-- Finite representation data: coefficients of `f` (lowest degree first), and `x, y, r`. -/
abbrev Rep := List ℚ × ℚ × ℚ × ℚ

/-- The polynomial in `ℚ[X]` with the given coefficients, lowest degree first. -/
noncomputable def poly (c : List ℚ) : Polynomial ℚ :=
  c.foldr (fun a p => Polynomial.C a + Polynomial.X * p) 0

/-- The tuple `(f, x, y, r)` represents the algebraic number `α`. -/
def Represents (t : Rep) (α : ℂ) : Prop :=
  (poly t.1).Monic ∧ Irreducible (poly t.1) ∧
  Polynomial.aeval α (poly t.1) = 0 ∧
  ‖α - ((t.2.1 : ℂ) + (t.2.2.1 : ℂ) * Complex.I)‖ < (t.2.2.2 : ℝ) ∧
  ∀ β : ℂ, Polynomial.aeval β (poly t.1) = 0 → β ≠ α →
    (t.2.2.2 : ℝ) ≤ ‖β - ((t.2.1 : ℂ) + (t.2.2.1 : ℂ) * Complex.I)‖

theorem main :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ (n : ℕ) (t : Rep) (α : ℂ),
        (Encodable.decode n : Option Rep) = some t → Represents t α →
          ∃ (t' : Rep) (β : ℂ),
            (Encodable.decode (g n) : Option Rep) = some t' ∧
            β ^ 2 = α ∧ Represents t' β := by
  sorry

end OMA.S_mo_472258

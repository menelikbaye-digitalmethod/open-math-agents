import Mathlib

/-!
# Truth operations guessable by polynomials modulo prime ideals

Source: https://mathoverflow.net/questions/132762
Credit: @JeremyDevs

Question (MathOverflow 132762). For an `n`-ary truth operation `o` (`n ≠ 0`), a ring `B` and a
prime ideal `𝔭 ⊂ B`, call `(o, 𝔭, B)` guessable if there is a polynomial
`f_o ∈ B[T_1, …, T_n]` with `[f_o(x_1, …, x_n) ∈ 𝔭] = o([x_1 ∈ 𝔭], …, [x_n ∈ 𝔭])` for all
`x_1, …, x_n ∈ B`, and call `o` easy if every triple `(o, 𝔭, B)` is guessable. Projections and
`∨` are easy (via `T_i` and `T_1 ⋯ T_n`). Which truth operations are easy?

The answer: the only easy operations are the constant `True`, the constant `False` and the
operations that apply OR to a subset of the variables. `main` states this classification.

Conventions:
* Rings are commutative with `1` and live in `Type`.
* A truth operation is encoded as a predicate `o` on subsets of `Fin n`: the tuple of truth
  values `([x_1 ∈ 𝔭], …, [x_n ∈ 𝔭])` is the set `{i | x i ∈ 𝔭}` of true coordinates.
* As in the question, the polynomial may depend on the triple `(o, 𝔭, B)`.
* OR over a set `S` of variables is `T ↦ (S ∩ T).Nonempty`; `S = ∅` gives constant `False`.
-/

namespace OMA.S_mo_132762

/-- `o` is easy: every triple `(o, 𝔭, B)` with `𝔭` prime is guessable over `B`. -/
def Easy {n : ℕ} (o : Set (Fin n) → Prop) : Prop :=
  ∀ (B : Type) [CommRing B] (p : Ideal B), p.IsPrime →
    ∃ f : MvPolynomial (Fin n) B, ∀ x : Fin n → B,
      (MvPolynomial.eval x f ∈ p ↔ o {i | x i ∈ p})

/-- The easy operations are exactly constant `True` and OR over a subset of the variables
(the empty subset giving constant `False`). -/
theorem main : ∀ n : ℕ, 0 < n → ∀ o : Set (Fin n) → Prop,
    Easy o ↔ ((∀ T, o T) ∨ ∃ S : Set (Fin n), ∀ T, (o T ↔ (S ∩ T).Nonempty)) := by
  sorry

end OMA.S_mo_132762

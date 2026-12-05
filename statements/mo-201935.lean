import Mathlib

/-!
# A question on Pythagorean triples

Source: https://mathoverflow.net/questions/201935 (Stanley Yao Xiao, 4 April 2015).
Credit: @yhay81

A Pythagorean triple is `(a, b, c) ∈ ℕ³` with `a^2 + b^2 = c^2`. The question asks for a
characterization of the triples for which `a * b` is a square residue modulo `c^2`.

The comments on the question reduce this to the residue `2`: since
`(a + b)^2 = c^2 + 2ab`, the number `2ab` is always a square modulo `c^2`, and therefore
`ab` is a square modulo `c^2` exactly when `2` is. This statement records both steps:

* for every Pythagorean triple, `2ab` is a square in `ZMod (c^2)`;
* for every primitive Pythagorean triple (`gcd(a, b) = 1`), `ab` is a square in `ZMod (c^2)`
  if and only if `2` is a square in `ZMod (c^2)`.

The second step needs the triple to be primitive: then `a`, `b` and `a + b` are all prime
to `c`, which is what makes the division by `a + b` possible.

Not stated here: the explicit description of the moduli `c^2` for which `2` is a square
(a condition on the prime factors of `c`), and the non-primitive triples.
-/

namespace OMA.S_mo_201935

/-- `2ab` is always a square modulo `c^2`, and for a primitive triple `ab` is a square modulo
`c^2` exactly when `2` is. -/
theorem main :
    (∀ a b c : ℕ, a ^ 2 + b ^ 2 = c ^ 2 →
      ∃ x : ZMod (c ^ 2), x ^ 2 = 2 * (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2))) ∧
    (∀ a b c : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → Nat.Coprime a b →
      ((∃ x : ZMod (c ^ 2), x ^ 2 = (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2))) ↔
        ∃ y : ZMod (c ^ 2), y ^ 2 = 2)) := by
  sorry

end OMA.S_mo_201935

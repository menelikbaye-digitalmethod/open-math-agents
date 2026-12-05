import Mathlib

/-!
# Arithmetic of the cubic forms of level 7

Source: https://arxiv.org/abs/2610.06521 (Santiago Arango-Piñeros, David Zureick-Brown,
*7-adic Galois representations of elliptic curves over the rationals via Kummer descent*, Lemma lem:arithmetic-of-forms in Section 2 (The equations);
the forms are defined in equation eq:the-cubic-forms of the introduction and just before the lemma)

> $F_{\ns}(\x,\y) := \x^3 - 7\x^2\y + 7\x\y^2 + 7\y^3$,
> $F_{\spc}(\x,\y) := \x^3 - 4\x^2\y + 3\x\y^2 + \y^3$,
> $H_{\ns}(\x,\y) := 4\x(\x^{2}+7\y^{2})(\x^{2}-7\x\y+14\y^{2})(5\x^{2}-14\x\y-7\y^{2})$,
> $H_{\spc}(\x,\y) := (\x+\y)(\x^{2}-5\x\y+\y^{2})(\x^{2}-5\x\y+8\y^{2})
>                  (\x^{4}-5\x^{3}\y+8\x^{2}\y^{2}-7\x\y^{3}+7\y^{4})$.
>
> Lemma. Let $x,y$ be coprime integers.
> (1) The greatest common divisor of $F_{\ns}(x,y)$ and $H_{\ns}(x,y)$ divides $2^{21}7^{7}$, and
> that of $xH_{\spc}(x,y)$ and $yF_{\spc}(x,y)$ divides $7^{7}$. Moreover $\gcd(y,F(x,y)) = 1$
> for both forms.
> (2) $v_7(F(x,y)) \leq 1$ for both forms. Moreover: (a) $7 \mid F_{\ns}(x,y)$ if and only if
> $7 \mid x$; (b) $7 \mid F_{\spc}(x,y)$ if and only if $7 \mid x+y$.
> (3) $v_2(F_{\ns}(x,y)) \in \{0,3\}$, with value $3$ exactly when $x$ and $y$ are both odd; and
> $F_{\spc}(x,y)$ is odd.
> (4) $F_{\ns}(\x,\y) = F_{\spc}(\x-5\y,\,-2\y)$.

What is stated: the whole lemma, all four items. Items (1)-(3) for coprime integers `x, y`;
item (4) is a polynomial identity in the variables, stated as an identity of the integer-valued
functions for all integers `x, y` (equivalent, since ℤ is infinite).

Conventions: `Fns`, `Fsp`, `Hns`, `Hsp` are the four forms above evaluated at integers. Coprime is
`Int.gcd x y = 1`; the gcd of two integers is `Int.gcd` (a natural number), and the divisibility
claims of (1) are in ℕ. `v_p` is `padicValInt p` (for coprime `x, y` the values `F(x,y)` are
nonzero, so the convention `padicValInt p 0 = 0` plays no role). Odd is Mathlib's `Odd`.
-/

namespace OMA.S_arxiv_2610_06521

/-- The non-split cubic form `F_ns(x, y) = x^3 - 7x^2y + 7xy^2 + 7y^3`. -/
def Fns (x y : ℤ) : ℤ := x ^ 3 - 7 * x ^ 2 * y + 7 * x * y ^ 2 + 7 * y ^ 3

/-- The split cubic form `F_sp(x, y) = x^3 - 4x^2y + 3xy^2 + y^3`. -/
def Fsp (x y : ℤ) : ℤ := x ^ 3 - 4 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3

/-- The form `H_ns` of degree 7 (numerator of the non-split j-map is `H_ns^3`). -/
def Hns (x y : ℤ) : ℤ :=
  4 * x * (x ^ 2 + 7 * y ^ 2) * (x ^ 2 - 7 * x * y + 14 * y ^ 2) * (5 * x ^ 2 - 14 * x * y - 7 * y ^ 2)

/-- The form `H_sp` of degree 9 (numerator of the split j-map is `x H_sp^3`). -/
def Hsp (x y : ℤ) : ℤ :=
  (x + y) * (x ^ 2 - 5 * x * y + y ^ 2) * (x ^ 2 - 5 * x * y + 8 * y ^ 2) *
    (x ^ 4 - 5 * x ^ 3 * y + 8 * x ^ 2 * y ^ 2 - 7 * x * y ^ 3 + 7 * y ^ 4)

theorem main :
    (∀ x y : ℤ, Int.gcd x y = 1 →
      (Int.gcd (Fns x y) (Hns x y) ∣ 2 ^ 21 * 7 ^ 7 ∧
        Int.gcd (x * Hsp x y) (y * Fsp x y) ∣ 7 ^ 7 ∧
        Int.gcd y (Fns x y) = 1 ∧ Int.gcd y (Fsp x y) = 1) ∧
      (padicValInt 7 (Fns x y) ≤ 1 ∧ padicValInt 7 (Fsp x y) ≤ 1 ∧
        ((7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x) ∧ ((7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x + y)) ∧
      ((padicValInt 2 (Fns x y) = 0 ∨ padicValInt 2 (Fns x y) = 3) ∧
        (padicValInt 2 (Fns x y) = 3 ↔ Odd x ∧ Odd y) ∧ Odd (Fsp x y))) ∧
    (∀ x y : ℤ, Fns x y = Fsp (x - 5 * y) (-2 * y)) := by
  sorry

end OMA.S_arxiv_2610_06521

import Mathlib

/-!
# OEIS A344409: positive discriminants of orders of quadratic fields with class number 3

Source: https://oeis.org/A344409
Credit: Sudharsan Rajendiran

A344409 lists the positive non-square discriminants `D` (so `D ≡ 0, 1 (mod 4)`) of orders of
real quadratic fields whose (wide) class number is 3, i.e. whose form class group modulo
`{I, -I}` has order 3 (the entry's PARI program uses `quadclassunit(D)[2] == [3]`). A133315 is the
analogous list for class number 1.

Conjecture (Jianing Song, in the entry): if a term `k` is congruent to 4 modulo 16, then `k/4` is
either a term of A344409 or of A133315; if a term `k` is congruent to 0 modulo 16, then `k/4` is
a term of A344409. (The entry's second conjecture, involving discriminants of totally real cubic
fields A006832, is not stated here.)

Formalization conventions: a binary quadratic form `a x^2 + b x y + c y^2` is a triple
`(a, b, c)` of integers, with discriminant `b^2 - 4 a c`; it is primitive if `gcd(a, b, c) = 1`.
The wide class number `h(D)` is the number of classes of primitive forms of discriminant `D`
under the relation `g(x, y) = det(M) * f(p x + q y, r x + s y)` for some integer matrix
`M = [[p, q], [r, s]]` of determinant `±1`. Proper (`SL_2(ℤ)`) equivalence alone gives the
narrow (form) class group; allowing determinant `-1` with the sign twist identifies each class
`C` with `-I * C`, which gives the quotient by `{I, -I}`. This was checked in Python against
all listed terms of A344409 and the first terms of A133315, and the conjecture was checked
for all terms `k < 8000`.
-/

namespace OMA.S_oeis_a344409

/-- Evaluate the binary quadratic form `(a, b, c)` at `(x, y)`. -/
def ev (f : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- The discriminant `b^2 - 4 a c`. -/
def disc (f : ℤ × ℤ × ℤ) : ℤ := f.2.1 ^ 2 - 4 * f.1 * f.2.2

/-- Primitive forms of discriminant `D`. -/
def Forms (D : ℤ) : Type := {f : ℤ × ℤ × ℤ // disc f = D ∧ Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1}

/-- Wide equivalence: `g = det(M) * (f ∘ M)` for an integer matrix `M` of determinant `±1`. -/
def WideEquiv (f g : ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧
    ∀ x y : ℤ, ev g x y = (p * s - q * r) * ev f (p * x + q * y) (r * x + s * y)

/-- The wide class number of discriminant `D`. -/
noncomputable def h (D : ℤ) : ℕ :=
  Nat.card (Quot (fun f g : Forms D => WideEquiv f.1 g.1))

/-- `D` is a positive non-square discriminant of a quadratic order. -/
def IsDisc (D : ℤ) : Prop := 0 < D ∧ ¬ IsSquare D ∧ (D % 4 = 0 ∨ D % 4 = 1)

/-- Membership in A344409. -/
def InA344409 (D : ℤ) : Prop := IsDisc D ∧ h D = 3

/-- Membership in A133315. -/
def InA133315 (D : ℤ) : Prop := IsDisc D ∧ h D = 1

theorem main :
    ∀ k : ℤ, InA344409 k →
      (k % 16 = 4 → InA344409 (k / 4) ∨ InA133315 (k / 4)) ∧
      (k % 16 = 0 → InA344409 (k / 4)) := by
  sorry

end OMA.S_oeis_a344409

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# OEIS A375729: k-normal polynomials over finite fields via normal-basis words

Source: https://oeis.org/A375729 (OEIS Foundation, CC BY-SA 4.0).

A monic irreducible polynomial of degree `n` in `F_q[x]` is `k`-normal if the
`F_q`-span of its roots in `F_{q^n}` (equivalently, expressed as `q`-ary words
with respect to any normal basis) has dimension `n - k`.

Conjecture (Geoffrey Critzer, OEIS A375729):
Let `alpha` be in `F_q^n`, written as a `q`-ary word `w` with respect to the
standard polynomial basis `(1, x, x^2, ..., x^(n-1))`, and let `beta` in
`F_{q^n}` be the word `w` interpreted with respect to any normal basis. Then
`beta` is a root of a `k`-normal polynomial (of degree `n`) if and only if the
cyclic period of `w` equals `n` and `deg(gcd(alpha, x^n - 1)) = k`.
-/

open scoped BigOperators

namespace OMA.S_oeis_a375729

/-- The polynomial in `F[X]` with coordinates `w` in the standard polynomial basis
`(1, X, X^2, ..., X^(n-1))`. -/
noncomputable def polyOfWord {F : Type} [Semiring F] {n : ℕ} (w : Fin n → F) : Polynomial F :=
  ∑ i : Fin n, Polynomial.C (w i) * Polynomial.X ^ (i : ℕ)

/-- The element of `E` with coordinates `w` in the basis `b`. -/
noncomputable def normalElemOfWord {F E : Type} [Semiring F] [AddCommMonoid E] [Module F E] {n : ℕ}
    (b : Module.Basis (Fin n) F E) (w : Fin n → F) : E :=
  ∑ i : Fin n, w i • b i

/-- The minimal cyclic shift period of the word `w : Fin n → F` equals `p`. -/
def HasPeriod {F : Type} {n : ℕ} (hn : 0 < n) (w : Fin n → F) (p : ℕ) : Prop :=
  IsLeast {d : ℕ | 0 < d ∧ ∀ i : Fin n, w ⟨(i.1 + d) % n, Nat.mod_lt _ hn⟩ = w i} p

/-- A monic irreducible polynomial `P` of degree `n` over `F` is `k`-normal (with respect to a
degree-`n` extension `E / F`) if the `F`-span of its roots in `E` has dimension `n - k`. -/
def IsKNormalPoly {F : Type} [Field F] (E : Type) [Field E] [Algebra F E]
    (n k : ℕ) (P : Polynomial F) : Prop :=
  P.Monic ∧ Irreducible P ∧ P.natDegree = n ∧
    Module.finrank F (Submodule.span F {r : E | Polynomial.aeval r P = 0}) + k = n

theorem main :
    ∀ {F E : Type} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
      {n : ℕ} (hn : 0 < n), Module.finrank F E = n →
      ∀ (θ : E) (b : Module.Basis (Fin n) F E),
        (∀ i : Fin n, b i = θ ^ (Fintype.card F ^ (i : ℕ))) →
      ∀ (w : Fin n → F) (k : ℕ),
        (∃ P : Polynomial F,
          IsKNormalPoly E n k P ∧ Polynomial.aeval (normalElemOfWord b w) P = 0) ↔
        HasPeriod hn w n ∧
          (EuclideanDomain.gcd (polyOfWord w) (Polynomial.X ^ n - 1)).natDegree = k := by
  sorry

end OMA.S_oeis_a375729

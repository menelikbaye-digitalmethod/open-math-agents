import Mathlib

open scoped LaurentPolynomial Classical
open HahnSeries
open Set Module

namespace OMA.S_arxiv_1810_02015

noncomputable section

abbrev Coeff := LaurentPolynomial ℤ
abbrev Series := LaurentSeries ℤ

variable {I X Y : Type} [Fintype I] [AddCommGroup X] [AddCommGroup Y]
variable (P : RootPairing I ℤ X Y)

abbrev ExtendedWeyl := Y × P.weylGroup

def WeylOne : ExtendedWeyl P := (0, 1)

def WeylMul (x y : ExtendedWeyl P) : ExtendedWeyl P :=
  (x.1 + RootPairing.Equiv.coweightEquiv P P x.2.val⁻¹ y.1, x.2 * y.2)

def WeylInv (x : ExtendedWeyl P) : ExtendedWeyl P :=
  (RootPairing.Equiv.coweightEquiv P P x.2.val (-x.1), x.2⁻¹)

def Positive (b : P.Base) (r : I) : Prop :=
  P.root r ∈ AddSubmonoid.closure (P.root '' b.support)

def Length (b : P.Base) (x : ExtendedWeyl P) : ℕ := by
  classical
  exact ∑ r : I, if Positive P b r then
    (P.root' r x.1 - if Positive P b (x.2⁻¹ • r) then 0 else 1).natAbs
    else 0

def Simple (b : P.Base) (x : ExtendedWeyl P) : Prop :=
  Length P b x = 1 ∧ x.1 ∈ Submodule.span ℤ (Set.range P.coroot)

def toSeries (c : Coeff) : Series :=
  HahnSeries.ofSuppBddBelow c.coeff c.coeff.hasFiniteSupport.bddBelow

def sign (n : ℕ) : ℤ := (-1) ^ n

def signed (n : ℕ) : Coeff := LaurentPolynomial.C (sign n)

def regularAtZero (a : Series) : Prop :=
  (∀ n : ℤ, n < 0 → a.coeff n = 0) ∧ a.support.Finite

/--
The standard and the two Kazhdan–Lusztig bases of the equal-parameter affine Hecke algebra.
The triangular, bar-invariant normalized basis uses the coefficients `kl`.
-/
structure HeckeDatum (b : P.Base) (H : Type) [Ring H] [Algebra Coeff H] where
  T : Basis (ExtendedWeyl P) Coeff H
  Tunit : ExtendedWeyl P → Hˣ
  Tunit_eq : ∀ x, (Tunit x : H) = T x
  T_identity : T (WeylOne P) = 1
  T_mul : ∀ x y, Length P b (WeylMul P x y) = Length P b x + Length P b y →
    T x * T y = T (WeylMul P x y)
  T_quadratic : ∀ s, Simple P b s →
    (T s + 1) * (T s - algebraMap Coeff H (LaurentPolynomial.T 2)) = 0
  kl : ExtendedWeyl P → ExtendedWeyl P →₀ Coeff
  kl_diagonal : ∀ x, kl x x = 1
  kl_lower : ∀ x y, y ≠ x → kl x y ≠ 0 →
    Length P b y < Length P b x ∧ ∀ n : ℤ, 0 ≤ n → (kl x y).coeff n = 0
  kl_bar : ∀ x,
    (kl x).sum (fun y p ↦ (p * LaurentPolynomial.T (- (Length P b y : ℤ))) • T y) =
      (kl x).sum (fun y p ↦
        (LaurentPolynomial.invert p * LaurentPolynomial.T (Length P b y : ℤ)) •
          (↑((Tunit (WeylInv P y))⁻¹) : H))
  C : Basis (ExtendedWeyl P) Coeff H
  C_eq : ∀ x, C x =
    (kl x).sum (fun y p ↦
      (signed (Length P b x + Length P b y) * LaurentPolynomial.invert p *
        LaurentPolynomial.T (- (Length P b y : ℤ))) • T y)
  a : ExtendedWeyl P → ℕ
  a_def : ∀ z, IsLeast {a : ℕ | ∀ x y n, n < -(a : ℤ) →
    (C.repr (C x * C y) z).coeff n = 0} (a z)

variable {P} {b : P.Base} {H : Type} [Ring H] [Algebra Coeff H]

def Distinguished (D : HeckeDatum P b H) (d : ExtendedWeyl P) : Prop :=
  (D.kl d (WeylOne P)).coeff (-(D.a d : ℤ)) ≠ 0 ∧
  ∀ n : ℤ, -(D.a d : ℤ) < n → (D.kl d (WeylOne P)).coeff n = 0

def phiCoordinate (D : HeckeDatum P b H) (x z : ExtendedWeyl P) : Coeff := by
  classical
  exact ∑ᶠ d : ExtendedWeyl P, if Distinguished D d ∧ D.a d = D.a z then
    D.C.repr (D.C x * D.C d) z else 0

/-- Coefficients of the adic completion are finitely supported modulo each order. -/
def IsCompleted (c : ExtendedWeyl P → Series) : Prop :=
  ∀ k : ℤ, {x | ∃ n < k, (c x).coeff n ≠ 0}.Finite

def poincare (b : P.Base) (F : Fintype P.weylGroup) : Coeff :=
  ∑ w : P.weylGroup, LaurentPolynomial.T (-2 * (Length P b (0, w) : ℤ))

/--
Conjecture 1 in `On Lusztig's asymptotic Hecke algebra for SL₂`.
We use the coordinates before applying the involution j. In the C basis,
these are the signed coefficients with q replaced by q⁻¹. In the T basis
j also contributes the sign and the length-dependent power of q.
-/
theorem main :
    ∀ {I X Y : Type} [Fintype I] [AddCommGroup X] [AddCommGroup Y]
      [Module.Finite ℤ X] [Module.Finite ℤ Y]
      (P : RootPairing I ℤ X Y) [P.IsReduced] (b : P.Base)
      {H : Type} [Ring H] [Algebra Coeff H] (D : HeckeDatum P b H)
      (F : Fintype P.weylGroup) (w : ExtendedWeyl P),
      ∃ c t : ExtendedWeyl P → Series, IsCompleted c ∧
        (∀ z n, (∑ᶠ x, (c x * toSeries (phiCoordinate D x z)).coeff n) =
          if z = w ∧ n = 0 then 1 else 0) ∧
        (∀ z n, (t z).coeff n = ∑ᶠ x, (c x * toSeries (D.T.repr (D.C x) z)).coeff n) ∧
        (∀ x, regularAtZero (c x) ∧ ∀ n, (c x).coeff n ≤ 0) ∧
        (∀ x, regularAtZero
          (toSeries (poincare b F * signed (Length P b x) *
            LaurentPolynomial.T (2 * (Length P b x : ℤ))) * t x)) := by sorry

end

end OMA.S_arxiv_1810_02015

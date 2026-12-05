import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.List

/-!
# Sign of an integer polynomial at a real algebraic number

Source: https://mathoverflow.net/questions/342456

Given integer polynomials $p,f$, determine the sign of $f(r)$ at the largest
real root $r$ of $p$ by exact arithmetic. The largest-root hypothesis is the
domain of the problem. It excludes the zero polynomial and polynomials with no
real root. The algorithm accepts $f$ of arbitrary degree.

The executable step takes the coefficient lists in ascending degree order and a
natural-number certificate index. It uses integer and rational arithmetic only.
Searching the indices in order terminates, and every successful step returns
the sign of $f(r)$. The real number $r$ occurs only in the specification.
-/

namespace OMA.S_mo_342456

open Polynomial

/-- Evaluate coefficients in ascending degree order by Horner's rule. -/
def horner {R S : Type*} [Semiring S] (cast : R → S) (x : S) : List R → S
  | [] => 0
  | a :: as => cast a + x * horner cast x as

/-- Upper bound for absolute values of the roots of a nonzero integer polynomial. -/
def rootLimit (p : List ℤ) : ℚ :=
  1 + ((p.map Int.natAbs).sum : ℕ)

/-- A bound on the absolute value of a polynomial on `[-bound, bound]`. -/
def magnitude (bound : ℚ) : List ℚ → ℚ
  | [] => 0
  | a :: as => |a| + bound * magnitude bound as

/-- A Lipschitz bound for a polynomial on `[-bound, bound]`. -/
def variation (bound : ℚ) : List ℚ → ℚ
  | [] => 0
  | _ :: as => magnitude bound as + bound * variation bound as

/-- Certify a strict sign throughout a closed interval inside the given bounds. -/
def intervalSign (p : List ℚ) (bound a b : ℚ) : Option Ordering :=
  let value := horner id a p
  let margin := variation bound p * (b - a)
  if margin < value then some .gt
  else if value < -margin then some .lt
  else none

/-- Check a polynomial identity by evaluation at more points than its degree bound. -/
def productCheck (p g h : List ℚ) (m : ℕ) : Bool :=
  (List.range (max p.length (m * g.length + h.length) + 1)).all fun i =>
    horner id (i : ℚ) p == horner id (i : ℚ) g ^ m * horner id (i : ℚ) h

/-- The `i`-th point of a uniform partition. -/
def grid (a b : ℚ) (n i : ℕ) : ℚ :=
  a + (b - a) * i / n

/-- Check that every cell of the partition from `b` to `bound` is root-free. -/
def tailCheck (p : List ℚ) (bound b : ℚ) (n : ℕ) : Bool :=
  (List.range n).all fun i =>
    (intervalSign p bound (grid b bound n i) (grid b bound n (i + 1))).isSome

/-- An interval, a subdivision count, a multiplicity, and three rational polynomials. -/
abbrev Certificate :=
  ℚ × ℚ × ℕ × ℕ × List ℚ × List ℚ × List ℚ

/-- Verify that the certificate locates the largest root and determines the sign. -/
def checkCertificate (p f : List ℤ) (c : Certificate) : Option Ordering :=
  let (a, b, n, m, g, h, q) := c
  let bound := rootLimit p
  let pRat : List ℚ := p.map Int.cast
  let fRat : List ℚ := f.map Int.cast
  if -bound ≤ a ∧ a < b ∧ b ≤ bound ∧ 0 < n ∧ 0 < m ∧
      productCheck pRat g h m = true ∧ horner id a g * horner id b g < 0 ∧
      (intervalSign h bound a b).isSome = true ∧ tailCheck pRat bound b n = true then
    if productCheck fRat g q 1 then some .eq
    else intervalSign fRat bound a b
  else none

/-- The `n`-th step of the exact-arithmetic certificate search. -/
def exactSignStep (p f : List ℤ) (n : ℕ) : Option Ordering :=
  (Encodable.decode (α := Certificate) n).bind (checkCertificate p f)

/-- The three possible signs of a real value. -/
def HasSign (x : ℝ) : Ordering → Prop
  | .lt => x < 0
  | .eq => x = 0
  | .gt => 0 < x

theorem main :
    ∀ (p f : ℤ[X]) (r : ℝ),
      IsGreatest {x : ℝ | p.eval₂ (Int.castRingHom ℝ) x = 0} r →
      (∃ n s, exactSignStep p.coeffList.reverse f.coeffList.reverse n = some s) ∧
      ∀ n s, exactSignStep p.coeffList.reverse f.coeffList.reverse n = some s →
        HasSign (f.eval₂ (Int.castRingHom ℝ) r) s := by sorry

end OMA.S_mo_342456

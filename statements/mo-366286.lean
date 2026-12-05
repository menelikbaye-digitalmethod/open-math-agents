import Mathlib

/-!
# A finite classification of pairs with Weil symbols equal to signs

Daniil Rudenko asks for all nonzero complex rational functions whose local
Weil symbols lie in {1,−1} at every finite point. Given f and the divisor of g,
the algorithm tests compatibility and determines all possible leading constants
of g. A success returns one power equation and all its roots. Its exponent is
the gcd of the local exponents. Exponent zero allows all nonzero constants.
The local factors use exact division of the canonical numerator and denominator
by their full powers of X−x. The symbol is defined on actual rational functions.

Source: https://mathoverflow.net/questions/366286
-/ 

open Polynomial
noncomputable section
namespace OMA.S_mo_366286
abbrev Row := ℤ × ℂˣ

def combineRows (q r : Row) : Option Row := by
  classical
  let d : ℤ := Int.gcd q.1 r.1
  let w := q.2 ^ Int.gcdA q.1 r.1 * r.2 ^ Int.gcdB q.1 r.1
  exact if w^(q.1/d)=q.2 ∧ w^(r.1/d)=r.2 then some (d,w) else none

def compressRows : List Row → Option Row
  | [] => some (0,1)
  | q :: qs => (compressRows qs).bind (combineRows q)

def rowHolds (c : ℂˣ) : Option Row → Prop
  | none => False
  | some r => c^r.1 = r.2

def exponentGCD : List Row → ℕ
  | [] => 0
  | q :: qs => Int.gcd q.1 (exponentGCD qs)

def residual (p : ℂ[X]) (x : ℂ) : ℂ :=
  (p /ₘ (X-C x)^p.rootMultiplicity x).eval x

def asUnit (z : ℂ) : ℂˣ := if h : z=0 then 1 else Units.mk0 z h

def ord (f : RatFunc ℂ) (x : ℂ) : ℤ :=
  (f.num.rootMultiplicity x : ℤ) - (f.denom.rootMultiplicity x : ℤ)

def unitOf (f : RatFunc ℂ) (x : ℂ) : ℂˣ :=
  asUnit (residual f.num x) / asUnit (residual f.denom x)

def leading (f : RatFunc ℂ) : ℂˣ :=
  asUnit f.num.leadingCoeff / asUnit f.denom.leadingCoeff

def normalizedUnit (f : RatFunc ℂ) (x : ℂ) : ℂˣ := unitOf f x / leading f

def support (f : RatFunc ℂ) : Finset ℂ := f.num.roots.toFinset ∪ f.denom.roots.toFinset

def scale (b : ℂˣ) (f : RatFunc ℂ) : RatFunc ℂ := RatFunc.C (b:ℂ) * f

def symbolRow (f g : RatFunc ℂ) (x : ℂ) : Row :=
  (2*ord f x,(unitOf f x ^ ord g x / normalizedUnit g x ^ ord f x)^2)

def symbolRows (f g : RatFunc ℂ) : List Row :=
  ((support f ∪ support g).toList).map (symbolRow f g)

def solve (f g : RatFunc ℂ) := compressRows (symbolRows f g)

def withLeading (g : RatFunc ℂ) (c : ℂˣ) : RatFunc ℂ := scale (c / leading g) g

def sourcePair (f g : RatFunc ℂ) : Prop := ∀ x : ℂ,
  let v := (-1:ℂ)^(ord f x * ord g x) *
    RatFunc.eval (RingHom.id ℂ) x (f^(ord g x) / g^(ord f x))
  v = 1 ∨ v = -1

theorem main : ∀ (f g : RatFunc ℂ), f ≠ 0 → g ≠ 0 →
    (sourcePair f g ↔ rowHolds (leading g) (solve f g)) ∧
    (∀ c : ℂˣ, sourcePair f (withLeading g c) ↔ rowHolds c (solve f g)) ∧
    ∀ (n : ℤ) (w : ℂˣ), solve f g = some (n,w) →
      n = (exponentGCD (symbolRows f g) : ℤ) ∧
      (∃ c₀ : ℂˣ, ∀ c : ℂˣ, sourcePair f (withLeading g c) ↔ (c/c₀)^n = 1) ∧
      (0<n → Nat.card { c : ℂˣ // sourcePair f (withLeading g c) } = n.toNat) := by
  sorry

end OMA.S_mo_366286

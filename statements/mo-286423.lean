import Mathlib

/-!
Source: https://mathoverflow.net/questions/286423

Given the integral binary cubic form representing the maximal order of a cubic
field, can one tell from its four coefficients whether a positive integer m is
an ideal norm? In the normalized Delone–Faddeev basis 1, ω, θ, mulOmega and mulTheta
below give the coordinate maps for multiplication by ω and θ. This encodes the
representative aX³+bX²Y+cXY²+dY³ of the form class. The test counts additive
subgroups of the three-dimensional module modulo m with index m which are
stable under the two displayed maps. It is a finite test using only a,b,c,d,m.
There was no posted answer on MathOverflow when this was formalized.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_286423

open NumberField

def mulOmega {R : Type} [CommRing R] (a b c d : R) (v : Fin 3 → R) : Fin 3 → R :=
  ![-a*c*v 1 - a*d*v 2, v 0 + b*v 1, -a*v 1]

def mulTheta {R : Type} [CommRing R] (a b c d : R) (v : Fin 3 → R) : Fin 3 → R :=
  ![-a*d*v 1 - b*d*v 2, d*v 2, v 0 - c*v 2]

noncomputable def stableCount (a b c d : ℤ) (m : ℕ) : ℕ :=
  Nat.card { H : AddSubgroup (Fin 3 → ZMod m) //
    H.index = m ∧ ∀ v ∈ H, mulOmega (a : ZMod m) b c d v ∈ H ∧ mulTheta (a : ZMod m) b c d v ∈ H }

theorem main : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
    ∀ (a b c d : ℤ) (B : Module.Basis (Fin 3) ℤ (𝓞 K)), B 0 = 1 →
    (∀ x, B.equivFun (B 1 * x) = mulOmega a b c d (B.equivFun x)) →
    (∀ x, B.equivFun (B 2 * x) = mulTheta a b c d (B.equivFun x)) →
    ∀ m : ℕ, 0 < m → ((∃ I : Ideal (𝓞 K), Ideal.absNorm I = m) ↔ 1 ≤ stableCount a b c d m) := by
  sorry

end OMA.S_mo_286423

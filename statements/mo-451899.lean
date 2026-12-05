import Mathlib

/-!
# Zeta functions of finite schemes over a prime field

Source: https://mathoverflow.net/questions/451899
Credit: @romechenko

A finite scheme over the prime field is represented by its finite-dimensional
coordinate algebra. The recurrence used below is the coefficient identity
obtained by differentiating the exponential definition of the zeta series.
Each closed point contributes a geometric series in the power given by its degree.
-/

namespace OMA.S_mo_451899

abbrev ClosedPoint (A : Type*) [CommRing A] := {I : Ideal A // I.IsMaximal}

noncomputable def pointDegree (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] (x : ClosedPoint A) : ℕ :=
  Module.finrank (ZMod p) (A ⧸ x.val)

/-- A geometric point is rational over the degree-n extension when it is
fixed by the n-th power of arithmetic Frobenius. -/
noncomputable def rationalPointCount (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra (ZMod p) A] (n : ℕ) : ℕ :=
  Nat.card {f : A →ₐ[ZMod p] AlgebraicClosure (ZMod p) //
    ∀ a : A, f a ^ (p ^ n) = f a}

noncomputable def geometricSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

noncomputable def closedPointProduct (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra (ZMod p) A] : PowerSeries ℚ :=
  ∏ᶠ x : ClosedPoint A, geometricSeries (pointDegree p x)

def IsZetaSeries (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A]
    (Z : PowerSeries ℚ) : Prop :=
  PowerSeries.coeff 0 Z = 1 ∧
  ∀ n : ℕ, (n + 1 : ℚ) * PowerSeries.coeff (n + 1) Z =
    ∑ j ∈ Finset.range (n + 1),
      (rationalPointCount p A (j + 1) : ℚ) * PowerSeries.coeff (n - j) Z

/-- The factor of a single rational point occurs exactly when the reduced
finite scheme is that point. Substituting p^(−s) gives the local factors
whose product is the Riemann zeta function. -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A]
      [FiniteDimensional (ZMod p) A],
      Finite (ClosedPoint A) ∧
      (∀ n : ℕ, 0 < n →
        rationalPointCount p A n =
          ∑ᶠ x : ClosedPoint A, if pointDegree p x ∣ n then pointDegree p x else 0) ∧
      (∀ Z : PowerSeries ℚ, IsZetaSeries p A Z ↔ Z = closedPointProduct p A) ∧
      (closedPointProduct p A = geometricSeries 1 ↔
        Nonempty ((A ⧸ (⊥ : Ideal A).radical) ≃ₐ[ZMod p] ZMod p))) ∧
    (∀ s : ℂ, 1 < s.re →
      HasProd (fun p : Nat.Primes => (1 - ((p.val : ℕ) : ℂ) ^ (-s))⁻¹) (riemannZeta s)) := by
  sorry

end OMA.S_mo_451899

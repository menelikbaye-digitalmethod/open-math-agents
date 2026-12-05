import Mathlib

/-!
# Inverting a family of moments

Source: https://mathoverflow.net/questions/258216
Credit: @strickvl

The empty sum has value zero at order zero. The explicit signed inverse subtracts
unit mass at the origin. Even with any other total mass, no finite nonnegative
measure has the specified positive-order moments.
-/

namespace OMA.S_mo_258216
open Real MeasureTheory Set Finset

namespace CatalanInverse

noncomputable def ballot (s k : ℕ) : ℝ := ((2*s-k).choose s : ℝ) * (k / ((2*s-k:ℕ):ℝ))

noncomputable def originalEven (d c : ℕ) (s : ℕ) : ℝ :=
  ∑ k ∈ range s, ballot s (k+1) * (d:ℝ)^(k+1) *
    (((d:ℝ)-1)^(s-k) / (d-c:ℝ)) * (1-(((c:ℝ)-1)/((d:ℝ)-1))^(s-k))
end CatalanInverse

namespace MeixnerMeasure

noncomputable def angleX (u t : ℝ) := 2*sqrt u*cos t

noncomputable def angleWeight (d u t : ℝ) : ℝ :=
  if d=2*u then 1/π else (2*d*u/π)*sin t^2/(d^2-4*u*(d-u)*cos t^2)
end MeixnerMeasure

namespace MeixnerSign

noncomputable def atomMass (d s : ℝ) : ℝ :=
  if 2*s < d then (d-2*s)/(2*(d-s)) else 0
end MeixnerSign

namespace MeixnerLaw
open MeixnerMeasure

noncomputable def angleBase (d u : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 π)).withDensity (fun t => ENNReal.ofReal (angleWeight d u t))

noncomputable def angleLaw (d u : ℝ) : Measure ℝ :=
  (angleBase d u).map (angleX u)

noncomputable def atomPoint (d u : ℝ) := d/sqrt (d-u)

noncomputable def law (d u β : ℝ) : Measure ℝ :=
  angleLaw d u + ENNReal.ofReal (β/2) • (Measure.dirac (atomPoint d u) + Measure.dirac (-atomPoint d u))
end MeixnerLaw

namespace MeixnerChange

noncomputable def density (d u x : ℝ) : ℝ :=
  d/(2*π) * sqrt (4*u-x^2) / (d^2-(d-u)*x^2)
end MeixnerChange

open MeasureTheory Set Real

noncomputable abbrev canonical (d u : ℝ) := MeixnerLaw.law d u (2*MeixnerSign.atomMass d u)

noncomputable def postedMoment (d c n : ℕ) : ℝ :=
  if n%2=0 then CatalanInverse.originalEven d c (n/2) else 0

noncomputable def inverseMoment (d c : ℕ) (n : ℕ) : ℝ :=
  let a := (d:ℝ)-1
  let b := (c:ℝ)-1
  a/(a-b)*(∫ x : ℝ, x^n ∂canonical d a) -
    b/(a-b)*(∫ x : ℝ, x^n ∂canonical d b) - (0:ℝ)^n

theorem main :
  (∀ d u : ℝ, 0 < u → u < d → (canonical d u).real univ = 1 ∧
    ∀ l r : ℝ, -(2*sqrt u) < l → l ≤ r → r < 2*sqrt u →
      (MeixnerLaw.angleLaw d u).real (Icc l r) = ∫ x in l..r, MeixnerChange.density d u x) ∧
  ∀ d c : ℕ, 3 ≤ c → c < d →
    (∀ n, inverseMoment d c n = postedMoment d c n) ∧
    ¬ ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => x^k) τ) ∧
      (∀ k : ℕ, (∫ x : ℝ, x^(k+1) ∂τ) = postedMoment d c (k+1)) := by
  sorry

end OMA.S_mo_258216

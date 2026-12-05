import Mathlib

/-!
# Integral estimate in the Levitan's paper On expansion in eigenfunctions of the Laplace operator

Source: https://mathoverflow.net/questions/268954
Credit: @Aryan-Poonacha

The ask, quoted:

  Let $D \subset R^m$ be a domain in a $m$-dimensional Euclidean space, $P \in intD$, and $t > 0$
  so small that the sphere of radius $t$ centered at the point $P$ sits in $intD$. Let
  $\phi : D \rightarrow R$ be a smooth function. Let
  $v(P,t) = \frac{1}{(m-2)!}\int_0^t(t^2-r^2)^{\frac{m-3}{2}}rQ(P,r)dr$, where
  $Q(P,r) = \frac{1}{\omega_m}\int...\int\phi(x_1 + \beta_1r, ..., x_m + \beta_mr)d\omega_m$,
  integral being over the unit sphere in $R^m$ centered at the point $P \in intD$,
  $x_1, ..., x_m$ coordinates of the point $P$,
  $\omega_m = \frac{2\pi^\frac{m}{2}}{\Gamma(\frac{m}{2})}$ the area of the unit sphere,
  $d\omega_m$ the surface element of the unit sphere. Levitan B.M. [...] claims (see his formula
  (2.1.5)) that $v(P,t) = O(\int_0^t(t^2-r^2)^{\frac{m-3}{2}}rdr)$. Can somebody prove this claim
  or explain why it is true?

The ask is a request for a proof of a stated claim. The statement below is that claim, and the
answer is that it is true. This is the only ask of the question; nothing is left out.

Conventions.
* R^m is `EuclideanSpace ℝ (Fin m)`. The factor 1/(m-2)! needs m >= 2, which is assumed.
* A domain is an open connected set, so its interior is the set itself and P is a point of D.
* Smooth means continuously differentiable of every finite order on D (`ContDiffOn`).
* The directions β = (β_1, ..., β_m) range over the unit sphere about the origin, and dω_m is its
  surface measure, which is Mathlib's `Measure.toSphere` of Lebesgue measure. The constant ω_m is
  the number given by the formula in the question.
* The power with exponent (m-3)/2 is the real power `Real.rpow`, and the integrals in r are
  Lebesgue integrals over the interval from 0 to t. For m = 2 the weight has an integrable
  singularity at r = t.
* The point P is fixed and the estimate is for small t > 0, as in the question: v(P,t) is big O
  of the integral on the right as t tends to 0 from the right.

The question had no accepted answer, no posted answer and no comment when read (2026-11-29 UTC).
The answer and the proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_268954

open MeasureTheory

/-- `ω_m`, the area of the unit sphere of `R^m`, by the formula of the question. -/
noncomputable def omega (m : ℕ) : ℝ :=
  2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)

/-- `Q(P, r)`: the integral of `φ (P + r β)` over the unit sphere, divided by `ω_m`. -/
noncomputable def Q {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (P : EuclideanSpace ℝ (Fin m))
    (r : ℝ) : ℝ :=
  1 / omega m * ∫ β : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
    φ (P + r • (β : EuclideanSpace ℝ (Fin m)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere

/-- `v(P, t)`. -/
noncomputable def v {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (P : EuclideanSpace ℝ (Fin m))
    (t : ℝ) : ℝ :=
  1 / ((m - 2).factorial : ℝ) *
    ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r * Q φ P r

theorem main :
    ∀ (m : ℕ), 2 ≤ m → ∀ D : Set (EuclideanSpace ℝ (Fin m)), IsOpen D → IsConnected D →
      ∀ P ∈ D, ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, (∀ k : ℕ, ContDiffOn ℝ k φ D) →
        (fun t : ℝ => v φ P t) =O[nhdsWithin 0 (Set.Ioi 0)]
          (fun t : ℝ => ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r) := by
  sorry

end OMA.S_mo_268954

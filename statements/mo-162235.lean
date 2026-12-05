import Mathlib

/-!
# Parseval's theorem of operational calculus on the boundary of convergence

Source: https://mathoverflow.net/questions/162235
-- Credit: @max-otc

The question (MathOverflow 162235, asked by "out of orbit") reads:
  In operational calculus there is Parseval's theorem, which states that if f(t) ≑ F(p),
  φ(t) ≑ Φ(p) and both F(p) and Φ(p) are analytical in Re p ≥ 0, then
  ∫_0^∞ f(t) Φ(t) dt = ∫_0^∞ φ(t) F(t) dt (and convergence of one of these integrals implies
  convergence of the other). But if one of both functions F(p) and Φ(p) are analytical only in
  Re p > 0, then one of the above integrals may converge while the other diverges.
  [...] if these integrals converge, does it guarantee their equality?
A comment by the asker defines f(t) ≑ F(p) as F(p) = ∫_0^∞ f(t) e^{-pt} dt.

What is stated: the affirmative answer to the question. If F and Φ are the Laplace transforms
of f and φ in the half-plane Re p > 0, and both integrals converge, then they are equal.
The source asks this as a question. The posted answer only gives a formal argument, conditional
on an unjustified interchange of integrals, so it does not settle the claim.

Reading choices:
* The originals `f`, `φ` are complex-valued functions on ℝ, of which only the values on [0, ∞)
  matter. They are locally integrable on [0, ∞).
* The Laplace integral is an improper integral: the limit of ∫_0^T as T → ∞. It is not required
  to converge absolutely. It is required to converge at every p with Re p > 0. This gives the
  half-plane of analyticity in the question. It includes the case where one or both transforms
  do not extend analytically to Re p ≥ 0.
* The transforms are evaluated at positive real t in the two Parseval integrals. These
  integrals are improper at both ends, since a transform need not be bounded near 0: each is
  the limit of ∫_ε^T as ε → 0+ and T → ∞, independently. Convergence need not be absolute.
-/

namespace OMA.S_mo_162235

open MeasureTheory Filter Topology

/-- `f ≑ F` in the half-plane `Re p > 0`: `f` is locally integrable on `[0, ∞)`, and for every
`p` with `Re p > 0` the improper integral `∫_0^∞ f(t) e^{-pt} dt` converges to `F p`. -/
def IsLaplaceTransform (f F : ℂ → ℂ) (g : ℝ → ℂ) : Prop :=
  LocallyIntegrableOn g (Set.Ici 0) ∧
    ∀ p : ℂ, 0 < p.re →
      Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, g t * Complex.exp (-p * (t : ℂ)))
        atTop (𝓝 (F p))

/-- `f ≑ F` for an original `f : ℝ → ℂ`. -/
def HasLaplace (f : ℝ → ℂ) (F : ℂ → ℂ) : Prop :=
  LocallyIntegrableOn f (Set.Ici 0) ∧
    ∀ p : ℂ, 0 < p.re →
      Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t * Complex.exp (-p * (t : ℂ)))
        atTop (𝓝 (F p))

/-- The improper integral `∫_0^∞ h(t) dt` converges to `I`. -/
def HasImproperIntegral (h : ℝ → ℂ) (I : ℂ) : Prop :=
  Tendsto (fun x : ℝ × ℝ => ∫ t in x.1..x.2, h t)
    ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 I)

/-- If `f ≑ F`, `φ ≑ Φ` in `Re p > 0`, and both `∫_0^∞ f(t) Φ(t) dt` and
`∫_0^∞ φ(t) F(t) dt` converge, then they are equal. -/
theorem main :
    ∀ (f φ : ℝ → ℂ) (F Φ : ℂ → ℂ),
      HasLaplace f F → HasLaplace φ Φ →
        ∀ I J : ℂ,
          HasImproperIntegral (fun t : ℝ => f t * Φ (t : ℂ)) I →
          HasImproperIntegral (fun t : ℝ => φ t * F (t : ℂ)) J →
          I = J := by
  sorry

end OMA.S_mo_162235

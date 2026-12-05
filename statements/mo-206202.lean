import Mathlib

/-!
# Can you pair H^s(Ω) and H^(-s)(Ω) on a domain Ω?

Source: https://mathoverflow.net/questions/206202
Asked by shuhalo. Credit: @evnsnclr

For every natural dimension n, every open Ω in Euclidean n-space and every
real s, does the L² product on smooth test functions extend to a bounded
pairing on H^s(Ω) × H^(-s)(Ω)?

The first display in the question uses tempered distributions and the Fourier
weight (1 + ‖ξ‖²)^(s/2). We use Mathlib's Bessel potential with this symbol
and its unitary L² Fourier convention. The ambient H^s is parametrized
isometrically by L² via the inverse Bessel potential, by Plancherel.
The definition of H^s(Ω) by restriction, and the following sentence about
factoring by distributions vanishing on Ω, give the quotient of this L²
model by the kernel of evaluation on all tests supported compactly in Ω.
The quotient norm implements the canonical Hilbert norm in the question
by taking the infimum of the norms of all ambient representatives.

In the extension condition, smooth test functions mean C_c^∞(Ω), represented
by their extensions by zero. We use complex scalars, Lebesgue measure, and
the L² product linear in the first argument and conjugate-linear in the
second. The bounded linear pairing is therefore a continuous sesquilinear map.
The image of a test function is represented in L² by its Bessel potential
of order s, so applying the inverse potential recovers the test function.

Controls. At n = 0, s = 0 and Ω the full one-point space, the test values
1 + 2i and 3 − i give product 1 + 7i, of modulus √50, equal to the product
of their L² norms. For Ω = (0, ∞) and s = 1/2, we also compared the test
integral with the product of the whole-line norms of smooth extensions.
We used an even cutoff equal to one on [−1/2, 1/2] and zero outside [−1, 1],
subtracting a copy contracted by 2^(-(N+2)). The second extension was the
odd reflection of a sum of N unit-mass bumps, each a dyadic rescaling of
a bump supported in [5/16, 7/16]. For N = 1, 2, 4, 8 the test integrals
were 1, 2, 4, 8. On Fourier grids of 65536 and 131072 points over [−2, 2),
the test integrals divided by the products of the extension norms were
approximately 0.263, 0.315, 0.359, and 0.426 on both grids.
-/

namespace OMA.S_mo_206202

open MeasureTheory TopologicalSpace
open scoped Distributions SchwartzMap

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev AmbientL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Euclidean n))

noncomputable def fromL2 {n : ℕ} (s : ℝ) : AmbientL2 n →L[ℂ] 𝓢'(Euclidean n, ℂ) :=
  TemperedDistribution.besselPotential (Euclidean n) ℂ (-s) ∘L
    Lp.toTemperedDistributionCLM ℂ volume 2

noncomputable def testSchwartz {n : ℕ} {Ω : Opens (Euclidean n)} (f : 𝓓(Ω, ℂ)) :
    𝓢(Euclidean n, ℂ) :=
  f.hasCompactSupport.toSchwartzMap f.contDiff

noncomputable def restrictToTests {n : ℕ} (s : ℝ) (Ω : Opens (Euclidean n)) :
    AmbientL2 n →L[ℂ] (𝓓(Ω, ℂ) → ℂ) :=
  ContinuousLinearMap.pi fun f =>
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ (testSchwartz f)).comp (fromL2 s)

instance {n : ℕ} (s : ℝ) (Ω : Opens (Euclidean n)) :
    IsClosed ((restrictToTests s Ω).ker : Set (AmbientL2 n)) :=
  (restrictToTests s Ω).isClosed_ker

noncomputable abbrev Sobolev {n : ℕ} (s : ℝ) (Ω : Opens (Euclidean n)) :=
  AmbientL2 n ⧸ (restrictToTests s Ω).ker

noncomputable def testClass {n : ℕ} (s : ℝ) {Ω : Opens (Euclidean n)}
    (f : 𝓓(Ω, ℂ)) : Sobolev s Ω :=
  Submodule.Quotient.mk
    (Classical.choose ((testSchwartz f).memSobolev (s := s) (p := 2)))

theorem main : ∀ (n : ℕ) (s : ℝ) (Ω : Opens (Euclidean n)),
    ∃ B : Sobolev s Ω →L[ℂ] (Sobolev (-s) Ω →L⋆[ℂ] ℂ),
      ∀ f g : 𝓓(Ω, ℂ), B (testClass s f) (testClass (-s) g) =
        ∫ x in (Ω : Set (Euclidean n)), f x * star (g x) := by
  sorry

end OMA.S_mo_206202


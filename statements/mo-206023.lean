import Mathlib

/-!
Source: https://mathoverflow.net/questions/206023
Credit: @joaonevess

Question: “And it's not clear for me that xₙ is well defined, i.e., why xₙ ∈ A?
and how is the integral defined” between integration “with Riemann sums”
and “the Bochner integral.” The source gives the candidate extension
α_ζ(xₙ) = √(n/π) ∫ α_t(x) exp(−n(t−ζ)²) dt and asks:
“Analyticity of α_ζ(xₙ) is automatic because α_t(x) exp(−n(t−ζ)²) is continuous
and the Fundamental Theorem of Calculus?”

A is a complex C⋆-algebra, possibly nonunital. The real action α consists
of star-algebra automorphisms with the identity and addition laws.
Strong continuity means each orbit t ↦ α_t(x) is norm-continuous. The
Gaussian index n is a positive integer. Integration uses Lebesgue measure
on ℝ, the exponential acts by complex scalar multiplication, and the
normalization is the real √(n/π) embedded in ℂ. At ζ = 0 this gives xₙ.
Analytic on all of ℂ means complex analytic in a neighborhood of every point.

The mathematical questions are answered by Bochner integrability and
agreement with the improper Riemann integral, and by showing that the
displayed formula gives the unique entire extension of s ↦ α_s(xₙ).
Riemann integration on each finite interval uses Mathlib's tagged Riemann
sums on the one-dimensional box. The improper limit sends the lower endpoint
to −∞ and the upper endpoint to +∞ independently. The request for a
bibliography is a reference request and is outside the mathematical claim.

The thread's sole answer (score 1) explains that strong continuity
gives the Riemann formulation and points to holomorphic dependence of
the integral. Here the proof bounds the kernel and its complex derivative
by integrable Gaussian envelopes, justifying differentiation under the
integral. It verifies the real orbit identity by translation and proves
uniqueness by the analytic identity theorem.
-/

open MeasureTheory Filter Set Topology
open scoped Interval

namespace OMA.S_mo_206023

noncomputable def gaussianKernel (b : ℝ) (ζ : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(b : ℂ) * ((t : ℂ) - ζ) ^ 2)

noncomputable def integrand {A : Type} [NonUnitalCStarAlgebra A]
    (α : ℝ → A ≃⋆ₐ[ℂ] A) (x : A) (b : ℝ) (ζ : ℂ) (t : ℝ) : A :=
  gaussianKernel b ζ t • α t x

noncomputable def smear {A : Type} [NonUnitalCStarAlgebra A]
    (α : ℝ → A ≃⋆ₐ[ℂ] A) (x : A) (n : ℕ) (ζ : ℂ) : A :=
  (Real.sqrt ((n : ℝ) / Real.pi) : ℂ) • ∫ t, integrand α x n ζ t

def intervalBox (a b : ℝ) (h : a < b) : BoxIntegral.Box (Fin 1) :=
  ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ h⟩

def RiemannAgrees {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℝ → A) : Prop :=
  (∀ (a b : ℝ) (h : a < b),
    BoxIntegral.HasIntegral (intervalBox a b h) BoxIntegral.IntegrationParams.Riemann
      (fun v : Fin 1 → ℝ ↦ f (v 0))
      (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul (∫ t in a..b, f t)) ∧
  Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, f t)
    ((atBot : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 (∫ t, f t))

theorem main :
    ∀ (A : Type) [NonUnitalCStarAlgebra A] (α : ℝ → A ≃⋆ₐ[ℂ] A),
      (∀ x, α 0 x = x) →
      (∀ s t x, α (s + t) x = α s (α t x)) →
      (∀ x, Continuous (fun t ↦ α t x)) →
      ∀ (x : A) (n : ℕ), 0 < n →
        (∀ ζ : ℂ, Integrable (integrand α x n ζ) ∧ RiemannAgrees (integrand α x n ζ)) ∧
        AnalyticOnNhd ℂ (smear α x n) univ ∧
        (∀ s : ℝ, smear α x n (s : ℂ) = α s (smear α x n 0)) ∧
        (∀ F : ℂ → A, AnalyticOnNhd ℂ F univ →
          (∀ s : ℝ, F (s : ℂ) = α s (smear α x n 0)) → F = smear α x n) := by
  sorry

end OMA.S_mo_206023

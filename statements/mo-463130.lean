import Mathlib

/-!
# Can we control the Wasserstein metric between $\mu$ and $\nu$ by their moment difference?

Fix $p \in [1, \infty)$ and $d \in \mathbb{N}$. Let $\mathcal{P}_p(\mathbb{R}^d)$ be the space of
Borel probability measures on $\mathbb{R}^d$ with finite $p$-th moment, equipped with the
$p$-Wasserstein metric $W_p$. Let $D_p$ be the collection of Borel measurable densities
$f : \mathbb{R}^d \to \mathbb{R}_{\ge 0}$ with $\int_{\mathbb{R}^d} f(x)\,dx = 1$ and
$\int_{\mathbb{R}^d} f(x) \|x\|^p\,dx < \infty$, and let $\Psi(f)$ be the corresponding measure.

Are there constants $\alpha \in (0, 1]$ and $C > 0$ (possibly depending on $d$ and $p$) such that
$$W_p(\Psi(f), \Psi(g)) \le C \left(\int_{\mathbb{R}^d} |f(x) - g(x)| \, \|x\|^p\,dx\right)^\alpha$$
for all $f, g \in D_p$?

Source: https://mathoverflow.net/questions/463130
Credit: @CydeWeys
-/

namespace OMA.S_mo_463130

noncomputable def IsDensityP (d : ℕ) (p : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable f ∧
  (∀ x, 0 ≤ f x) ∧
  MeasureTheory.Integrable f MeasureTheory.volume ∧
  (∫ x, f x) = 1 ∧
  MeasureTheory.Integrable (fun x => f x * ‖x‖ ^ p) MeasureTheory.volume

noncomputable def densityMeasure (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (f x))

noncomputable def wassersteinDist (d : ℕ) (p : ℝ)
    (μ ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf { c : ℝ | ∃ π : MeasureTheory.Measure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
    MeasureTheory.IsProbabilityMeasure π ∧
    π.map Prod.fst = μ ∧
    π.map Prod.snd = ν ∧
    MeasureTheory.Integrable (fun q => ‖q.1 - q.2‖ ^ p) π ∧
    c = (∫ q, ‖q.1 - q.2‖ ^ p ∂π) ^ (1 / p) }

theorem main :
    ∀ (d : ℕ) (p : ℝ), 1 ≤ p →
      ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
        ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ,
          IsDensityP d p f → IsDensityP d p g →
          wassersteinDist d p (densityMeasure d f) (densityMeasure d g) ≤
            C * (∫ x, |f x - g x| * ‖x‖ ^ p) ^ α := by
  sorry

end OMA.S_mo_463130

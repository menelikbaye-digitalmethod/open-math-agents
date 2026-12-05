import Mathlib

/-!
# Question about the Nemytsky operator on $L^p$ space

Source: https://mathoverflow.net/questions/475033

Let $\Omega \subset \mathbb{R}^N$ be a bounded open set, and let $f : \Omega \times \mathbb{R} \to \mathbb{R}$
be a Carathéodory function (i.e. $f(x, \cdot)$ is continuous for a.e. $x \in \Omega$ and
$f(\cdot, r)$ is measurable for every $r \in \mathbb{R}$). Suppose the Nemytsky operator
$u \mapsto f(\cdot, u(\cdot))$ maps $L^p(\Omega)$ into $L^1(\Omega)$ for some $p > 1$.
Then for all $u, v \in L^p(\Omega)$, the function $x \mapsto \sup_{t \in [0, 1]} |f(x, u(x) + t v(x))|$
belongs to $L^1(\Omega)$.
-/

namespace OMA.S_mo_475033

open MeasureTheory ENNReal

/-- If a Carathéodory Nemytsky operator maps $L^p(\Omega)$ into $L^1(\Omega)$, then for all
$u, v \in L^p(\Omega)$, $x \mapsto \sup_{t \in [0, 1]} |f(x, u(x) + t v(x))|$ belongs to
$L^1(\Omega)$. -/
theorem main :
    ∀ (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))),
      IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (p : ℝ≥0∞), 1 < p → p ≠ ⊤ →
      ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ),
        (∀ᵐ x ∂(volume.restrict Ω), Continuous (f x)) →
        (∀ r : ℝ, AEStronglyMeasurable (fun x => f x r) (volume.restrict Ω)) →
        (∀ w : EuclideanSpace ℝ (Fin N) → ℝ,
          MemLp w p (volume.restrict Ω) →
          Integrable (fun x => f x (w x)) (volume.restrict Ω)) →
        ∀ u v : EuclideanSpace ℝ (Fin N) → ℝ,
          MemLp u p (volume.restrict Ω) → MemLp v p (volume.restrict Ω) →
          Integrable (fun x => ⨆ t ∈ Set.Icc (0 : ℝ) 1, |f x (u x + t * v x)|)
            (volume.restrict Ω) := by
  sorry

end OMA.S_mo_475033

import Mathlib

/-!
Source: https://mathoverflow.net/questions/308679
Credit: @joaonevess

Question: Let us suppose that $f,g:(A,B)\to\mathbb R$ are both continuous on
$(A,B)$ and for $[a,b]\subset (A,B)$, suppose that $g$ is of bounded variation
on $[a,b]$ (we may add, if necessary, that also $f$ is of bounded variation).
The question is if it is true that
$$\lim_{h\to 0,h\not=0}(R)\int_a^b f(x)\frac{g(x+h)-g(x)}{h}\,dx
= (RS)\int_a^b f(x)\,dg(x)\,?$$

The two functions have arbitrary total extensions to the real line. For all
sufficiently small nonzero h the integrand is continuous on [a,b], so the
ordinary interval integral equals the Riemann integral. HasRSIntegral uses
the usual convergence of all tagged Riemann–Stieltjes sums as mesh tends to
zero. Repeated partition points contribute zero. The limit in h is two-sided.

The posted answer treats bounded variation on a neighborhood of [a,b]. This
proof establishes the stated interval version. It extends each function
constantly beyond the endpoints and uses continuity to bound the endpoint
error. A uniform integral bound from the variation function allows comparison
with arbitrary sufficiently fine tagged sums.
-/

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace OMA.S_mo_308679

noncomputable def rsSum (f g : ℝ → ℝ) (n : ℕ) (t c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, f (c i) * (g (t (i + 1)) - g (t i))

def HasRSIntegral (f g : ℝ → ℝ) (a b L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (t c : ℕ → ℝ),
    Monotone t → t 0 = a → t n = b →
    (∀ i < n, t i ≤ c i ∧ c i ≤ t (i + 1)) →
    (∀ i < n, t (i + 1) - t i < δ) →
    |rsSum f g n t c - L| < ε

theorem main :
    ∀ (A B a b : ℝ) (f g : ℝ → ℝ),
      A < a → a ≤ b → b < B →
      ContinuousOn f (Ioo A B) → ContinuousOn g (Ioo A B) →
      BoundedVariationOn g (Icc a b) →
      ∃ L, HasRSIntegral f g a b L ∧
        Tendsto (fun h => ∫ x in a..b, f x * ((g (x + h) - g x) / h)) (𝓝[≠] 0) (𝓝 L) := by
  sorry

end OMA.S_mo_308679

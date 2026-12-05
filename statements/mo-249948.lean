import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fourier transform of $C^\infty_0$, smooth functions vanishing at infinity

Source: https://mathoverflow.net/questions/249948
Credit: @dzako

Let $\dot{\mathscr{B}}(\mathbb{R}^n)$ be the space of smooth functions $f \in C^\infty(\mathbb{R}^n)$
whose derivatives of every order vanish at infinity: for every $\alpha \in \mathbb{N}^n$ and every
$\varepsilon > 0$, there exists a compact $K \subseteq \mathbb{R}^n$ such that
$\sup_{x \in \mathbb{R}^n \setminus K} |\partial^\alpha_x f(x)| < \varepsilon$.

The question asks whether for every $f \in \dot{\mathscr{B}}(\mathbb{R}^n)$, every compact
$K \subseteq \mathbb{R}^n$, and every $m \in \mathbb{R}$, there exists a constant $C_{K,m}$ such that
$$\left|\int \hat f(\xi)\,\phi(\xi - b)\,d\xi\right| \le C_{K,m}(1 + \|b\|^2)^{-m}\|\phi\|_\infty$$
for all $b \in \mathbb{R}^n$ and all $\phi \in C_c(K)$ (tested here on smooth compactly supported
functions $\phi \in \mathcal{S}(\mathbb{R}^n)$ with $\operatorname{supp}\phi \subseteq K$, where the
distributional pairing $\langle \hat f, \phi(\cdot - b)\rangle$ is $\int f(x)\,\widehat{\phi(\cdot - b)}(x)\,dx$).
-/

namespace OMA.S_mo_249948

open MeasureTheory Filter Topology
open scoped SchwartzMap

/-- Does every smooth function `f` on `ℝ^n` (`n ≥ 1`) whose derivatives of all orders vanish at
infinity satisfy the order-0 rapid-decay distributional Fourier estimate
`‖⟨ℱ f, φ(· - b)⟩‖ ≤ C * (1 + ‖b‖²) ^ (-m) * ‖φ‖_∞` on every compact set `K` and for every `m ∈ ℝ`? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) f →
        (∀ k : ℕ, Tendsto (iteratedFDeriv ℝ k f) (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)) →
        ∀ (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
          ∀ (m : ℝ), ∃ C : ℝ, ∀ (b : EuclideanSpace ℝ (Fin n))
            (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
              tsupport (φ : EuclideanSpace ℝ (Fin n) → ℂ) ⊆ K →
              ‖∫ x : EuclideanSpace ℝ (Fin n),
                f x * FourierTransform.fourier (fun ξ => φ (ξ - b)) x‖ ≤
                C * (1 + ‖b‖ ^ 2) ^ (-m) * (⨆ ξ, ‖φ ξ‖) := by
  sorry

end OMA.S_mo_249948

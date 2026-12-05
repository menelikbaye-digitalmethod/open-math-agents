import Mathlib

namespace OMA.S_mo_207547

/--
For any real-valued compactly supported function $\phi \in L^2(\mathbb{R})$, the periodized
squared modulus of its Fourier transform
$T(x) = \sum_{n \in \mathbb{Z}} |\hat{\phi}(x + 2\pi n)|^2$
(where $\hat{\phi}(\xi) = \int_{\mathbb{R}} \phi(t) e^{-i \xi t}\,dt$)
is a finite cosine trigonometric polynomial $\sum_{k=0}^N a_k \cos(kx)$ for all $x \in \mathbb{R}$.
-/
theorem main :
    ∀ (φ : ℝ → ℝ), MeasureTheory.MemLp φ 2 MeasureTheory.volume → HasCompactSupport φ →
      ∃ (N : ℕ) (a : ℕ → ℝ), ∀ (x : ℝ),
        HasSum (fun n : ℤ =>
          ‖∫ t : ℝ, (φ t : ℂ) * Complex.exp (-Complex.I * (x + 2 * Real.pi * n) * t)‖ ^ 2)
          (∑ k ∈ Finset.range (N + 1), a k * Real.cos (k * x)) := by
  sorry

end OMA.S_mo_207547

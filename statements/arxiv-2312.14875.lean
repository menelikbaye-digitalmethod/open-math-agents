import Mathlib

/-!
# Powers of a stationary iteration matrix

Jonas Schmitt, *Automating the Design of Multigrid Methods with Evolutionary Program Synthesis*,
Theorem 1 in Section 2.2.
https://arxiv.org/abs/2312.14875

The powers of a finite square iteration matrix converge to zero exactly when its spectral
radius is less than one. The matrix spectrum is taken over the complex numbers, as in the
eigenvalue formula for the spectral radius. Convergence uses the maximum absolute row sum norm.
-/

namespace OMA.S_arxiv_2312_14875

open Filter Topology
open scoped Matrix.Norms.Operator

theorem main : ∀ (n : ℕ) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
    Tendsto (fun k : ℕ => G ^ k) atTop (𝓝 0) ↔ spectralRadius ℂ G < 1 := by
  sorry

end OMA.S_arxiv_2312_14875

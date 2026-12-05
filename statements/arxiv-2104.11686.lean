import Mathlib

/-!
# Counting-function representation of the buckling Riesz means

Davide Buoso, Paolo Luzzini, Luigi Provenzano, and Joachim Stubbe,
*On the spectral asymptotics for the buckling problem*,
Riesz mean identity immediately before Theorem 1.1.
https://arxiv.org/abs/2104.11686

For the buckling eigenvalues, counted with multiplicity, the Riesz mean of
every positive real order equals the integral of the counting function against
the truncated power kernel. The integral stops at the cutoff since the kernel
is supported below it. Only nonnegativity and local finiteness of the spectrum
enter this identity.
-/

namespace OMA.S_arxiv_2104_11686

noncomputable def spectralCount (σ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' j, if σ j < t then 1 else 0

theorem main :
    ∀ (σ : ℕ → ℝ), (∀ j, 0 ≤ σ j) →
      (∀ t, {j | σ j < t}.Finite) →
      ∀ (p z : ℝ), 0 < p → 0 < z →
      (∑' j, (max (z - σ j) 0) ^ p) =
        p * ∫ t in (0 : ℝ)..z, (z - t) ^ (p - 1) * spectralCount σ t := by
  sorry

end OMA.S_arxiv_2104_11686

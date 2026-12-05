import Mathlib

/-!
# MathOverflow 482961: Is the hypothesis "uniformly equivalent" needed?

Source: https://mathoverflow.net/questions/482961
Credit: @YevhenDiachenko0

The post quotes Lemma 2.3 of Shimorin: `H` is a Hilbert space of functions on a set `X` with
norm `‖·‖` and a reproducing kernel; `‖·‖_n` (`n ≥ 0`) are Hilbert norms on `H`, uniformly
equivalent to `‖·‖`, with `| ‖x‖_n² - ‖x‖_0² | ≤ ε_n ‖x‖²` and `ε_n → 0`; then the reproducing
kernels satisfy `k^n(z, w) → k^0(z, w)` pointwise. The question: can "uniformly equivalent"
be replaced by "each `‖·‖_n` is equivalent to `‖·‖`"? The theorem below is the lemma with
that weaker hypothesis.

Conventions. `H` is a linear subspace of `X → ℂ`. A Hilbert norm is given by an inner product
structure (`InnerProductSpace.Core`, conjugate linear in the first argument as in Mathlib) and
`nrm c x = √(re ⟨x, x⟩)`. Completeness of `H` for `‖·‖` is stated with Cauchy sequences. The
kernel of `c` is `k`, with `⟨k w, f⟩ = f w`; `kn n` is the kernel of the `n`-th inner product
(it exists by the Riesz theorem and is unique), and `k^n(z, w) = (kn n w) z`.
-/

namespace OMA.S_mo_482961

open Filter Topology

/-- The norm of an inner product structure. -/
noncomputable def nrm {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x : E) : ℝ :=
  Real.sqrt (RCLike.re (c.inner x x))

theorem main : ∀ (X : Type) (H : Submodule ℂ (X → ℂ))
    (c : InnerProductSpace.Core ℂ H) (cn : ℕ → InnerProductSpace.Core ℂ H)
    (k : X → H) (kn : ℕ → X → H) (ε : ℕ → ℝ),
    (∀ u : ℕ → H, (∀ δ : ℝ, 0 < δ → ∃ N, ∀ m ≥ N, ∀ n ≥ N, nrm c (u m - u n) < δ) →
      ∃ l : H, ∀ δ : ℝ, 0 < δ → ∃ N, ∀ n ≥ N, nrm c (u n - l) < δ) →
    (∀ (w : X) (f : H), c.inner (k w) f = (f : X → ℂ) w) →
    (∀ (n : ℕ) (w : X) (f : H), (cn n).inner (kn n w) f = (f : X → ℂ) w) →
    (∀ n, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x : H, a * nrm c x ≤ nrm (cn n) x ∧ nrm (cn n) x ≤ b * nrm c x) →
    (∀ (n : ℕ) (x : H), |nrm (cn n) x ^ 2 - nrm (cn 0) x ^ 2| ≤ ε n * nrm c x ^ 2) →
    Tendsto ε atTop (𝓝 0) →
    ∀ z w : X, Tendsto (fun n => ((kn n w : H) : X → ℂ) z) atTop
      (𝓝 (((kn 0 w : H) : X → ℂ) z)) := by
  sorry

end OMA.S_mo_482961

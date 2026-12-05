import Mathlib

/-!
# A particular case of the general converse to the preimage (submanifold) theorem

Source: https://mathoverflow.net/questions/423480 (geooranalysis, 28 May 2022)
Credit: @sobrien032

> Claim: Given a connected and compact $n$-manifold $X \subset \mathbb{R}^{n+1}$, there always
> exists some smooth function $f: \mathbb{R}^{n+1} \rightarrow \mathbb{R}$, such that $X=f^{-1}(0)$
> and $0$ is a regular value of $f$.

`main` states the claim that every such hypersurface is the regular zero set of a globally
smooth real-valued function.

Conventions:
* `Ambient n` is ordinary real coordinate space, split as `(Fin n → ℝ) × ℝ` to single out
  the last coordinate. The statement ranges over all natural dimensions, including zero.
* In the smooth preimage-theorem and tubular-neighborhood setting, the subset is a smoothly
  embedded manifold without boundary. `SmoothHypersurface X` expresses the usual ambient
  coordinate definition: around each point of `X`, a local smooth diffeomorphism between
  open subsets carries `X` to the part of the last-coordinate-zero hyperplane in its target.
  Both directions are smooth on their respective open domains.
* `IsConnected` and `IsCompact` refer to the topology inherited from the ambient space.
  `ContDiff ℝ ∞` means smooth of all finite orders. Regularity of the value zero means
  that `fderiv ℝ f x` is surjective for each `x` with `f x = 0`.
* The claim in the question body specifies global smoothness. A later comment mentions
  relaxing smoothness while discussing the proposed extension. The reference request and the
  questions about the tubular-neighborhood construction concern the method of proof.
-/

open Set Function
open scoped ContDiff

namespace OMA.S_mo_423480

/-- Real coordinate space with its last coordinate split off. -/
abbrev Ambient (n : ℕ) := (Fin n → ℝ) × ℝ

/-- The ambient coordinate condition for an embedded smooth hypersurface without boundary. -/
def SmoothHypersurface {n : ℕ} (X : Set (Ambient n)) : Prop :=
  ∀ x ∈ X, ∃ e : OpenPartialHomeomorph (Ambient n) (Ambient n),
    x ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, y ∈ X ↔ (e y).2 = 0

theorem main : ∀ (n : ℕ) (X : Set (Ambient n)),
    IsConnected X → IsCompact X → SmoothHypersurface X →
    ∃ f : Ambient n → ℝ, ContDiff ℝ ∞ f ∧ X = f ⁻¹' ({0} : Set ℝ) ∧
      ∀ x, f x = 0 → Surjective (fderiv ℝ f x) := by
  sorry

end OMA.S_mo_423480

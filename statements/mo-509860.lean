import Mathlib

/-!
# Smooth unknotting of noncompact manifolds in high codimension

Source: https://mathoverflow.net/questions/509860
Credit: Sudharsan Rajendiran

The question asks whether there is a function `α : ℕ → ℕ` such that, for every connected smooth
`n`-manifold `N` (not necessarily compact), any two proper smooth embeddings of `N` into
`ℝ^{α(n)}` are smoothly ambient isotopic. The asker expects a positive answer (suggesting
`α(n) = 2n + 1` via general position and Wu's theorem) but is unsure whether these theorems need
compactness and whether they give a smooth ambient isotopy. We state the positive answer
(existence of such `α`); the question has no answer on MathOverflow.

Conventions:
* A smooth `n`-manifold is a Hausdorff, second-countable, connected topological space `N` with a
  `C^∞` atlas modelled on `EuclideanSpace ℝ (Fin n)` (boundaryless).
* A proper smooth embedding is `Manifold.IsSmoothEmbedding` (a `C^∞` immersion that is a
  topological embedding) together with `IsProperMap`.
* A smooth ambient isotopy is a jointly `C^∞` map `H : ℝ × ℝ^m → ℝ^m` with a jointly `C^∞`
  inverse family `K` (so each `H t` is a diffeomorphism, depending smoothly on `t`), with
  `H 0 = id` and `H 1 ∘ f = g`. Using all `t : ℝ` instead of `t ∈ [0, 1]` is equivalent after a
  smooth reparametrisation of time.
-/

namespace OMA.S_mo_509860

open scoped Manifold ContDiff

/-- `ℝ^m` as a Euclidean space. -/
abbrev Rn (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- `f` and `g` are smoothly ambient isotopic in `ℝ^m`. -/
def AmbientIsotopic {N : Type} {m : ℕ} (f g : N → Rn m) : Prop :=
  ∃ H K : ℝ × Rn m → Rn m, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ K ∧
    (∀ t x, H (t, K (t, x)) = x ∧ K (t, H (t, x)) = x) ∧
    (∀ x, H (0, x) = x) ∧ ∀ p, H (1, f p) = g p

theorem main :
    ∃ α : ℕ → ℕ, ∀ (n : ℕ) (N : Type) [TopologicalSpace N] [T2Space N]
      [SecondCountableTopology N] [ConnectedSpace N] [ChartedSpace (Rn n) N]
      [IsManifold (𝓡 n) ∞ N] (f g : N → Rn (α n)),
      Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, Rn (α n)) ∞ f → IsProperMap f →
      Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, Rn (α n)) ∞ g → IsProperMap g →
      AmbientIsotopic f g := by
  sorry

end OMA.S_mo_509860

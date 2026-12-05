import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# A continuous bi-Lipschitz shrinking of a domain into a compact subset

Source: https://mathoverflow.net/questions/331172

This states the main assertion (1) for every bounded domain in real Euclidean space.
A domain is a nonempty, open, connected set. The maps are defined on its closure,
and each has compact range contained in the domain. A Lipschitz and an
antilipschitz bound express bi-Lipschitzness onto the range and may vary with the
index. Convergence to the identity is pointwise on the entire closure. The post
also asks for references and discusses additional boundary hypotheses.
-/

namespace OMA.S_mo_331172

open Filter Set
open scoped NNReal Topology

/-- Every bounded Euclidean domain admits the pointwise shrinking in (1). -/
theorem main :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      ∃ F : ℕ → (closure Ω) → EuclideanSpace ℝ (Fin n),
        (∀ k, (∃ L : ℝ≥0, LipschitzWith L (F k)) ∧
          (∃ K : ℝ≥0, AntilipschitzWith K (F k)) ∧
          IsCompact (range (F k)) ∧ range (F k) ⊆ Ω) ∧
        ∀ x : closure Ω, Tendsto (fun k ↦ F k x) atTop (𝓝 (x : EuclideanSpace ℝ (Fin n))) := by
  sorry

end OMA.S_mo_331172

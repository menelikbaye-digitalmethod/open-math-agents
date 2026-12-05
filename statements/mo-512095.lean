import Mathlib
/-! # Neat Embeddings of Manifolds with faces
https://mathoverflow.net/questions/512095

A counterexample in the strip (one cube coordinate and one real coordinate).
`F` is a smooth ambient extension; nonvanishing of its normal derivative at
the endpoints expresses transversality. A cylinder over an endpoint neighborhood
has constant real fiber `W`.
-/
open scoped ContDiff
namespace OMA.S_mo_512095
abbrev I := Set.Icc (0 : ℝ) 1

theorem main : ∃ (F : ℝ → ℝ × ℝ) (f : I → I × ℝ),
    ContDiff ℝ ∞ F ∧ (∀ t : I, F t = ((f t).1.val, (f t).2)) ∧
    Topology.IsEmbedding f ∧
    (∀ t : I, ((f t).1 = 0 ↔ t = 0) ∧ ((f t).1 = 1 ↔ t = 1)) ∧
    (∀ a ∈ ({0, 1} : Set ℝ), deriv (fun x => (F x).1) a ≠ 0) ∧
    ¬ ∃ (U : Set I) (W : Set ℝ), IsOpen U ∧ 0 ∈ U ∧
      Set.range f ∩ (U ×ˢ Set.univ) = U ×ˢ W := by sorry
end OMA.S_mo_512095

import Mathlib
/-! # When is the angular metric on the space of directions intrinsic?
https://mathoverflow.net/questions/432910

Counterexample to the stated sufficiency without a dimension > 1 caveat: the Euclidean line. At every base point, every nontrivial unit-speed segment has one of the two constant unit velocities. In the resulting (already complete, finite) unit sphere of velocities the angular distance is finite, but the two opposite directions cannot even be joined continuously.
-/
namespace OMA.S_mo_432910
abbrev Dir := {v : ℝ // |v| = 1}
noncomputable def angle (v w : Dir) := Real.arccos (v.val * w.val)
def left : Dir := ⟨-1, by norm_num⟩
def right : Dir := ⟨1, by norm_num⟩
theorem main : (∀ (p L : ℝ) (g : ℝ → ℝ), 0 < L → g 0 = p →
    (∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, dist (g s) (g t) = dist s t) →
    ∃ v : Dir, ∀ t ∈ Set.Icc 0 L, g t = p + t * v.val) ∧
    angle left right = Real.pi ∧ ¬ ∃ c : ℝ → Dir, c 0 = left ∧ c 1 = right ∧
      (∀ v : Dir, ContinuousOn (fun t => angle v (c t)) (Set.Icc 0 1)) := by sorry
end OMA.S_mo_432910

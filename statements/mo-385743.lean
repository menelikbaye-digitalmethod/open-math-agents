import Mathlib

namespace OMA.S_mo_385743

/-- https://mathoverflow.net/questions/385743
The infinite dihedral group (the rank-one affine Coxeter group) admits a
scaling embedding for every nonzero integral scale m: rotations and
reflections indexed by z are sent to those indexed by mz. This constructs
copies of the group but does not calculate their indices.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ m : ZMod 0, m ≠ 0 →
    ∃ φ : DihedralGroup 0 →* DihedralGroup 0, Function.Injective φ ∧
      (∀ z, φ (DihedralGroup.r z) = DihedralGroup.r (m * z)) ∧
      (∀ z, φ (DihedralGroup.sr z) = DihedralGroup.sr (m * z)) := by
  sorry

end OMA.S_mo_385743
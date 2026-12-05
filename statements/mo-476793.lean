import Mathlib

/-! # Differentials on free algebras over operads
Source: https://mathoverflow.net/questions/476793 -/
namespace OMA.S_mo_476793
/-- The positive-length tensor algebra on the one-dimensional ground-field
algebra, using the canonical identifications `K ^⊗ n ≃ K`. -/
abbrev Words (K : Type) [Field K] := DirectSum ℕ (fun _ : ℕ => K)
/-- The graded pieces of the proposed free algebra on the ground field in
homological degree zero. -/
def GradedWords (K : Type) [Field K] (i : ℤ) : ModuleCat K :=
  if i = 0 then ModuleCat.of K (Words K) else ModuleCat.of K PUnit
/-- For the ground-field algebra, every degree-lowering differential on the
proposed free algebra is zero, while its degree-zero piece (and hence its
zero-th homology) is not isomorphic to the ground field. -/
theorem main : ∀ (K : Type) [Field K]
    (d : (i : ℤ) → GradedWords K i →ₗ[K] GradedWords K (i - 1)),
    (∀ i, (d (i - 1)).comp (d i) = 0) →
    (∀ i, d i = 0) ∧
    ¬ Nonempty (GradedWords K 0 ≃ₗ[K] K) := by
  sorry
end OMA.S_mo_476793

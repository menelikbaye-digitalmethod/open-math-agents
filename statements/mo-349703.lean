import Mathlib

/-!
# Spanning the exterior square by short words in permutations

Source: https://mathoverflow.net/questions/349703
Credit: @ijohanne

For a fixed field K the question asks for bounds uniform in the degree n and
the generating set A. The starting vector may depend on A. Since A contains
the identity, its k-th set power also contains every shorter word.
-/

namespace OMA.S_mo_349703

open scoped Pointwise

/-- The action induced by permuting the standard basis of Kⁿ. -/
noncomputable def onWedge (K : Type*) [Field K] {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (⋀[K]^2 (Fin n → K)) →ₗ[K] (⋀[K]^2 (Fin n → K)) :=
  exteriorPower.map 2 (LinearEquiv.piCongrLeft' K (fun _ : Fin n => K) g).toLinearMap

/-- For every admissible generating set, some vector has a spanning orbit
under products of at most k(n) generators. -/
def SpanningBound (K : Type*) [Field K] (k : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (A : Set (Equiv.Perm (Fin n))), 1 ∈ A → A⁻¹ = A →
    Subgroup.closure A = ⊤ →
    ∃ w : ⋀[K]^2 (Fin n → K),
      Submodule.span K ((fun g => onWedge K g w) '' (A ^ k n)) = ⊤

/-- The three spanning-time bounds asked for in the source. -/
theorem main : ∀ (K : Type*) [Field K],
    (∃ k : ℕ → ℕ, SpanningBound K k ∧ Asymptotics.IsLittleO Filter.atTop
      (fun n => (k n : ℝ)) (fun n => (n : ℝ) ^ 2)) ∧
    (∃ k : ℕ → ℕ, SpanningBound K k ∧ Asymptotics.IsBigO Filter.atTop
      (fun n => (k n : ℝ)) (fun n => (n : ℝ) ^ (3 / 2 : ℝ))) ∧
    (∃ k : ℕ → ℕ, SpanningBound K k ∧ Asymptotics.IsBigO Filter.atTop
      (fun n => (k n : ℝ)) (fun n => (n : ℝ) * Real.log n)) := by
  sorry

end OMA.S_mo_349703

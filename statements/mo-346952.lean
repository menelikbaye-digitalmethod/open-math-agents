import Mathlib

/-!
# MathOverflow 346952

Source: https://mathoverflow.net/questions/346952

Given any manifold `M`, do there exist a Lie group `G` and closed subgroups
`Γ` and `H` of `G` such that `M` is homeomorphic to the double coset space
`Γ \ G / H`?
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_346952

/-- The setoid whose classes are the double cosets `Γ g H`. -/
def DoubleCosetSetoid {G : Type} [Group G] (Γ H : Subgroup G) : Setoid G where
  r g g' := ∃ γ ∈ Γ, ∃ h ∈ H, g' = γ * g * h
  iseqv := ⟨
    fun g => ⟨1, Subgroup.one_mem Γ, 1, Subgroup.one_mem H, by simp⟩,
    fun {g g'} ⟨γ, hγ, h, hh, eq⟩ =>
      ⟨γ⁻¹, Subgroup.inv_mem Γ hγ, h⁻¹, Subgroup.inv_mem H hh, by subst eq; group⟩,
    fun {g g' g''} ⟨γ, hγ, h, hh, e1⟩ ⟨γ', hγ', h', hh', e2⟩ =>
      ⟨γ' * γ, Subgroup.mul_mem Γ hγ' hγ, h * h', Subgroup.mul_mem H hh hh',
        by subst e1; subst e2; group⟩
  ⟩

/-- A finite-dimensional Lie group, packaged so that the data can appear
in an existential statement. -/
structure FiniteDimLieGroup where
  g : ℕ
  carrier : Type
  group : Group carrier
  topologicalSpace : TopologicalSpace carrier
  t2Space : T2Space carrier
  secondCountableTopology : SecondCountableTopology carrier
  chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin g)) carrier
  isManifold : IsManifold (𝓡 g) ∞ carrier
  lieGroup : LieGroup (𝓡 g) ∞ carrier

theorem main :
    ∀ (n : ℕ) (M : Type)
      [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M],
      ∃ (L : FiniteDimLieGroup)
        (Γ H : @Subgroup L.carrier L.group),
        letI := L.group
        letI := L.topologicalSpace
        IsClosed (Γ : Set L.carrier) ∧
        IsClosed (H : Set L.carrier) ∧
          Nonempty (M ≃ₜ Quotient (DoubleCosetSetoid Γ H)) := by
  sorry

end OMA.S_mo_346952

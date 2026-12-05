import Mathlib

/-! # Local contractibility of group of symplectomorphisms for open manifolds
https://mathoverflow.net/questions/358939 -/

namespace OMA.S_mo_358939

open Filter Topology

abbrev Plane := ℝ × ℝ
abbrev M := ℕ × Plane
def area (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Symplectomorphisms of the countable disjoint union of standard symplectic planes. -/
structure Symp where
  map : M ≃ₜ M
  smooth : ∀ n : ℕ, ContDiff ℝ ⊤ (fun x : Plane => (map (n, x)).2)
  smooth_inv : ∀ n : ℕ, ContDiff ℝ ⊤ (fun x : Plane => (map.symm (n, x)).2)
  preserve : ∀ (n : ℕ) (x u v : Plane),
    area (fderiv ℝ (fun y : Plane => (map (n, y)).2) x u)
         (fderiv ℝ (fun y : Plane => (map (n, y)).2) x v) = area u v

noncomputable def jet (s : Symp) (n : ℕ) :
    C(Plane, M) × C(Plane, Plane →L[ℝ] Plane) :=
  (⟨fun x => s.map (n, x), s.map.continuous.comp (continuous_const.prodMk continuous_id)⟩,
   ⟨_, (s.smooth n).continuous_fderiv (by norm_num)⟩)

/-- Compact-open C¹ topology, using the countable atlas by the components. -/
noncomputable instance : TopologicalSpace Symp := TopologicalSpace.induced jet inferInstance

theorem main : ∀ s : Symp, ∀ U : Set Symp, U ∈ 𝓝 s → ∃ V : Set Symp, V ∈ 𝓝 s ∧ V ⊆ U ∧
    ∃ h : C(unitInterval × V, U),
      (∀ x : V, (h (0, x) : Symp) = x) ∧ ∃ c : U, ∀ x : V, h (1, x) = c := by sorry

end OMA.S_mo_358939

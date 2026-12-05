import OMAStatements.S_mo_71771
import Mathlib

open scoped BigOperators
open OMA.S_mo_71771

noncomputable section

private theorem sum_vertex : ∑ i, vertex i = 0 := by
  apply Subtype.ext
  funext j
  change (∑ i, vertex i : Plane).val j = 0
  simp [Finset.sum_apply, vertex, Finset.sum_sub_distrib, eq_comm]

private theorem expand (x : Plane) : ∑ i, x.val i • vertex i = x := by
  have hx : ∑ i, x.val i = 0 := by
    change sumMap x.val = 0
    exact x.property
  apply Subtype.ext
  funext j
  change (∑ i, x.val i • vertex i : Plane).val j = x.val j
  simp [Finset.sum_apply, vertex, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, eq_comm]

private def forward : (Plane →ₗ[ℂ] V) →ₗ[ℂ] Centered where
  toFun f := ⟨fun i => f (vertex i), by
    change (∑ i, LinearMap.proj i) _ = 0
    simp only [LinearMap.sum_apply, LinearMap.proj_apply, ← map_sum, sum_vertex, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def backward (t : Centered) : Plane →ₗ[ℂ] V where
  toFun x := ∑ i, x.val i • t.val i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul, Finset.smul_sum]

private theorem backward_vertex (t : Centered) (i : Fin 3) : backward t (vertex i) = t.val i := by
  have ht : ∑ j, t.val j = 0 := by simpa [Centered, LinearMap.sum_apply] using t.property
  change ∑ j, ((if i = j then (1 : ℂ) else 0) - 1 / 3) • t.val j = t.val i
  simp [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ht]

private def ordered : (Plane →ₗ[ℂ] V) ≃ₗ[ℂ] Centered :=
  { forward with
    invFun := backward
    left_inv := fun f => by
      apply LinearMap.ext
      intro x
      change (∑ i, x.val i • f (vertex i)) = f x
      simp only [← map_smul, ← map_sum, expand]
    right_inv := fun t => by
      apply Subtype.ext
      funext i
      exact backward_vertex t i }

private theorem perm_vertex (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permPlane σ (vertex i) = vertex (σ i) := by
  apply Subtype.ext
  funext j
  change ((if i = σ.symm j then (1 : ℂ) else 0) - 1 / 3) = _
  simp [vertex, Equiv.eq_symm_apply]

private theorem perm_expand (σ : Equiv.Perm (Fin 3)) (x : Plane) :
    permPlane σ x = ∑ i, x.val i • vertex (σ i) := by
  calc
    _ = ∑ j, x.val (σ.symm j) • vertex j := (expand (permPlane σ x)).symm
    _ = _ := by simpa only [Equiv.symm_apply_apply] using
      (Equiv.sum_comp σ (fun j => x.val (σ.symm j) • vertex j)).symm

private theorem dim_eq : Module.finrank ℂ Plane = Module.finrank ℂ V := by
  have hsurj : Function.Surjective sumMap := by
    intro z
    refine ⟨fun i => if i = 0 then z else 0, ?_⟩
    simp [sumMap, LinearMap.sum_apply]
  have h := sumMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
  change 1 + Module.finrank ℂ Plane = 3 at h
  rw [Module.finrank_pi, Fintype.card_fin]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_71771.main := by
  refine ⟨ordered, fun _ _ => rfl, ?_, ?_⟩
  · intro f
    have hr : Submodule.span ℂ (Set.range fun i => f (vertex i)) = LinearMap.range f := by
      apply le_antisymm
      · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => ⟨vertex i, rfl⟩)
      · rintro y ⟨x, rfl⟩
        rw [← expand x, map_sum]
        exact Submodule.sum_mem _ fun i hi => by
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    change Function.Bijective f ↔ Submodule.span ℂ (Set.range fun i => f (vertex i)) = ⊤
    rw [hr, LinearMap.range_eq_top]
    exact ⟨fun h => h.2, fun h => ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim_eq).mpr h, h⟩⟩
  · intro f g
    constructor
    · rintro ⟨σ, h⟩
      refine ⟨σ, fun i => ?_⟩
      change g (vertex i) = f (vertex (σ i))
      simpa only [perm_vertex] using h (vertex i)
    · rintro ⟨σ, h⟩
      refine ⟨σ, fun x => ?_⟩
      calc
        g x = ∑ i, g (x.val i • vertex i) := by rw [← map_sum, expand]
        _ = ∑ i, f (x.val i • vertex (σ i)) :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]; exact congrArg (_ • ·) (h i)
        _ = f (permPlane σ x) := by rw [← map_sum, ← perm_expand]

end

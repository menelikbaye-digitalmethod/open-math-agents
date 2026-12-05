import OMAStatements.S_mo_396066
import Mathlib

open OMA.S_mo_396066

theorem OMA.solution : type_of% @OMA.S_mo_396066.main := by
  intro n k r hr
  let f := perm n
  let A := artin n k
  let q : W n →* f.range := f.rangeRestrict
  let C := Subgroup.closure (Set.range (fun a : f.range × Adj n =>
    A (r a.1 * FreeGroup.of a.2 * (r (a.1 * q (FreeGroup.of a.2)))⁻¹)))
  change f.ker.map A = C
  have basic (g : f.range) (p : Adj n) :
      A (r g * FreeGroup.of p * (r (g * q (FreeGroup.of p)))⁻¹) ∈ C :=
    Subgroup.subset_closure ⟨(g,p), rfl⟩
  have path (w : W n) : ∀ g : f.range,
      A (r g * w * (r (g * q w))⁻¹) ∈ C := by
    induction w using FreeGroup.induction_on with
    | C1 => intro g; simp
    | of p => intro g; exact basic g p
    | inv_of p _ =>
      intro g
      have h := C.inv_mem (basic (g * q (FreeGroup.of p)⁻¹) p)
      simpa [map_inv, mul_assoc] using h
    | mul u v hu hv =>
      intro g
      have h := C.mul_mem (hu g) (hv (g * q u))
      rw [← map_mul] at h
      simpa [map_mul, mul_assoc] using h
  apply le_antisymm
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp ha
    have hq : q w = 1 := Subtype.ext hw
    have h := path ((r 1)⁻¹ * w * r 1) 1
    have hz : q ((r 1)⁻¹ * w * r 1) = 1 := by simp [hq]
    rw [hz] at h
    simpa [mul_assoc] using h
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨g,p⟩,rfl⟩
    refine Subgroup.mem_map.mpr ⟨_, ?_, rfl⟩
    change f (r g * FreeGroup.of p * (r (g * q (FreeGroup.of p)))⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [hr g, hr (g * q (FreeGroup.of p))]
    change (g.val * f (FreeGroup.of p)) * (g.val * f (FreeGroup.of p))⁻¹ = 1
    exact mul_inv_cancel _

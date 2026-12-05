import OMAStatements.S_mo_492418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_492418.main := by
  intro G _ _ p _ S P₁ P₂ L₁ h₁ h₂ hL π hret hker
  let Q := S.subtype (Subgroup.le_normalizer.trans h₁)
  have hsur : Function.Surjective π := fun l => ⟨Subgroup.inclusion hL l, hret l⟩
  let T := Q.mapSurjective hsur
  have hQ : Q.toSubgroup = S.toSubgroup.subgroupOf P₁ := Sylow.coe_subtype _ _
  have hT : T.toSubgroup = Q.toSubgroup.map π := Sylow.coe_mapSurjective _ _
  have hmem (x : P₁) : π x ∈ T.toSubgroup ↔ x ∈ Q.toSubgroup := by
    rw [hT, Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, he⟩
      have hk : y⁻¹ * x ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
      have hm := Q.toSubgroup.mul_mem hy (hQ ▸ (show y⁻¹ * x ∈ S.toSubgroup.subgroupOf P₁ from hker hk))
      rwa [mul_inv_cancel_left] at hm
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hN : Subgroup.normalizer (T.toSubgroup : Set L₁) =
      (Subgroup.normalizer (S.toSubgroup : Set G)).subgroupOf L₁ := by
    ext l
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
    let a : P₁ := Subgroup.inclusion hL l
    have ha : π a = l := hret l
    constructor
    · intro hl x
      have hSP : S.toSubgroup ≤ P₁ := Subgroup.le_normalizer.trans h₁
      constructor
      · intro hx
        let y : P₁ := ⟨x, hSP hx⟩
        have hy : y ∈ Q.toSubgroup := by rw [hQ]; exact hx
        have hc : π (a * y * a⁻¹) ∈ T.toSubgroup := by
          rw [map_mul, map_mul, map_inv, ha]
          exact (hl (π y)).mp ((hmem y).mpr hy)
        have hm := (hmem _).mp hc
        rw [hQ] at hm
        exact hm
      · intro hx
        have hxP : x ∈ P₁ := by
          have h := P₁.mul_mem (P₁.mul_mem (P₁.inv_mem a.property) (hSP hx)) a.property
          change (l : G)⁻¹ * ((l : G) * x * (l : G)⁻¹) * (l : G) ∈ P₁ at h
          simpa [← mul_assoc] using h
        let y : P₁ := ⟨x, hxP⟩
        have hy : a * y * a⁻¹ ∈ Q.toSubgroup := by rw [hQ]; exact hx
        have hc := (hmem _).mpr hy
        rw [map_mul, map_mul, map_inv, ha] at hc
        have hm := (hmem y).mp ((hl (π y)).mpr hc)
        rw [hQ] at hm
        exact hm
    · intro hl x
      let y : P₁ := Subgroup.inclusion hL x
      have hy : π y = x := hret x
      have hc : π (a * y * a⁻¹) = l * x * l⁻¹ := by simp [ha, hy]
      rw [← hc, ← hy, hmem, hmem, hQ]
      exact hl x
  exact ⟨⟨T, hN⟩, ⟨T, by rw [hN]; intro x hx; exact h₂ hx⟩⟩

import OMAStatements.S_mo_315121
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_315121.main := by
  intro P V _ _ _ _ l hl hproj Q hQ f h p
  obtain ⟨Ω, hΩ, hs⟩ := h
  let u : P → l.ker := fun w => ⟨(l w)⁻¹ * w, by simp [MonoidHom.mem_ker, hproj]⟩
  have hu : Continuous u := (hl.inv.mul continuous_id).subtype_mk _
  refine ⟨(fun w => u (w * p⁻¹)) '' Ω, hΩ.image (hu.comp (continuous_id.mul continuous_const)), ?_⟩
  intro n hn
  obtain ⟨q, hq, w, hw, he⟩ := hs _ hn
  have he' : (n : P) = q * (w * p⁻¹) := by rw [← mul_assoc, ← he]; simp
  have hn1 : l (n : P) = 1 := n.property
  have hprod : l q * l (w * p⁻¹) = 1 := by rw [← map_mul, ← he', hn1]
  have heq : l (w * p⁻¹) = (l q)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  let a : l.ker := ⟨q * (l q)⁻¹, by simp [MonoidHom.mem_ker, hproj]⟩
  refine ⟨a, Q.mul_mem hq (Q.inv_mem (hQ q hq)), u (w * p⁻¹), ⟨w, hw, rfl⟩, ?_⟩
  apply Subtype.ext
  change (n : P) = (q * (l q)⁻¹) * ((l (w * p⁻¹))⁻¹ * (w * p⁻¹))
  rw [he', heq]
  group

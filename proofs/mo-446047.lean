import OMAStatements.S_mo_446047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446047.main := by
  intro K V Y _ _ _ _ _ _ _ _ O₁ O₂ W hle hd₁ hd₂ P B hp h₁ h₂ hB U x t
  let A : O₁ →ₗ[K] Y ⧸ W := W.mkQ.comp ((B x).comp O₁.subtype)
  have hA : U ≤ LinearMap.ker A := by
    intro a ha
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hB x a ha)
  let L := U.liftQ A hA
  let M : V → O₂ →ₗ[K] W := fun z => ((B z).comp O₂.subtype).codRestrict W (fun b => hB z b b.property)
  have hL (a : O₁) : L (U.mkQ a) = W.mkQ (B x a) := rfl
  have hM (z : V) (b : O₂) : (M z b : Y) = B z b := rfl
  have hadd (z v : V) : P (z + v) = P z + P v + B z v := by
    rw [hp]
    abel
  have hq (a : O₁) : W.mkQ (P (x + a)) = W.mkQ (P x) + L (U.mkQ a) := by
    have hz : W.mkQ (P a) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (h₁ a a.property)
    rw [hadd, map_add, map_add, hL, hz, add_zero]
  have hm (a : O₁) (b : O₂) : P (x + a + b) = P (x + a) + (M (x + a) b : Y) := by
    rw [hadd, h₂ b b.property, add_zero, hM]
  refine ⟨L, M, hL, hM, hq, hm, ?_⟩
  constructor
  · rintro ⟨s, hs, hst⟩
    let a : O₁ := ⟨s - x, hs⟩
    have ha : x + (a : V) = s := by dsimp [a]; abel
    have hh := hq a
    rw [ha, hst] at hh
    refine ⟨a, ?_, 0, ?_, ⟨0, map_zero _⟩⟩
    · rw [map_sub, hh]; abel
    · rw [ha, hst, sub_self]; rfl
  · rintro ⟨a, _, w, hw, b, hb⟩
    refine ⟨x + a + b, ?_, ?_⟩
    · have hh : x + (a : V) + (b : V) - x = (a : V) + (b : V) := by abel
      rw [hh]
      exact O₁.add_mem a.property (hle b.property)
    · rw [hm, hb, hw]; abel

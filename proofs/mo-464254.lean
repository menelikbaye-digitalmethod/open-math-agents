import OMAStatements.S_mo_464254
import Mathlib
open MulAction
theorem OMA.solution : type_of% @OMA.S_mo_464254.main := by
  classical
  intro l hl G _ _ e P _ _ _ v s hs F hF
  have allv (x : P) := exists_smul_eq G v x
  have fixeq (a : G) : a • v = v ↔ a ∈ Subgroup.zpowers s := by rw [← hs]; rfl
  have fv : F v = s := by simpa using hF 1
  refine ⟨?_, ?_, ?_⟩
  · let _ := Fintype.ofFinite G
    let _ := Fintype.ofFinite (orbit G v)
    let _ := Fintype.ofFinite (stabilizer G v)
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G v
    simp only [← Nat.card_eq_fintype_card] at h
    rw [hs, Nat.card_zpowers] at h
    have ho : orbit G v = Set.univ := Set.eq_univ_of_forall fun x => allv x
    rw [ho, Nat.card_congr (Equiv.Set.univ P)] at h
    exact Nat.eq_div_of_mul_eq_left (orderOf_pos s).ne' h
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := allv y
      rw [hF]
      exact isConj_iff.mpr ⟨a,rfl⟩
    · intro h
      obtain ⟨a,rfl⟩ := isConj_iff.mp h
      exact ⟨a • v,hF a⟩
  · constructor
    · intro inj a ha
      apply (fixeq a).mp
      apply inj
      rw [hF, fv, ha.eq]
      simp
    · intro hc x y h
      obtain ⟨a,rfl⟩ := allv x
      obtain ⟨b,rfl⟩ := allv y
      rw [hF,hF] at h
      have hh : Commute (b⁻¹ * a) s := by
        change _ * _ = _ * _
        calc
          _ = b⁻¹ * (a * s * a⁻¹) * a := by group
          _ = _ := by rw [h]; group
      have he := (fixeq _).mpr (hc _ hh)
      simpa [mul_smul] using congrArg (fun z : P => b • z) he

import OMAStatements.S_mo_325451
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325451.main) := by
  intro h
  have H := h 1 1 0 (fun _ => 0) (fun y => y 0) (convexOn_const 0 convex_univ)
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).convexOn convex_univ)
  have hf : ∀ y, OMA.S_mo_325451.conj (fun _ : Fin 1 → ℝ => (0:ℝ)) ((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ y) = 0 := by
    intro y
    simp [OMA.S_mo_325451.conj]
  have hg0 : OMA.S_mo_325451.conj (fun y : Fin 1 → ℝ => y 0) 0 = ⊤ := by
    rw [EReal.eq_top_iff_forall_lt]
    intro r
    refine lt_of_lt_of_le ?_ (le_iSup _ (fun _ : Fin 1 => -(r+1)))
    show (r:EReal) < (((0 : Fin 1 → ℝ) ⬝ᵥ (fun _ : Fin 1 => -(r+1)) - (-(r+1)) : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff, zero_dotProduct]
    linarith
  have hg1 : OMA.S_mo_325451.conj (fun y : Fin 1 → ℝ => y 0) (-(fun _ => -1)) = 0 := by
    simp [OMA.S_mo_325451.conj, dotProduct]
  have hL : (⨅ β ∈ Set.range (0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec,
      OMA.S_mo_325451.conj (fun _ : Fin 1 → ℝ => (0:ℝ)) ((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ β) +
      OMA.S_mo_325451.conj (fun y : Fin 1 → ℝ => y 0) (-β)) = ⊤ := by
    refine iInf_eq_top.2 fun β => iInf_eq_top.2 fun hβ => ?_
    obtain ⟨x, rfl⟩ := hβ
    rw [hf, Matrix.zero_mulVec, neg_zero, hg0, zero_add]
  have hR : (⨅ β : Fin 1 → ℝ,
      OMA.S_mo_325451.conj (fun _ : Fin 1 → ℝ => (0:ℝ)) ((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ β) +
      OMA.S_mo_325451.conj (fun y : Fin 1 → ℝ => y 0) (-β)) ≤ 0 := by
    refine le_trans (iInf_le _ (fun _ => -1)) ?_
    rw [hf, hg1]; simp
  rw [← H, hL] at hR
  exact absurd hR (by simp)

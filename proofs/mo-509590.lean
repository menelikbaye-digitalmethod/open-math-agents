import OMAStatements.S_mo_509590
import Mathlib
open Set OMA.S_mo_509590

theorem OMA.solution : type_of% @OMA.S_mo_509590.main := by
  intro lo hi a b ha hb ied hied
  rintro ⟨criterion, hcriterion⟩
  have hzero : Viable (Icc (0 : ℝ) 2) ({0} : Set ℝ) (fun _ => 0) ied a b
      (fun _ => 0) (fun _ => 0) := by
    intro s hs m hm
    have hm0 : m = 0 := hm
    subst m
    refine ⟨fun _ => s, fun _ => 0, rfl, rfl, ?_⟩
    intro t ht
    exact ⟨hs, rfl, hasDerivWithinAt_const .., by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)⟩
  have hL0 : LocallyLipschitz (fun _ : ℝ × ℝ => (0 : ℝ)) :=
    (LipschitzWith.const (0 : ℝ)).locallyLipschitz
  have hL1 : LocallyLipschitz (fun _ : ℝ × ℝ => (1 : ℝ)) :=
    (LipschitzWith.const (1 : ℝ)).locallyLipschitz
  have hc : criterion := (hcriterion (fun _ : ℝ × ℝ => (0 : ℝ)) hL0).mp hzero
  have hone : Viable (Icc (0 : ℝ) 2) ({0} : Set ℝ) (fun _ => 0) ied a b
      (fun _ => 0) (fun _ => (1 : ℝ)) :=
    (hcriterion (fun _ : ℝ × ℝ => (1 : ℝ)) hL1).mpr hc
  obtain ⟨S, M, hS0, hM0, H⟩ := hone 2 (by norm_num) 0 rfl
  have D : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun x : ℝ => S x - x) 0 (Ici 0) t := by
    intro t ht
    have hsub := (H t ht).2.2.1.fun_sub
      (hasDerivWithinAt_id t (Ici (0 : ℝ)))
    rw [sub_self] at hsub
    exact hsub
  have hconst := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (D t ht).differentiableWithinAt) (fun t ht => by
      rw [(D t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ ht)]; simp)
    (x := 0) (y := 1) (by simp) (by norm_num)
  have hu := (H 1 (by norm_num)).1.2
  linarith

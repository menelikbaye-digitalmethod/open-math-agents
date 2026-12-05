import OMAStatements.S_mo_78698
import Mathlib

open OMA.S_mo_78698

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78698.main) := by
  intro h
  let H : Plane → ℝ := Prod.fst
  let F : Plane → Plane := fun x => (-1, -(x.1^2 + x.2^2))
  let f : ℝ → Plane → Plane := fun _ _ => (0, -1)
  have hd (x v : Plane) : fderiv ℝ H x v = v.1 := by
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) x v = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  have hx (x : Plane) : hamiltonianField H x = (0, -1) := by
    simp [hamiltonianField, hd]
  obtain ⟨δ, hδ, hδ'⟩ := h H F f 0 1 contDiff_fst
    (by exact contDiff_const.prodMk ((contDiff_fst.pow 2 |>.add (contDiff_snd.pow 2)).neg))
    (by exact contDiff_const) zero_lt_one (by intro x t; rfl)
    (by simp [hx, sharp, F]) (by
      intro x hn
      rw [hd]
      change -(x.1^2 + x.2^2) < 0
      have hh : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
        by_contra! hc
        exact hn (Prod.ext hc.1 hc.2)
      rcases hh with hh | hh
      · nlinarith [sq_pos_of_ne_zero hh, sq_nonneg x.2]
      · nlinarith [sq_pos_of_ne_zero hh, sq_nonneg x.1])
    Set.univ Filter.univ_mem
  obtain ⟨γ, S, hS, hper, -, hsol⟩ := hδ' (δ/2) (by linarith) (by linarith)
  have hder (t : ℝ) : HasDerivAt (fun t => (γ t).1)
      (-((γ t).1^2 + (γ t).2^2) - δ/2) t := by
    have hs := hsol t
    rw [hx] at hs
    have hp := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hs
    change HasDerivAt (fun s => (γ s).1)
      (0 + (-((γ t).1^2 + (γ t).2^2) + (δ/2) * (-1))) t at hp
    convert hp using 1 <;> ring
  have ha : StrictAnti (fun t => (γ t).1) := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [(hder t).deriv]
    nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]
  have hb : (γ S).1 < (γ 0).1 := ha hS
  have hh : γ S = γ 0 := by simpa using hper 0
  rw [hh] at hb
  exact lt_irrefl _ hb

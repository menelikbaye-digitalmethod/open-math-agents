import OMAStatements.S_mo_423983
import Mathlib
open OMA.S_mo_423983
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423983.main) := by
  intro h
  let V : Plane → Plane := fun p => (p.2 ^ 2, 0)
  let W : Plane → Plane := fun p => (0, p.1 ^ 2)
  have hV : ContDiff ℝ ⊤ V := (contDiff_snd.pow 2).prodMk contDiff_const
  have hW : ContDiff ℝ ⊤ W := contDiff_const.prodMk (contDiff_fst.pow 2)
  have cV : Complete V := by
    intro p
    refine ⟨fun t => (p.1 + t * p.2 ^ 2, p.2), ?_, ?_⟩
    · simp
    · intro t
      convert ((hasDerivAt_const t p.1).add ((hasDerivAt_id t).mul_const (p.2 ^ 2))).prodMk (hasDerivAt_const t p.2) using 1 <;> simp [V]
  have cW : Complete W := by
    intro p
    refine ⟨fun t => (p.1, p.2 + t * p.1 ^ 2), ?_, ?_⟩
    · simp
    · intro t
      convert (hasDerivAt_const t p.1).prodMk ((hasDerivAt_const t p.2).add ((hasDerivAt_id t).mul_const (p.1 ^ 2))) using 1 <;> simp [W]
  obtain ⟨c, hc, hd⟩ := h V W hV hW cV cW (1, 1)
  have dx (t : ℝ) : HasDerivAt (fun s => (c s).1) ((c t).2 ^ 2) t := by
    simpa [V, W] using ((hd t).hasFDerivAt.fst).hasDerivAt
  have dy (t : ℝ) : HasDerivAt (fun s => (c s).2) ((c t).1 ^ 2) t := by
    simpa [V, W] using ((hd t).hasFDerivAt.snd).hasDerivAt
  have mx : Monotone (fun s => (c s).1) := monotone_of_deriv_nonneg (fun t => (dx t).differentiableAt) (fun t => by rw [(dx t).deriv]; positivity)
  have my : Monotone (fun s => (c s).2) := monotone_of_deriv_nonneg (fun t => (dy t).differentiableAt) (fun t => by rw [(dy t).deriv]; positivity)
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < (c t).1 + (c t).2 := by
    have a := mx ht
    have b := my ht
    simp [hc] at a b
    linarith
  let f : ℝ → ℝ := fun t => ((c t).1 + (c t).2)⁻¹ + t / 2
  have df (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f
      (-(((c t).2 ^ 2 + (c t).1 ^ 2) / ((c t).1 + (c t).2)^2) + 1/2) t := by
    have hh := (((dx t).add (dy t)).inv (ne_of_gt (pos t ht))).add ((hasDerivAt_id t).div_const 2)
    change HasDerivAt f (-((c t).2 ^ 2 + (c t).1 ^ 2) / ((c t).1 + (c t).2)^2 + 1/2) t at hh
    convert hh using 1 <;> ring
  have anti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t ht
      exact (df t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : 0 < t := by simpa using ht
      exact (df t ht'.le).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := by simpa using ht
      rw [(df t ht'.le).deriv]
      have hp := pos t ht'.le
      have hs : 0 < ((c t).1 + (c t).2)^2 := sq_pos_of_pos hp
      have hq : (1:ℝ)/2 ≤ ((c t).2 ^ 2 + (c t).1 ^ 2) / ((c t).1 + (c t).2)^2 := by
        apply (le_div_iff₀ hs).2
        nlinarith [sq_nonneg ((c t).1 - (c t).2)]
      linarith
  have ha := anti (show (0:ℝ) ∈ Set.Ici 0 by simp) (show (3:ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num : (0:ℝ) ≤ 3)
  have hp : 0 < ((c 3).1 + (c 3).2)⁻¹ := inv_pos.mpr (pos 3 (by norm_num))
  norm_num [f, hc] at ha
  linarith

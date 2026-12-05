import OMAStatements.S_mo_238997
import Mathlib

-- Problem: MathOverflow 238997
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Part 1: a translate by (h, k) meets the graph of g at abscissae x < y exactly when the chord
of f over [x, y] and the chord of g over [x + h, y + h] have the same increments; conversely
such chords give the translate h = u - x, k = g u - f x. Part 2: by the mean value theorem the
two equal chord slopes are values of f' on (a, b) and g' on (c, d), contradicting disjointness. -/

open OMA.S_mo_238997 Set

theorem OMA.solution : type_of% @OMA.S_mo_238997.main := by
  intro f g a b c d
  refine ⟨?_, ?_⟩
  · constructor
    · intro H x y u v hx hy hu hv hxy hd heq
      have h1 : x + (u - x) = u := by ring
      have h2 : y + (u - x) = v := by linarith
      have hu' : x + (u - x) ∈ Icc c d := by rw [h1]; exact hu
      have hv' : y + (u - x) ∈ Icc c d := by rw [h2]; exact hv
      have hk : f x + (g u - f x) = g (x + (u - x)) := by rw [h1]; ring
      have := H (u - x) (g u - f x) x y hxy hx hy hu' hv' hk
      apply this
      rw [h2]
      linarith
    · intro H h k x y hxy hx hy hxh hyh heq hne
      exact H x y (x + h) (y + h) hx hy hxh hyh hxy (by ring) (by linarith)
  · intro hfc hgc hfd hgd hdisj
    intro h k x y hxy hx hy hxh hyh heq hne
    have hsub1 : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hsub2 : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
    have hsub3 : Icc (x + h) (y + h) ⊆ Icc c d := Icc_subset_Icc hxh.1 hyh.2
    have hsub4 : Ioo (x + h) (y + h) ⊆ Ioo c d := Ioo_subset_Ioo hxh.1 hyh.2
    obtain ⟨ξ, hξ, hfξ⟩ := exists_deriv_eq_slope f hxy (hfc.mono hsub1) (hfd.mono hsub2)
    have hxy' : x + h < y + h := by linarith
    obtain ⟨η, hη, hgη⟩ := exists_deriv_eq_slope g hxy' (hgc.mono hsub3) (hgd.mono hsub4)
    have key : deriv f ξ = deriv g η := by
      rw [hfξ, hgη]
      have e1 : (y + h) - (x + h) = y - x := by ring
      have e2 : g (y + h) - g (x + h) = f y - f x := by linarith
      rw [e1, e2]
    have m1 : deriv f ξ ∈ deriv f '' Ioo a b := ⟨ξ, hsub2 hξ, rfl⟩
    have m2 : deriv f ξ ∈ deriv g '' Ioo c d := ⟨η, hsub4 hη, key.symm⟩
    exact Set.disjoint_left.1 hdisj m1 m2

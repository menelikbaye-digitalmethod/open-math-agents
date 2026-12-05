import OMAStatements.S_mo_135826
import Mathlib

open OMA.S_mo_135826

theorem OMA.solution : type_of% @OMA.S_mo_135826.main := by
  intro E F _ _ _ _ T u A V R M hM hV hV0 hR hRA hD
  let C : ℝ → ℝ → E := fun h t => A h t + V h t (u h - A h 0)
  have hres : ∀ h, R h (C h) = R h (A h) := by
    intro h
    change R h (A h + (fun t => V h t (u h - A h 0))) = _
    rw [map_add, hR, add_zero]
  refine ⟨?_, hres, ?_, ?_⟩
  · intro h
    change A h 0 + V h 0 (u h - A h 0) = u h
    rw [hV0 h]
    simp
  · change negligible T (fun h => R h (C h))
    simpa only [hres] using hRA
  · intro N
    obtain ⟨K, hK, hbound⟩ := hD N
    refine ⟨M * K, mul_nonneg hM hK, ?_⟩
    intro h hh hle t ht
    change ‖(A h t + V h t (u h - A h 0)) - A h t‖ ≤ _
    rw [add_sub_cancel_left]
    calc
      ‖V h t (u h - A h 0)‖ ≤ ‖V h t‖ * ‖u h - A h 0‖ :=
        (V h t).le_opNorm _
      _ ≤ M * (K * h ^ N) := mul_le_mul (hV h t ht) (hbound h hh hle) (norm_nonneg _) hM
      _ = (M * K) * h ^ N := by ring

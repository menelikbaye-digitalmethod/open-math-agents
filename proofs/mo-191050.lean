import OMAStatements.S_mo_191050
import Mathlib

open OMA.S_mo_191050

theorem OMA.solution : type_of% @OMA.S_mo_191050.main := by
  intro n d s hn hd hs W _ _ b V R hRV L hsym hsum
  constructor
  · intro h v hv hall
    have hz : energy L v = 0 := b.ext (fun i => by simpa using hall i)
    obtain ⟨w, _, hw⟩ := h v hv
    exact hw (by simp [hz])
  · intro h v hv
    by_cases hr : v ∈ R
    · exact ⟨0, by simp, fun _ => hr⟩
    · have hnz : ¬ ∀ i, energy L v (b i) = 0 := fun ha => hr (h v hv ha)
      push_neg at hnz
      obtain ⟨i, hi⟩ := hnz
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · have hp : 0 < energy L v (-(b i)) := by rw [map_neg]; exact neg_pos.mpr hneg
        exact ⟨-(b i), hp.le, fun he => (hp.ne' he).elim⟩
      · exact ⟨b i, hpos.le, fun he => (hpos.ne' he).elim⟩

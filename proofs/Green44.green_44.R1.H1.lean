import OMAReductions.R_Green44_green_44_R1
import Mathlib

theorem OMA.solution : OMA.R_Green44_green_44_R1.H1 := by
  intro h N p A r hp hm hN hA
  have := fun i => NeZero.of_pos (hp i).pos
  convert h N p (fun i => (A i).image ZMod.val) hp (fun i => hm i.castSucc_lt_succ) hN (fun i r hr => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr; exact ZMod.val_lt a) fun i => by rw [Finset.card_image_of_injective _ (ZMod.val_injective _), hA] using 4
  simp [r, ← ZMod.val_natCast, (ZMod.val_injective _).eq_iff]

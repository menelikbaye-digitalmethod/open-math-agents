import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2

open Finset OMA.R_Erdos142_erdos_142_variants_lower_R3 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2.H1 := by
  intro p hp E hE
  letI : NeZero p := ⟨hp.ne_zero⟩
  -- Taking the least representative after subtracting one gives a lift into [1, p].
  let lift (x : ZMod p) := (x - 1).val + 1
  have cast_lift (x : ZMod p) : (lift x : ZMod p) = x := by
    simp [lift]
  have injective : Function.Injective lift := fun x y h =>
    (cast_lift x).symm.trans ((congrArg (fun n : ℕ => (n : ZMod p)) h).trans (cast_lift y))
  have interval : E.image lift ⊆ Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.succ_pos _, ZMod.val_lt (x - 1)⟩
  rw [← card_image_of_injective E injective]
  apply card_le_r interval
  rw [apFree_iff (by decide : 1 < (4 : ℕ))]
  rintro ⟨a, d, hd, terms⟩
  apply hE
  refine ⟨(a : ZMod p), (d : ZMod p), ?_, fun i hi => ?_⟩
  · intro hz
    have hpd := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).mp hz)
    have ha := mem_Icc.mp (interval (by simpa using terms 0 (by decide)))
    have had := mem_Icc.mp (interval (by simpa using terms 1 (by decide)))
    omega
  · obtain ⟨x, hx, he⟩ := mem_image.mp (mem_coe.mp (terms i hi))
    have hcast := cast_lift x
    rw [he] at hcast
    rw [← hcast] at hx
    simpa only [Nat.cast_add, Nat.cast_mul] using hx

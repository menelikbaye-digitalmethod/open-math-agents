import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1

-- Shift the residues of `E` into `[1, m]`; a progression there gives one in `E`
-- (the translated-residue argument of the first merged proof, by @weed1231).
open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1.H1 := by
  classical
  intro k m hk hm E hE
  have : NeZero m := ⟨by omega⟩
  have s : E.image (·.val + 1) ⊆ Icc 1 m := by
    simp [image_subset_iff, ZMod.val_lt]
  rw [← card_image_of_injective E (f := (·.val + 1)) fun x y h => ZMod.val_injective m (by simpa using h)]
  refine le_csSup ⟨m, by rintro x ⟨T, hT, -, rfl⟩; simpa using card_le_card hT⟩ ⟨_, s, (OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3.apFree_iff (by omega)).2 ?_, rfl⟩
  rintro ⟨a, d, hd, h⟩
  have p := mem_Icc.1 (s (h 0 (by omega)))
  have q := mem_Icc.1 (s (h 1 (by omega)))
  refine hE ⟨a - 1, d, fun e => ?_, fun i j => ?_⟩
  · have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d m).1 e)
    omega
  · obtain ⟨z, w, e⟩ := mem_image.1 (h i j)
    have e := congrArg (Nat.cast : ℕ → ZMod m) e
    simp at e
    convert w using 1
    linear_combination -e

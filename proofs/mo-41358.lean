import OMAStatements.S_mo_41358
import Mathlib

open OMA.S_mo_41358 in
theorem OMA.solution : type_of% @OMA.S_mo_41358.main := by
  have h1 : sumLattice.range = parityMap.ker := by
    ext v
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      show (((x.1 + x.2) + (x.1 - x.2) : ℤ) : ZMod 2) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2
        (by exact_mod_cast (⟨x.1, by ring⟩ : (2 : ℤ) ∣ (x.1 + x.2) + (x.1 - x.2)))
    · intro h
      have h0 : ((v.1 + v.2 : ℤ) : ZMod 2) = 0 := h
      have h' : (2 : ℤ) ∣ v.1 + v.2 := by
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0
      obtain ⟨c, hc⟩ := h'
      refine ⟨(c, v.1 - c), ?_⟩
      show (c + (v.1 - c), c - (v.1 - c)) = v
      ext
      · show c + (v.1 - c) = v.1
        ring
      · show c - (v.1 - c) = v.2
        linarith
  refine ⟨h1, ?_⟩
  rw [h1, AddSubgroup.index_ker]
  have hs : Function.Surjective parityMap := by
    intro z
    have hz : z = 0 ∨ z = 1 := by
      revert z
      decide
    rcases hz with rfl | rfl
    · refine ⟨(0, 0), ?_⟩
      show (((0 : ℤ) + 0 : ℤ) : ZMod 2) = 0
      simp
    · refine ⟨(1, 0), ?_⟩
      show (((1 : ℤ) + 0 : ℤ) : ZMod 2) = 1
      simp
  rw [AddMonoidHom.range_eq_top.2 hs]
  simp

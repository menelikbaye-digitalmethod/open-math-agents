import OMAStatements.S_oeis_a352329
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352329.main) := by
  refine fun h => h ((Finset.range (10 ^ 9)).finite_toSet.subset ?_)
  rintro n ⟨⟨k, -, hp⟩, -⟩
  have hk : k ≤ 9 := by
    by_contra hk
    have : 10 < 10 := Nat.digits_lt_base (by decide) (List.mem_reverse.mp
      (hp.mem_iff.mpr (List.mem_ofFn.mpr ⟨⟨9, by omega⟩, rfl⟩)))
    omega
  have hl : (Nat.digits 10 n).length = k := by
    simpa [OMA.S_oeis_a352329.decimalDigits] using hp.length_eq
  have := Nat.lt_base_pow_length_digits (b := 10) (m := n) (by decide)
  rw [hl] at this
  have := Nat.pow_le_pow_right (show 0 < 10 by decide) hk
  simp only [Finset.mem_coe, Finset.mem_range]
  omega

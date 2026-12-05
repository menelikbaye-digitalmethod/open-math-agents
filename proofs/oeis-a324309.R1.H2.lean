import OMAReductions.R_oeis_a324309_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a324309_R1.H2 := by
  intro n _ m hm
  rcases hm with ⟨hndvd, hdbl⟩
  by_contra hlt
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hm' with rfl | rfl
  · exact hndvd (dvd_zero 10)
  · rcases hdbl with ⟨d, hd⟩
    rw [one_pow] at hd
    have hdig : Nat.digits 10 1 = [1] := by decide
    rw [hdig] at hd
    have hlen := hd.length_le
    simp at hlen

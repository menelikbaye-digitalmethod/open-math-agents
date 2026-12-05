import OMAStatements.S_oeis_a112726
import Mathlib

open OMA.S_oeis_a112726 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a112726.main) := by
  intro h
  have q : a 5 ≤ 4899999987 := Nat.sInf_le ⟨by decide, by decide, by decide⟩
  rw [h 5 (by decide)] at q
  exact absurd q (by decide)

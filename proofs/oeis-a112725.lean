import OMAStatements.S_oeis_a112725
import Mathlib

open OMA.S_oeis_a112725 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a112725.main) := by
  intro h; exact absurd ((h 5 (by decide)) ▸ (by exact Nat.sInf_le ⟨by decide, by decide, by decide⟩ : A062567 (3 ^ 5) ≤ 4899999987)) (by decide)

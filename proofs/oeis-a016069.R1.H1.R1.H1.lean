import OMAReductions.R_oeis_a016069_R1_H1_R1
import Mathlib

/-! The finite table of `oeis-a016069.R1.H1.R1` is checked by kernel evaluation:
every listed root has a square with exactly two distinct decimal digits, the core roots
have zero-free squares, and the ranks of the shifted roots `1, 2, 3 · 10^j` for
`34 ≤ n ≤ 100` are the stated ones. -/

theorem OMA.solution : OMA.R_oeis_a016069_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a016069_R1_H1_R1.H1 OMA.S_oeis_a016069.P
  dsimp only
  decide +kernel

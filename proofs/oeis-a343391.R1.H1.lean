import OMAReductions.R_oeis_a343391_R1

/-!
Step oeis-a343391.R1.H1: the finite range `n ≤ 40`.

`a n` counts the triples `(x, y, z)` in the ranges `1..√n`, `1..√(4n+3)`, `1..√√(6n+5)` with
`x² + y²/4 + z⁴/6 = n`.  The definition is pure natural-number arithmetic — no primality test — so
the kernel evaluates all forty values at once and `decide +kernel` settles the range.
-/

open OMA.S_oeis_a343391

theorem OMA.solution : OMA.R_oeis_a343391_R1.H1 := by
  intro n h1 h2
  have h : ∀ n ∈ Finset.Icc 1 40, 0 < a n := by decide +kernel
  exact h n (Finset.mem_Icc.mpr ⟨h2, h1⟩)

-- ci: re-request check-proof (the empty re-attempt commits do not match the proofs/** path filter)

import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1

-- Credit: @Oceanswave

/-!
# Zagier's Conjecture, Weights ≥ 3: Split Off Weight 3 via Euler's Identity `ζ(2, 1) = ζ(3)`

`ZagierMZV.zagier_conjecture.R1.H3.R1.H2` asks for `Module.finrank ℚ (mzvSpanOfWeight n) =
zagierDim n` for all weights `n ≥ 3`.

At weight `n = 3`, the only admissible indices are `[3]` and `[2, 1]`. By Euler's classic
multiple-zeta identity `multiZeta [2, 1] = multiZeta [3]` (proved from first principles via
partial fractions, telescoping harmonic sums, and Tonelli's theorem in `ℝ≥0∞`), the spanning
set `mzvSetOfWeight 3` collapses to the singleton `{multiZeta [3]}` with `1 ≤ multiZeta [3]`,
giving `Module.finrank ℚ (mzvSpanOfWeight 3) = 1 = zagierDim 3`.

* `H1`: Weight 3 (`Module.finrank ℚ (mzvSpanOfWeight 3) = zagierDim 3`), proved unconditionally.
* `H2`: The remaining open regime of weights `n ≥ 4`.
-/

namespace OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1

/-- Weight 3: `dim_ℚ Z_3 = 1 = d_3` (follows from Euler's identity `ζ(2, 1) = ζ(3)` and `ζ(3) ≠ 0`). -/
def H1 : Prop :=
  Module.finrank ℚ (ZagierMZV.mzvSpanOfWeight 3) = ZagierMZV.zagierDim 3

/-- The remaining open regime: all weights `n ≥ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    Module.finrank ℚ (ZagierMZV.mzvSpanOfWeight n) = ZagierMZV.zagierDim n

theorem main : H1 → H2 → OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · obtain rfl : n = 3 := by omega
    exact h1
  · exact h2 n hge

end OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1

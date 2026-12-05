import OMAReductions.R_oeis_a004642_R1
import Mathlib

/-!
Reduction of oeis-a004642.R1.H1: split 64 residues mod 1458 into four blocks of sixteen.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a004642_R1_H1_R1

/-- Residues 22 … 296 (mod 1458). -/
def H1 : Prop := ∀ n : ℕ, 15 < n →
  n % 1458 ∈ [22, 32, 40, 50, 86, 98, 104, 148, 190, 194, 212, 244, 248, 266, 280, 296] → 0 ∈ Nat.digits 3 (2 ^ n)

/-- Residues 364 … 728 (mod 1458). -/
def H2 : Prop := ∀ n : ℕ, 15 < n →
  n % 1458 ∈ [364, 422, 442, 458, 472, 476, 518, 550, 562, 568, 572, 584, 638, 670, 680, 728] → 0 ∈ Nat.digits 3 (2 ^ n)

/-- Residues 730 … 1120 (mod 1458). -/
def H3 : Prop := ∀ n : ℕ, 15 < n →
  n % 1458 ∈ [730, 734, 766, 838, 874, 886, 890, 962, 994, 1012, 1022, 1036, 1048, 1054, 1076, 1120] → 0 ∈ Nat.digits 3 (2 ^ n)

/-- Residues 1124 … 1444 (mod 1458). -/
def H4 : Prop := ∀ n : ℕ, 15 < n →
  n % 1458 ∈ [1124, 1156, 1162, 1184, 1214, 1238, 1268, 1324, 1336, 1360, 1372, 1376, 1394, 1414, 1430, 1444] → 0 ∈ Nat.digits 3 (2 ^ n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a004642_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 1458 = 22 ∨ n % 1458 = 32 ∨ n % 1458 = 40 ∨ n % 1458 = 50 ∨ n % 1458 = 86 ∨ n % 1458 = 98 ∨ n % 1458 = 104 ∨ n % 1458 = 148 ∨ n % 1458 = 190 ∨ n % 1458 = 194 ∨ n % 1458 = 212 ∨ n % 1458 = 244 ∨ n % 1458 = 248 ∨ n % 1458 = 266 ∨ n % 1458 = 280 ∨ n % 1458 = 296 ∨ n % 1458 = 364 ∨ n % 1458 = 422 ∨ n % 1458 = 442 ∨ n % 1458 = 458 ∨ n % 1458 = 472 ∨ n % 1458 = 476 ∨ n % 1458 = 518 ∨ n % 1458 = 550 ∨ n % 1458 = 562 ∨ n % 1458 = 568 ∨ n % 1458 = 572 ∨ n % 1458 = 584 ∨ n % 1458 = 638 ∨ n % 1458 = 670 ∨ n % 1458 = 680 ∨ n % 1458 = 728 ∨ n % 1458 = 730 ∨ n % 1458 = 734 ∨ n % 1458 = 766 ∨ n % 1458 = 838 ∨ n % 1458 = 874 ∨ n % 1458 = 886 ∨ n % 1458 = 890 ∨ n % 1458 = 962 ∨ n % 1458 = 994 ∨ n % 1458 = 1012 ∨ n % 1458 = 1022 ∨ n % 1458 = 1036 ∨ n % 1458 = 1048 ∨ n % 1458 = 1054 ∨ n % 1458 = 1076 ∨ n % 1458 = 1120 ∨ n % 1458 = 1124 ∨ n % 1458 = 1156 ∨ n % 1458 = 1162 ∨ n % 1458 = 1184 ∨ n % 1458 = 1214 ∨ n % 1458 = 1238 ∨ n % 1458 = 1268 ∨ n % 1458 = 1324 ∨ n % 1458 = 1336 ∨ n % 1458 = 1360 ∨ n % 1458 = 1372 ∨ n % 1458 = 1376 ∨ n % 1458 = 1394 ∨ n % 1458 = 1414 ∨ n % 1458 = 1430 ∨ n % 1458 = 1444 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a004642_R1_H1_R1

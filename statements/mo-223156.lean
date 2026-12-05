import Mathlib

/-!
# Mixed sums of three k-th powers
For k >= 2 let S_k = { +-x^k +-y^k +-z^k : x, y, z integers } with independent signs. The
question notes S_2 = Z via 2m = (m+1)^2 - m^2 - 1 and 2m+1 = (m+3)^2 - (m+2)^2 - 4, and lists
congruence obstructions for S_3, ..., S_7 found "by congruence computation". The question's
actual ask (conjectures and computations for k > 3) is NOT formalized.

CORRECTION: some listed obstructions are false as printed, e.g. -3 = -1^4 - 1^4 - 1^4 lies in
S_4 and is congruent to 5 mod 8, so S_4 only avoids the residue 4 mod 8; and for k = 6 the
residues 6 and 7 mod 9 and 4, 5 mod 7 occur (S_6 mod 7 avoids nothing; mod 8 it avoids only 4;
mod 9 it avoids exactly 4 and 5). This file formalizes: S_2 = Z (the two identities of the
question), and for the congruence obstructions the correct versions: k=3 mod 9 avoids 4,5;
k=4 mod 8 avoids 4; k=5 mod 11 avoids 4,5,6,7; k=6 mod 9 avoids 4,5; k=6 mod 13 avoids
4..9; k=7 mod 29 avoids 8,9,20,21; k=7 mod 43 avoids 10,16,17,26,27,33; k=7 mod 49 avoids
4,9,15,22,23,24,25,26,27,34,40,45 (all as printed in the question where it is correct).

Source: https://mathoverflow.net/questions/223156

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_223156

/-- `S k = {±x^k ± y^k ± z^k}` with independent signs. -/
def S (k : ℕ) : Set ℤ :=
  {n | ∃ x y z a b c : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧
    n = a * x ^ k + b * y ^ k + c * z ^ k}

/-- Every element of `S k` has residue mod `M` outside the list `bad`. -/
def Avoids (k M : ℕ) (bad : List ℤ) : Prop := ∀ n ∈ S k, n % (M : ℤ) ∉ bad

theorem main : S 2 = Set.univ ∧ Avoids 3 9 [4, 5] ∧ Avoids 4 8 [4] ∧ Avoids 5 11 [4, 5, 6, 7] ∧
    Avoids 6 9 [4, 5] ∧ Avoids 6 13 [4, 5, 6, 7, 8, 9] ∧ Avoids 7 29 [8, 9, 20, 21] ∧
    Avoids 7 43 [10, 16, 17, 26, 27, 33] ∧
    Avoids 7 49 [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45] := by sorry

end OMA.S_mo_223156

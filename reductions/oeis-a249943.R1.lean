import OMAStatements.S_oeis_a249943

/-!
# A249943 split into positivity (the Yellowstone permutation theorem) and the 43/19 bound

`b n > 0` for every `n ≥ 1` says exactly that every positive integer occurs in A098550: the set
defining `b n` is then nonempty, and `0` is not in it since `1` must occur at an index `j ≥ 1`.
This is Theorem 1 of Applegate, Havermann, Selcoe, Shevelev, Sloane, Zumkeller, The Yellowstone
Permutation, J. Integer Seq. 18 (2015) (H1, proved in the accompanying step). H2, the open
remainder, is the conjectured bound `19 b(n) ≤ 43 n`.
-/
namespace OMA.R_oeis_a249943_R1
open OMA.S_oeis_a249943

/-- Proved part: every term of A249943 is positive (A098550 hits every positive integer). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 0 < b n

/-- Open part: the conjectured growth bound `b(n) / n ≤ 43 / 19`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 19 * b n ≤ 43 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249943.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a249943_R1


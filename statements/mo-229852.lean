import Mathlib

/-!
# Range size for a one-row sign matrix
The question asks for the size of {Mx : x ∈ {-1,1}ⁿ}. For the 1 by 4
matrix whose entries are all 1, this range has five elements. Boolean
inputs encode the signs -1 and 1.

Source: https://mathoverflow.net/questions/229852
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_229852

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem main : (Finset.univ.image fun x : Fin 4 → Bool =>
    ∑ i : Fin 4, sign (x i)).card = 5 := by sorry

end OMA.S_mo_229852
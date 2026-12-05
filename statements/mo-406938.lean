import Mathlib

/-!
# Does a^b + b^c + c^a = d^e have solutions in ℕ?

Source: https://mathoverflow.net/questions/406938
Credit: @jarrettbranch

The question (title and body): *Does the equation a^b+b^c+c^a=d^e have solutions in ℕ? Here
a,b,c,d,e are distinct and all greater than 1.*

Conventions:
* `main` states existence of a solution in pairwise distinct natural numbers greater than 1. A
  disproof (the negation) would show that there is none.
-/

namespace OMA.S_mo_406938

/-- The question of mo-406938, stated as existence: some pairwise distinct `a, b, c, d, e > 1` satisfy
`a^b + b^c + c^a = d^e`. -/
theorem main : ∃ a b c d e : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d ∧ 1 < e ∧
    [a, b, c, d, e].Nodup ∧ a ^ b + b ^ c + c ^ a = d ^ e := by
  sorry

end OMA.S_mo_406938

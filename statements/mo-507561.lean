import Mathlib

/-!
# Solutions for the diophantine chain a^8+b^8+c^4=d^4+e^8+f^8=g^8+h^8+j^4

Source: https://mathoverflow.net/questions/507561
Credit: @zarnab222-dev

The source asks for a second nontrivial solution of the chain A^8+B^8+C^4 = D^4+E^8+F^8 = G^8+H^8+J^4
and asserts, as the example found by computer search, that
187^8+755^8+604994^4 = 485^8+659^8+669506^4 = 767^8+1^8+588290^4.
It also asserts the example 1937^8+1118^8+2502045^4 = 1846^8+455^8+3200691^4 of the two-term equation.
This states both asserted equalities, in the natural numbers, exactly as written in the source.
-/

namespace OMA.S_mo_507561

theorem main : (187 ^ 8 + 755 ^ 8 + 604994 ^ 4 = 485 ^ 8 + 659 ^ 8 + 669506 ^ 4 ∧
      485 ^ 8 + 659 ^ 8 + 669506 ^ 4 = 767 ^ 8 + 1 ^ 8 + 588290 ^ 4) ∧
    1937 ^ 8 + 1118 ^ 8 + 2502045 ^ 4 = 1846 ^ 8 + 455 ^ 8 + 3200691 ^ 4 := by
  sorry

end OMA.S_mo_507561

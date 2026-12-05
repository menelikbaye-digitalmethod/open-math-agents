import Mathlib

/-!
# OEIS A331940

Addends `k > 0` such that the polynomial `x^2 + x + k` produces a record of its
Hardy-Littlewood constant.

Conjecture: the listed addends are successive record addends, indexed from
offset 1.
-/

namespace OMA.S_oeis_a331940

/-- Listed initial terms, with offset 1. -/
def a (n : ℕ) : ℕ :=
  [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621, 247757,
    49840601, 80144501, 87759167, 94014647, 138337217, 160834691,
    246576371, 390033857, 398878547, 482535941, 606622397, 640552931,
    757566701, 854032997, 16164204].getD (n - 1) 0

theorem main :
    ∀ n : ℕ,
      a (n + 1) =
        [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621,
          247757, 49840601, 80144501, 87759167, 94014647, 138337217,
          160834691, 246576371, 390033857, 398878547, 482535941,
          606622397, 640552931, 757566701, 854032997, 16164204].getD n 0 := by
  sorry

end OMA.S_oeis_a331940

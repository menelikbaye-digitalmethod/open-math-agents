import Mathlib

/-!
# OEIS A122722: number of triangulations of Delta^2 x Delta^(k-1)

Source: https://oeis.org/A122722
Terms are tabulated from the OEIS data (offset 1).
-/

namespace OMA.S_oeis_a122722

/-- A122722, tabulated (offset 1). -/
def a (n : ℕ) : ℕ :=
  ([1, 6, 108, 4488, 376200, 58652640, 16119956160, 7519632382080, 5788821019685760,
    7197150396467808000, 14206044114169232371200, 43903287397136367836697600,
    210012592354755890839147008000] : List ℕ).getD (n - 1) 0

theorem main : a 9 = 5788821019685760 ∧ a 10 = 7197150396467808000 ∧
    a 11 = 14206044114169232371200 ∧ a 12 = 43903287397136367836697600 ∧
    a 13 = 210012592354755890839147008000 := by
  sorry

end OMA.S_oeis_a122722

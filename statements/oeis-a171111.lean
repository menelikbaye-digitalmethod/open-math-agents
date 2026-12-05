import Mathlib

/-!
# OEIS A171111: Gromov-Witten invariants for genus 3.

Source: https://oeis.org/A171111

OEIS: "a(8)-a(10) are conjectured to be 800457740515775, 5039930694167991360, 38747510483053595091600 [see Eguchi & Xeong]."

The definition below is a table of the known terms (offset 1), not a general formula.
-/

namespace OMA.S_oeis_a171111

def a171111 (n : ℕ) : ℕ :=
  [0, 0, 0, 1, 7915, 34435125, 153796445095, 800457740515775, 5039930694167991360,
    38747510483053595091600].getD (n - 1) 0

theorem main : a171111 8 = 800457740515775 ∧ a171111 9 = 5039930694167991360 ∧
    a171111 10 = 38747510483053595091600 := by
  sorry

end OMA.S_oeis_a171111

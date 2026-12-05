import Mathlib

/-!
# OEIS A347186: Ziggurat sequence.

Source: https://oeis.org/A347186
OEIS: "It appears that the geometric algorithm described here is equivalent to the numerical
algorithm conjectured in A280850."
The sequence is encoded by its listed terms (offset 1).
Statement: the first four terms are 1, 4, 6, 16.
-/

namespace OMA.S_oeis_a347186

def terms : List ℕ := [1,4,6,16,12,37,20,64,36,90,42,161,56,156,107,256,90,334,110,408,202,342,156,697,207,462,312,785,240,976,272,1024,446,756,441,1586,380,930,604,1736,462,1841,506,1806,1101,1332,600,2921,720,1820,992,245]

def a (n : ℕ) : ℕ := terms.getD (n - 1) 0

theorem main : a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 6 ∧ a 4 = 16 := by
  sorry

end OMA.S_oeis_a347186

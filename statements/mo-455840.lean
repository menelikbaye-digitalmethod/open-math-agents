import Mathlib

/-!
# Recognizability/unique composition property for substitution tiling

Source: https://mathoverflow.net/questions/455840
Credit: @pankajarm

What is stated: the concrete example of the question, the substitution a → ab, b → bc, c → da,
d → cd, is recognizable. Letters a, b, c, d are 0, 1, 2, 3 in Fin 4 and `sub x` is the two-letter
image of the letter x. For every one-sided fixed point u of the substitution (the hypotheses
u (2n) = first letter of sub (u n), u (2n+1) = second letter of sub (u n) say exactly that the
substitution maps u to u), and all positions i, j: if u agrees on the windows [i, i+8) and
[j, j+8), then i and j have the same parity (so i is a cutting point between two image words
exactly when j is) and the letters u (i/2), u (j/2) whose images cover positions i and j are
equal. So the decomposition into image words is determined locally, with window length 8.
Reading choices: recognizable is taken in the sense of Host and Mosse for a fixed point u of a
substitution: there is a length L such that equality of the length-L windows of u at i and j
forces i and j to be cutting points simultaneously; for this substitution of constant length 2
the cutting points are the even positions. The one-sided window to the right is the strongest
usual form (it implies the two-sided one), and L = 8 is given explicitly. All fixed points are
covered (they start with a or with b).
Asks left out: the general question whether there is an algorithm deciding recognizability or
aperiodicity for arbitrary FLC substitution tilings, and a general method to build the unique
composition.
How it is settled: proved in the proof file, by showing that the words adad and cbcb never occur
in a fixed point and that a window of length 8 read at both parities would force one of them.
-/

namespace OMA.S_mo_455840

/-- The substitution a → ab, b → bc, c → da, d → cd with a, b, c, d = 0, 1, 2, 3. -/
def sub : Fin 4 → Fin 2 → Fin 4 := ![![0, 1], ![1, 2], ![3, 0], ![2, 3]]

theorem main : ∀ u : ℕ → Fin 4,
    (∀ n, u (2 * n) = sub (u n) 0) → (∀ n, u (2 * n + 1) = sub (u n) 1) →
    ∀ i j : ℕ, (∀ m < 8, u (i + m) = u (j + m)) →
      i % 2 = j % 2 ∧ u (i / 2) = u (j / 2) := by sorry

end OMA.S_mo_455840

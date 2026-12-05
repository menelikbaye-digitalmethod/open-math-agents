import Mathlib

/-!
# Numerical invariants of the Rito-Roulleau tower of ball quotient surfaces

Source: https://arxiv.org/abs/2510.09588, Proposition 3 (a), (b) and Corollary 4 (Carlos Rito and
Xavier Roulleau, "On a sequence of singular ball quotient surfaces on the line K²=9χ−18")

The paper builds a tower of singular ball quotients X_n by successive Z/3-covers, with minimal
resolutions X̃_n, together with smooth ball quotients S_n that triple-cover X_n. Its Proposition 2
(from Tan's theory of Galois triple covers) says that a triple cover Y ramified over 3n ordinary
cusps and 3m points of type 1/3(1,1) has χ(Y) = 3χ(X̃) − 2n − m and K_Y² = 3K_X̃² + 3m. The proof
of Proposition 3 then computes the invariants numerically: K² = χ = 2 for X̃_1, the step from X_1
to X_2 has (n, m) = (1, 1), every later step from X_n to X_(n+1) has (n, m) = (2, 0), and the
cover S_n → X_n has (n, m) = (3, 0). The result is that for n > 1 one has K² = 3^n and
χ = 3^(n−2) + 2 for X̃_n, and K² = 3^(n+1) and χ = 3^(n−1) for S_n; hence (Corollary 4) the X̃_n
lie on the line K² = 9χ − 18 and K²/χ tends to 9.

Modelling notes. The surfaces and the covers themselves are NOT formalized. Only the numerical
recursion that the paper derives from Proposition 2 is: `tripleCover n m` is the map of
Proposition 2 on pairs (K², χ), `inv n` is the pair of invariants of X̃_n obtained by iterating it
with the paper's parameters (the value at index 0 is a junk value, the tower starts at n = 1), and
`invS n` is the pair for S_n. The geometric assertions of the paper (minimality of X̃_n, the cusp
counts, S_n being smooth ball quotients) are not part of the statement. The paper's Conjecture 5
(all X̃_n are simply connected) is an open question and is not what is stated here.
-/

namespace OMA.S_arxiv_2510_09588

/-- Proposition 2 of the paper as a map on pairs (K², χ): the invariants of a Galois triple cover
ramified over 3n ordinary cusps and 3m singular points of type 1/3(1,1). -/
def tripleCover (n m : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (3 * p.1 + 3 * m, 3 * p.2 - 2 * n - m)

/-- The pair (K², χ) of the minimal resolution X̃_n, by the recursion in the proof of
Proposition 3: (2, 2) for n = 1, then one step with (n, m) = (1, 1), then steps with
(n, m) = (2, 0). The value at 0 is junk. -/
def inv : ℕ → ℤ × ℤ
  | 0 => (2, 2)
  | 1 => (2, 2)
  | 2 => tripleCover 1 1 (inv 1)
  | (n + 3) => tripleCover 2 0 (inv (n + 2))

/-- The pair (K², χ) of the smooth ball quotient S_n, a triple cover of X_n ramified over its
9 cusps, i.e. Proposition 2 with (n, m) = (3, 0). -/
def invS (n : ℕ) : ℤ × ℤ := tripleCover 3 0 (inv n)

theorem main :
    (∀ n : ℕ, 1 < n →
      (inv n).1 = 3 ^ n ∧ (inv n).2 = 3 ^ (n - 2) + 2 ∧
      (invS n).1 = 3 ^ (n + 1) ∧ (invS n).2 = 3 ^ (n - 1) ∧
      (inv n).1 = 9 * (inv n).2 - 18) ∧
    Filter.Tendsto (fun n : ℕ => ((inv n).1 : ℝ) / ((inv n).2 : ℝ)) Filter.atTop (nhds 9) := by
  sorry

end OMA.S_arxiv_2510_09588

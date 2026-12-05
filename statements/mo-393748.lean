import Mathlib

/-!
# Expected length of the longest cycle of a random permutation: small cases

For a permutation pi of {1..n}, maxcyc(pi) is the length of its longest cycle (fixed points are
cycles of length 1), and E_n = (1/n!) * sum over pi in S_n of maxcyc(pi). The question asks for
limsup E_n / n. We formalize only small cases: the exact sums n! * E_n for n = 1..5, namely
1, 3, 13, 67, 411 (so E_n = sum / n!).

Source: https://mathoverflow.net/questions/393748
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_393748

/-- Length of the longest cycle of `π` (the cycle of `x` has length `|support (cycleOf x)|`,
or 1 when `x` is a fixed point). -/
def maxcyc {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  Finset.univ.sup fun x => max 1 (π.cycleOf x).support.card

theorem main :
    ((∑ π : Equiv.Perm (Fin 1), maxcyc π : ℕ) : ℚ) / (Nat.factorial 1) = 1 / 1 ∧
    ((∑ π : Equiv.Perm (Fin 2), maxcyc π : ℕ) : ℚ) / (Nat.factorial 2) = 3 / 2 ∧
    ((∑ π : Equiv.Perm (Fin 3), maxcyc π : ℕ) : ℚ) / (Nat.factorial 3) = 13 / 6 ∧
    ((∑ π : Equiv.Perm (Fin 4), maxcyc π : ℕ) : ℚ) / (Nat.factorial 4) = 67 / 24 ∧
    ((∑ π : Equiv.Perm (Fin 5), maxcyc π : ℕ) : ℚ) / (Nat.factorial 5) = 411 / 120 := by
  sorry

end OMA.S_mo_393748

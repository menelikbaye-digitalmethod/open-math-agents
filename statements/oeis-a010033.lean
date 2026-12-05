import Mathlib

/-!
# OEIS A010033: differences in the one-sided one-lie Rényi-Ulam game

Source: https://oeis.org/A010033
`a(n)` is the maximum size of a set `M` such that one can determine a chosen element `x` with at
most `n` questions of the form "Is x in T?" for some set `T`, when the answer can be a lie once,
but only when the true answer is Yes. Offset 0, terms 1, 1, 2, 3, 6, 11, 20, 36, 66, 121, 223, ...
Conjecture (M. F. Hasler, Jun 26 2026): `a(n+1) = 2*a(n) - b(n)` with `b = o(a)`, `b(n) > 0` for
all `n >= 0` except for `b(1) = b(3) = 0`; `b(n+1) = 2*b(n) - c(n)` with `c = o(b)`.

Conventions. `M = Fin m` (the entry: the nature of the elements does not matter, and `T` may be
taken inside `M`); questions are adaptive. After some answers the questioner knows a pair
`(S₀, S₁)`: the candidates for `x` if no lie has been told, and the candidates if the one lie has
been told. Yes is never a lie, so it gives `(S₀ ∩ T, S₁ ∩ T)`. No is either true (`x ∉ T`) or, for
`x ∈ S₀ ∩ T`, the lie, so it gives `(S₀ \ T, (S₁ \ T) ∪ (S₀ ∩ T))`. `x` is determined when
`S₀ ∪ S₁` has at most one element, and `Determines n S₀ S₁` says that the questioner can force this
with at most `n` more questions whatever the answers. `a n` is the supremum of the `m` with
`Determines n univ ∅`; this set contains `0` and `1` and is bounded (each element of `M` ends at its
own leaf of the question tree, so `m ≤ 2^n`), so the supremum is the maximum. `b` and `c` are
defined by the two displayed equations, `b n = 2 a(n) - a(n+1)` and `c n = 2 b(n) - b(n+1)`, in `ℤ`;
`o` is little-o at `atTop`, over `ℝ`. Both conditions on `b` and both little-o claims are stated.
This definition reproduces `a(0), ..., a(8)` (by the equivalent recursion on `(|S₀|, |S₁|)`;
for `n ≤ 3` also by brute force over all sets `T`), and the listed terms give
`b = 1, 0, 1, 0, 1, 2, 4, 6, 11, 19, 31, ...`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a010033

open Asymptotics Filter

/-- With knowledge `(S₀, S₁)` (candidates with no lie told, candidates with the lie told), the
questioner can determine `x` with at most `n` more questions. -/
def Determines {m : ℕ} : ℕ → Finset (Fin m) → Finset (Fin m) → Prop
  | 0, S₀, S₁ => (S₀ ∪ S₁).card ≤ 1
  | n + 1, S₀, S₁ => (S₀ ∪ S₁).card ≤ 1 ∨ ∃ T : Finset (Fin m),
      Determines n (S₀ ∩ T) (S₁ ∩ T) ∧ Determines n (S₀ \ T) ((S₁ \ T) ∪ (S₀ ∩ T))

/-- A010033: the largest `m` such that `x ∈ Fin m` can be determined with at most `n` questions. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | Determines n (Finset.univ : Finset (Fin m)) ∅}

/-- `b`, defined by `a(n+1) = 2 a(n) - b(n)`. -/
noncomputable def b (n : ℕ) : ℤ := 2 * (a n : ℤ) - (a (n + 1) : ℤ)

/-- `c`, defined by `b(n+1) = 2 b(n) - c(n)`. -/
noncomputable def c (n : ℕ) : ℤ := 2 * b n - b (n + 1)

theorem main :
    (fun n => (b n : ℝ)) =o[atTop] (fun n => (a n : ℝ)) ∧
      (∀ n : ℕ, n ≠ 1 → n ≠ 3 → 0 < b n) ∧ b 1 = 0 ∧ b 3 = 0 ∧
      (fun n => (c n : ℝ)) =o[atTop] (fun n => (b n : ℝ)) := by
  sorry

end OMA.S_oeis_a010033

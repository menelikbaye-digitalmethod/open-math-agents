import Mathlib

/-!
# OEIS A338089: cyclic Tower of Hanoi with 4 pegs, final peg three steps away

Source: https://oeis.org/A338089
Credit: Sudharsan Rajendiran

A338089(n) (offset 1) is the minimal number of moves for the cyclic variant of the Tower of Hanoi
with 4 pegs and `n` disks, with the final peg three steps away. Pontus von Brömssen conjectured
(Oct 2020) that `a(n) = a(n-1) + a(n-2) + a(n-3) - 2 a(n-5)` for `n > 9`. Bill McEachen (Aug 2025)
gave, via this conjecture (closed form by Amiram Eldar), `a(n) ~ k r^n` with
`k = (725 + (310451786 - 3203949 sqrt(87))^(1/3) + (310451786 + 3203949 sqrt(87))^(1/3))/348` and
`r` the real root of `x^3 - x^2 - 2` (A289265). We state both, as a conjunction: the recurrence
(over `ℤ`) for every `n > 9`, and the asymptotic equivalence over `ℝ` for any real root `r` of
`x^3 - x^2 - 2` (it has only one real root). Both cube-root arguments are positive.

Conventions: pegs are `Fin 4` in cyclic order (North = 0, East = 1, South = 2, West = 3) and disks are
`Fin n`, a smaller index meaning a smaller disk; a position is `s : Fin n → Fin 4`. In the cyclic
variant a move takes the top disk of a peg to the next peg in the cyclic order (`p ↦ p + 1` in
`Fin 4`, matching the example in the entry); disk `d` can move iff no smaller disk lies on its peg
or on the target peg. All disks start on peg 0 and must end on peg 3, three steps away.
-/

namespace OMA.S_oeis_a338089

/-- One legal move of the cyclic 4-peg Tower of Hanoi with `n` disks. -/
def Step {n : ℕ} (s t : Fin n → Fin 4) : Prop :=
  ∃ d : Fin n, (∀ e : Fin n, e < d → s e ≠ s d ∧ s e ≠ s d + 1) ∧
    t = Function.update s d (s d + 1)

/-- `t` is reachable from `s` in exactly `k` legal moves. -/
def Reach {n : ℕ} : ℕ → (Fin n → Fin 4) → (Fin n → Fin 4) → Prop
  | 0, s, t => s = t
  | k + 1, s, t => ∃ u, Step s u ∧ Reach k u t

/-- A338089(n): the minimal number of moves taking all `n` disks from peg 0 to peg 3. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | Reach k (fun _ : Fin n => (0 : Fin 4)) (fun _ => 3)}

/-- The constant `k` of the conjectured asymptotic formula. -/
noncomputable def kConst : ℝ :=
  (725 + (310451786 - 3203949 * Real.sqrt 87) ^ ((1 : ℝ) / 3) +
    (310451786 + 3203949 * Real.sqrt 87) ^ ((1 : ℝ) / 3)) / 348

theorem main :
    (∀ n : ℕ, 9 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) + a (n - 3) - 2 * a (n - 5)) ∧
    (∀ r : ℝ, r ^ 3 - r ^ 2 - 2 = 0 →
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => kConst * r ^ n)) := by
  sorry

end OMA.S_oeis_a338089

import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1
import Mathlib.Tactic

/-!
Second reduction of the three-times-a-power step
`Erdos1160.erdos_1160.R1.H2.R1.H1`:
`g (3 * 2^(m-2)) <= g (2^m)` for every `m >= 4`.

The step is factored through the previous power of two:

* `H1`: `g (3 * 2^(m-2)) <= g (2^(m-1))` for `m >= 7` (one dyadic step absorbs
  the odd cofactor `3` once the order is large);
* `H2`: `g (2^(m-1)) <= g (2^m)` (Lovász monotonicity along powers of two,
  available in the parent module as `g_le_g_two_mul`);
* `H3`: the three remaining cases `m = 4, 5, 6`, where the target is true with
  a wide margin (OEIS A000001: `g 12 = 5 <= 14 = g 16`, `g 24 = 15 <= 51 = g 32`,
  `g 48 = 52 <= 267 = g 64`).

Correction (2026-11-30): the first version of this file used the comparison
`H1` for *all* `m >= 4`.  That statement is false at `m = 5`
(`g 24 = 15 > 14 = g 16`) and at `m = 6` (`g 48 = 52 > 51 = g 32`), so it could
never be proved.  The threshold `m >= 7` is the first one that survives the
numerical check (`g 96 = 231 <= 267 = g 64`), and the three small cases are now
an explicit finite hypothesis.
-/

open Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1

/-- The odd cofactor costs less than one dyadic step, from `m = 7` on. -/
def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → g (3 * 2 ^ (m - 2)) ≤ g (2 ^ (m - 1))

/-- The counting function does not decrease along powers of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → g (2 ^ (m - 1)) ≤ g (2 ^ m)

/-- The three small cases, where the target itself is checked. -/
def H3 : Prop :=
  g 12 ≤ g 16 ∧ g 24 ≤ g 32 ∧ g 48 ≤ g 64

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_R1_H2_R1.H1 := by
  intro h1 h2 h3 m hm
  rcases Nat.lt_or_ge m 7 with hlt | hge
  · have hm' : m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases hm' with rfl | rfl | rfl
    · simpa using h3.1
    · simpa using h3.2.1
    · simpa using h3.2.2
  · exact (h1 m hge).trans (h2 m (by omega))

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1

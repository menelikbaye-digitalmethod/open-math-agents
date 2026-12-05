import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-!
# A semi-sparse vertex in a square grid

Source: https://mathoverflow.net/questions/278548

The grid is the finite planar r by r grid. The Manhattan distance below
is its nearest-neighbor graph distance. Balls and annuli are intersected
with the finite grid, including at the boundary. The annulus has outer
radius i and inner radius i/2, with the inner boundary removed.

Dyadic scales are exactly i=2^k with k>=1 and 2^k<=r, equivalent to the
source's logarithmic upper bound on k. The integer budget
100000*red.card<=r is equivalent to at most r/10^5 red vertices.
-/

namespace OMA.S_mo_278548

abbrev Grid (r : ℕ) := Fin r × Fin r

def gridDistance {r : ℕ} (u v : Grid r) : ℕ :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val

def annularRedCount {r : ℕ} (red : Finset (Grid r)) (v : Grid r) (i : ℕ) : ℕ :=
  (red.filter fun u => i / 2 < gridDistance v u ∧ gridDistance v u ≤ i).card

theorem main :
    ∀ r : ℕ, 0 < r → ∀ red : Finset (Grid r), 100000 * red.card ≤ r →
      ∃ v : Grid r, ∀ k : ℕ, 1 ≤ k → 2 ^ k ≤ r →
        annularRedCount red v (2 ^ k) ≤ 2 ^ k := by
  sorry

end OMA.S_mo_278548

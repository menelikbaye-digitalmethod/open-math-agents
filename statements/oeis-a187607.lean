import Mathlib

/-!
# Three-square asymmetric quasi-bishop tours on a square board

Source: https://oeis.org/A187607. Submitted by @VestigeClub.

The example labels three visited squares 1, 2 and 3, so the path has two
moves. Board coordinates start at zero and increase to the right and
downward. A move has two independently chosen coordinate displacements,
each minus one or plus two. Fixing the ordered moves u and v puts the
three relative square positions at 0, u and u+v. They are all distinct
precisely when u, v and u+v are nonzero.

In a single coordinate with displacements d and e, an integer starting
position t puts all three visits inside 0 through n-1 exactly when
t is at least the negative of the lowest relative position and at most
n-1 minus the highest one. The two coordinates can be chosen independently.
Summing the numbers of starting squares over the ordered move pairs thus
counts each labeled tour once. The empty board supplies the zero constant
coefficient for the sequence with offset one.
-/

namespace OMA.S_oeis_a187607

def moves : List (ℤ × ℤ) := [(-1,-1),(-1,2),(2,-1),(2,2)]

noncomputable def starts (n : ℕ) (d e : ℤ) : Finset ℤ :=
  Finset.Icc (-min 0 (min d (d+e))) ((n : ℤ)-1-max 0 (max d (d+e)))

noncomputable def placements (n : ℕ) (u v : ℤ × ℤ) : ℕ :=
  if u = 0 ∨ v = 0 ∨ u+v = 0 then 0 else
    (starts n u.1 v.1).card * (starts n u.2 v.2).card

noncomputable def a (n : ℕ) : ℕ :=
  (moves.map (fun u => (moves.map (placements n u)).sum)).sum

theorem main :
    (∀ n : ℕ, 3 < n → (a n : ℚ) = 16*(n:ℚ)^2-80*n+100) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℚ)) * (1-X)^3 =
       X^3 * (9+9*X+19*X^2-5*X^3)) ∧
    (∀ n : ℕ, 6 < n → (a n : ℚ) = 3*a (n-1)-3*a (n-2)+a (n-3)) := by
  sorry

end OMA.S_oeis_a187607

import Mathlib

/-!
# OEIS A369778: limit of a(n)/A001035(n) is 2

Source: https://oeis.org/A369778

Credit: @max-otc

Conjecture: lim_{n->oo} a(n)/A001035(n) = 2, where a(n) is the number of transitive relations R on [n]
such that every pair (x,y) in R has x,y both in E or both outside E, where E = {x | R x x}
(the domain of R ∩ R⁻¹, which equals the set of reflexive points for a transitive R).
A001035(n) is the number of strict partial orders on n labeled points.
Conventions: offset 0, relations on Fin n encoded as Fin n → Fin n → Bool, the limit is taken in ℝ.
-/

namespace OMA.S_oeis_a369778

/-- A369778: transitive relations on Fin n such that each related pair has both ends reflexive
or both ends non-reflexive (equivalently, the number of inequivalent transitive relations). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin n → Fin n → Bool =>
    (∀ x y z, r x y = true → r y z = true → r x z = true) ∧
    (∀ x y, r x y = true → (r x x = true ↔ r y y = true))).card

/-- A001035: number of strict partial orders (irreflexive transitive relations) on Fin n. -/
def b (n : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin n → Fin n → Bool =>
    (∀ x, r x x = false) ∧
    (∀ x y z, r x y = true → r y z = true → r x z = true)).card

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a369778

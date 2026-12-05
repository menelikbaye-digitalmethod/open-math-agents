import Mathlib

/-!
# An old question on well-ordered sets of curves

Source: https://mathoverflow.net/questions/509327
Credit: @pankajarm

What is stated:
For every ordinal alpha < omega_2, there exists a set U of curves (uniform
subsets of R x R) that is linearly ordered by having nested X-projections and
being strictly above or below on the intersection of X-projections, and such
that this ordering on U is a well-ordering of order type alpha.

Reading choices:
- A curve (uniform set) C in R x R is formalized as a subset of R x R containing
  at most one point (x, y) for each x in R.
- Being fully below on the intersection of X-projections is formalized as
  CurveLt C C': the intersection of the X-projections is nonempty and y < y'
  whenever (x, y) in C and (x, y') in C'. Requiring nonempty intersection rules
  out vacuous comparability and ensures CurveLt defines a genuine strict linear
  order on U.
- Ordered similar to alpha is formalized as IsWellOrder on U under CurveLt
  with Ordinal.type equal to alpha, where omega_2 = (Cardinal.aleph 2).ord.
- Curves are arbitrary uniform subsets of R x R as stated in the Novikov-Luzin
  problem (without restricting to Borel curves).

Asks left out:
None; the single question of Novikov and Luzin (1934) is stated in full.

How it is settled:
Proved affirmatively in ZFC: since card(alpha) <= aleph_1, we inject alpha into
omega_1, write alpha as an increasing omega_1-union of countable subsets A_gamma,
embed each A_gamma strictly monotonically into R, and place the gamma-th slice
above a distinct real x_gamma.
-/

namespace OMA.S_mo_509327

/-- A uniform subset (curve) in R x R: each x-coordinate has at most one y-coordinate. -/
def IsCurve (C : Set (ℝ × ℝ)) : Prop :=
  ∀ x y₁ y₂, (x, y₁) ∈ C → (x, y₂) ∈ C → y₁ = y₂

/-- C is strictly below C' on the (nonempty) intersection of their X-projections. -/
def CurveLt (C C' : Set (ℝ × ℝ)) : Prop :=
  (Prod.fst '' C ∩ Prod.fst '' C').Nonempty ∧
    ∀ x y y', (x, y) ∈ C → (x, y') ∈ C' → y < y'

theorem main :
    ∀ α : Ordinal.{0}, α < (Cardinal.aleph.{0} 2).ord →
      ∃ U : Set (Set (ℝ × ℝ)),
        (∀ C ∈ U, IsCurve C) ∧
        (∀ C ∈ U, ∀ C' ∈ U, Prod.fst '' C ⊆ Prod.fst '' C' ∨ Prod.fst '' C' ⊆ Prod.fst '' C) ∧
        (∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → CurveLt C C' ∨ CurveLt C' C) ∧
        ∃ hwo : IsWellOrder U (fun C C' => CurveLt C.1 C'.1),
          @Ordinal.type U (fun C C' => CurveLt C.1 C'.1) hwo = α := by
  sorry

end OMA.S_mo_509327

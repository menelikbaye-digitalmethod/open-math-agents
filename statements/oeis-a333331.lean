import Mathlib

/-!
# OEIS A333331: integer points in the convex hull of parking functions

Source: https://oeis.org/A333331
Credit: Sudharsan Rajendiran

A333331(n) (offset 1) is the number of integer points in the convex hull in `ℝ^n` of the parking
functions of length `n`. Two conjectures are recorded in the entry:
* Gus Wiseman (Mar 2024): a(n) is the number of loop-graphs (graphs with loops allowed) on `n`
  labeled vertices with `n` edges such that one can choose a different vertex from each edge
  (choosable loop-graphs).
* Andrew Howroyd (Jan 2024): the e.g.f. is `exp(-log(1 - T)/2 + T/2 - T^2/4)`, where
  `T = -LambertW(-x)` is the e.g.f. of A000169 (the tree function, `T = x exp(T)`).
We state both, for all `n ≥ 1`, as a conjunction.

Conventions: a parking function of length `n` is `f : Fin n → ℕ` with all values `≥ 1` and, for
each `1 ≤ j ≤ n`, at least `j` indices `i` with `f i ≤ j` (equivalently its increasing rearrangement
`b` satisfies `b_i ≤ i`). A loop-graph is a finite set `E` of unordered pairs `Sym2 (Fin n)`
(diagonal pairs are loops); choosable means there is a choice `c e ∈ e` injective on `E`.
For the e.g.f. we take `T` as any series with `T(0) = 0` and `T = X * exp(T)` (unique), and `E`
as any series with `E(0) = 1` and `E^2 (1 - T) = exp(T - T^2/2)`; squaring the conjectured e.g.f.
gives this equation and the condition `E(0) = 1` fixes the square root, so `E` is unique and equals
the conjectured e.g.f.
-/

namespace OMA.S_oeis_a333331

/-- `f` is a parking function of length `n`. -/
def IsParking (n : ℕ) (f : Fin n → ℕ) : Prop :=
  (∀ i, 1 ≤ f i) ∧ ∀ j, 1 ≤ j → j ≤ n → j ≤ (Finset.univ.filter fun i => f i ≤ j).card

/-- A333331(n): integer points of the convex hull of the parking functions of length `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | (fun i => (x i : ℝ)) ∈
    convexHull ℝ {y : Fin n → ℝ | ∃ f, IsParking n f ∧ y = fun i => (f i : ℝ)}}

/-- The number of choosable loop-graphs on `n` labeled vertices with `n` edges. -/
noncomputable def choosable (n : ℕ) : ℕ :=
  Set.ncard {E : Finset (Sym2 (Fin n)) | E.card = n ∧
    ∃ c : Sym2 (Fin n) → Fin n, (∀ e ∈ E, c e ∈ e) ∧ Set.InjOn c (E : Set (Sym2 (Fin n)))}

open PowerSeries in
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = choosable n) ∧
      ∀ T E : PowerSeries ℚ, constantCoeff T = 0 → T = X * PowerSeries.subst T (exp ℚ) →
        constantCoeff E = 1 →
        E ^ 2 * (1 - T) = PowerSeries.subst (T - PowerSeries.C (1 / 2 : ℚ) * T ^ 2) (exp ℚ) →
        ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (Nat.factorial n : ℚ) * coeff n E := by
  sorry

end OMA.S_oeis_a333331

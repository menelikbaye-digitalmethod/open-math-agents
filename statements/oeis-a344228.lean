import Mathlib

/-!
# A344228: a(n) = binomial(2*n,n)*(2*n+1)/2+n*binomial(2*n-2,n)+(n-1)*binomial(2*n-2,n+1).

Source: https://oeis.org/A344228

Conjecture (F. Chapoton, OEIS A344228): a(n) is the number of linear intervals in the
Cambrian lattices of type B_n. An interval is linear if it is isomorphic to a total order.
See also C. Cheneviere, Enumerative study of intervals in lattices of Tamari type, PhD thesis
(HAL tel-04255439, 2024), Conjecture 7.3.7 (formula for F(B_n; 1)) together with
Conjecture 7.3.3 (the count does not depend on the Coxeter element).

Formalization choices.

* The Coxeter group of type B_n is Mathlib's `(CoxeterMatrix.B n).Group` with its standard
  Coxeter system and length function `ℓ`.
* A Coxeter element `c` is given by a word `ω` that lists every simple generator exactly once
  (`ω.Nodup`, `ω.length = n`). The source says the Cambrian lattices (plural) and the cited
  thesis checks every standard Coxeter element, so the statement is quantified over all `ω`.
* The Cambrian lattice Camb(W, c) of N. Reading is the set of c-sortable elements with the
  order induced from the right weak order (it is a sublattice of the weak order). The right
  weak order is `u ≤ w ↔ ℓ u + ℓ (u⁻¹ * w) = ℓ w`.
* An element `w` is c-sortable when it has a reduced word of the form
  `c_{K₁} c_{K₂} ... c_{Kₚ}` with `K₁ ⊇ K₂ ⊇ ... ⊇ Kₚ`, where `c_K` is the subword of `ω`
  made of the letters in `K`. (Reading defines this through the c-sorting word, the leftmost
  reduced subword of c^∞. A Python check over every Coxeter element of B_1, ..., B_4 showed
  that the two definitions give the same sets, of sizes binomial(2n, n) = 2, 6, 20, 70.)
* An interval `[x, y]` (with `x ≤ y`, both c-sortable) is linear when any two c-sortable
  elements of it are comparable. Trivial intervals `x = y` count, as in the thesis, whose
  B_7 length distribution (3432, 12012, ..., 6) sums to a(7) = 34254.

Evidence: a Python port of these definitions gives 3, 17, 84, 393 linear intervals for
n = 1, 2, 3, 4, for every Coxeter element, matching a(1..4).

The value binomial(2n, n) * (2n + 1) / 2 is an exact division for n ≥ 1, since
binomial(2n, n) is even.
-/

namespace OMA.S_oeis_a344228

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (ω : List (Fin n)), ω.Nodup → ω.length = n →
    let cs := (CoxeterMatrix.B n).toCoxeterSystem
    let weakLE : (CoxeterMatrix.B n).Group → (CoxeterMatrix.B n).Group → Prop :=
      fun u w => cs.length u + cs.length (u⁻¹ * w) = cs.length w
    let sortable : (CoxeterMatrix.B n).Group → Prop := fun w =>
      ∃ K : List (Finset (Fin n)), K.Pairwise (fun A B => B ⊆ A) ∧
        cs.IsReduced (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) ∧
        cs.wordProd (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) = w
    {p : (CoxeterMatrix.B n).Group × (CoxeterMatrix.B n).Group |
        sortable p.1 ∧ sortable p.2 ∧ weakLE p.1 p.2 ∧
        ∀ z₁ z₂, sortable z₁ → sortable z₂ → weakLE p.1 z₁ → weakLE z₁ p.2 →
          weakLE p.1 z₂ → weakLE z₂ p.2 → weakLE z₁ z₂ ∨ weakLE z₂ z₁}.ncard =
      Nat.choose (2 * n) n * (2 * n + 1) / 2 + n * Nat.choose (2 * n - 2) n +
        (n - 1) * Nat.choose (2 * n - 2) (n + 1) := by
  sorry

end OMA.S_oeis_a344228

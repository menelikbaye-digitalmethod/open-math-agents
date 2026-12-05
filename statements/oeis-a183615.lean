import Mathlib

/-!
# A183615: 1/120 the number of (n+1) X 3 0..4 arrays with every 2 X 2 subblock containing four distinct values.

Source: https://oeis.org/A183615

The conjectures listed in the entry, all stated below as one conjunction:
* Empirical (R. H. Hardin): a(n) = 12*a(n-1) - 24*a(n-2), stated for n >= 3.
* Conjecture (Sergei N. Gladkovskii, Jul 21 2013): G.f.: 1/(x*(3 - G(0))) - 1/x, where
  G(k) = 1 + 2^k/(1 - 2*x/(2*x + 2^k*1/G(k+1))) (continued fraction).

Conventions:
* An (n+1) X 3 array is the list of its n + 1 rows from top to bottom; a row is a function
  `Fin 3 → Fin 5` giving its entries from left to right, each in `0..4`.
* Every 2 X 2 subblock contains four distinct values: for any two consecutive rows `r`, `s` and
  any two consecutive columns `j`, `j+1`, the map `(r j, r (j+1), s j, s (j+1))` is injective.
* `a n` is the number of such arrays divided by 120 (natural-number division, as in the name;
  the count is a multiple of 120 because permuting the five values maps solutions to solutions).
* The continued fraction is read in `ℚ⟦X⟧` with the field inverse `⁻¹` of power series. Every
  tail `G k` is required to have a nonzero constant term, so each inverse in the defining equation
  is a genuine inverse; the family of tails is stated to exist and to be unique.
* The expression `1/(x*(3 - G(0))) - 1/x` equals `(1 - (3 - G(0)))/(x*(3 - G(0)))`; since
  `3 - G(0)` has constant term 1 (checked below by the series), it is written with denominators
  cleared: `F * (X * (3 - G 0)) = G 0 - 2`, where `F` is the series of the sequence. Expanding the
  continued fraction gives `6 + 56 x + 528 x^2 + ...`, i.e. `F = Sum_{n>=0} a(n+1) x^n`: the
  formula is the g.f. shifted down by one power of `x` (offset 1), and it is stated that way.

Checked numerically (exact rationals): brute force over all arrays for n = 1..4 gives
720, 6720, 63360, 599040, i.e. 6, 56, 528, 4992 after dividing by 120; a transfer-matrix count
matches all 18 terms of the DATA; the recurrence holds on the DATA from n = 3; the continued
fraction truncated at depth 30 and 60 expands to the same 13 leading terms 6, 56, 528, ...
-/

namespace OMA.S_oeis_a183615

open PowerSeries

/-- Two consecutive rows: every 2 X 2 subblock they form has four distinct entries. -/
def Compatible (r s : Fin 3 → Fin 5) : Prop :=
  ∀ j : Fin 2, Function.Injective ![r j.castSucc, r j.succ, s j.castSucc, s j.succ]

/-- The conditions on an array, given as the list of its rows from top to bottom. -/
def IsSolution (l : List (Fin 3 → Fin 5)) : Prop :=
  l.IsChain Compatible

/-- A183615(n): the number of such (n+1) X 3 arrays, divided by 120. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {l : List (Fin 3 → Fin 5) // l.length = n + 1 ∧ IsSolution l} / 120

/-- The tails `G k` of the continued fraction
`G(k) = 1 + 2^k/(1 - 2*x/(2*x + 2^k*1/G(k+1)))`. -/
def TailFamily (G : ℕ → ℚ⟦X⟧) : Prop :=
  ∀ k : ℕ, constantCoeff (G k) ≠ 0 ∧
    G k = 1 + C ((2 : ℚ) ^ k) *
      (1 - 2 * X * (2 * X + C ((2 : ℚ) ^ k) * (G (k + 1))⁻¹)⁻¹)⁻¹

theorem main :
    (∀ n ≥ 3, (a n : ℤ) = 12 * a (n - 1) - 24 * a (n - 2)) ∧
    ∃ G : ℕ → ℚ⟦X⟧, TailFamily G ∧ (∀ R, TailFamily R → R = G) ∧
      PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (X * (3 - G 0)) = G 0 - 2 := by
  sorry

end OMA.S_oeis_a183615

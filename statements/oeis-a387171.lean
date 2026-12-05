import Mathlib

namespace OMA.S_oeis_a387171

/-- Canonical unordered dimensions `(min w h, max w h)` of an integer-sided rectangle. -/
def normRect (w h : ℕ) : ℕ × ℕ := (min w h, max w h)

/-- A placed axis-aligned integer-sided rectangle `[x, x + w) × [y, y + h)`. -/
structure PlacedRect where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ

/-- A 4-element set `S` of canonical integer-sided rectangles fills an `n × n` square if
there exist 4 axis-aligned placed rectangles inside `[0, n) × [0, n)` whose canonical shapes
form `S` and which partition every unit square `(u, v) ∈ [0, n) × [0, n)`. -/
def CanFillSquare (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ p : Fin 4 → PlacedRect,
    (∀ i, 1 ≤ (p i).w ∧ 1 ≤ (p i).h ∧ (p i).x + (p i).w ≤ n ∧ (p i).y + (p i).h ≤ n) ∧
    Finset.univ.image (fun i => normRect (p i).w (p i).h) = S ∧
    ∀ u < n, ∀ v < n,
      ∃! i : Fin 4, (p i).x ≤ u ∧ u < (p i).x + (p i).w ∧ (p i).y ≤ v ∧ v < (p i).y + (p i).h

/-- OEIS A387171: number of 4-element sets of distinct integer-sided rectangles that fill
an `n × n` square. -/
noncomputable def a387171 (n : ℕ) : ℕ :=
  letI := Classical.decPred (CanFillSquare n)
  (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).powersetCard 4).filter
    (fun S => (∀ r ∈ S, r.1 ≤ r.2) ∧ CanFillSquare n S)).card

/-- OEIS A387171 (Vaclav Kotesovec, Aug 22 2025):
All five conjectured characterizations of `a387171`:
(1) Closed-form quasi-polynomial for all `n ≥ 1`;
(2) Order-13 linear recurrence for all `n ≥ 14`;
(3) Rational generating function;
(4) The `a(6*n + 3)` relation for all `n ≥ 1`;
(5) Asymptotic `a(n) ~ 85 * n^3 / 144`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      144 * (a387171 n : ℤ) =
        -720 + 1421 * (n : ℤ) - 840 * (n : ℤ) ^ 2 + 139 * (n : ℤ) ^ 3
        - 36 * ((n / 4 : ℕ) : ℤ)
        + (-144 + 96 * (n : ℤ)) * ((n / 3 : ℕ) : ℤ)
        + (-486 + 522 * (n : ℤ) - 108 * (n : ℤ) ^ 2) * ((n / 2 : ℕ) : ℤ)
        - 36 * (((n + 1) / 4 : ℕ) : ℤ)
        + (-96 + 48 * (n : ℤ)) * (((n + 1) / 3 : ℕ) : ℤ)) ∧
    (∀ n : ℕ, 14 ≤ n →
      (a387171 n : ℤ) =
        -(a387171 (n - 1) : ℤ) + (a387171 (n - 2) : ℤ) + 3 * (a387171 (n - 3) : ℤ)
        + 3 * (a387171 (n - 4) : ℤ) - (a387171 (n - 5) : ℤ) - 4 * (a387171 (n - 6) : ℤ)
        - 4 * (a387171 (n - 7) : ℤ) - (a387171 (n - 8) : ℤ) + 3 * (a387171 (n - 9) : ℤ)
        + 3 * (a387171 (n - 10) : ℤ) + (a387171 (n - 11) : ℤ) - (a387171 (n - 12) : ℤ)
        - (a387171 (n - 13) : ℤ)) ∧
    (((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2 : PowerSeries ℤ) *
        PowerSeries.mk (fun n => (a387171 n : ℤ)) =
      PowerSeries.X ^ 4 *
        (3 + 18 * PowerSeries.X + 47 * PowerSeries.X ^ 2 + 86 * PowerSeries.X ^ 3
          + 105 * PowerSeries.X ^ 4 + 107 * PowerSeries.X ^ 5 + 77 * PowerSeries.X ^ 6
          + 45 * PowerSeries.X ^ 7 + 17 * PowerSeries.X ^ 8 + 5 * PowerSeries.X ^ 9)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (a387171 (6 * n + 3) : ℤ) =
        (a387171 (6 * n - 3) : ℤ) - 3 * (a387171 (6 * n - 1) : ℤ)
        + 3 * (a387171 (6 * n + 1) : ℤ) + 30) ∧
    Filter.Tendsto
      (fun n : ℕ => (a387171 n : ℝ) / (85 * (n : ℝ) ^ 3 / 144))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a387171

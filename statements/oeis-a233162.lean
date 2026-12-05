import Mathlib

/-!
# OEIS A233162: Recurrence, generating function, and closed form for n X 1 0..7 arrays with no clashing color pairs

Source: https://oeis.org/A233162 (OEIS Foundation, CC BY-SA 4.0).
Credit: @VestigeClub

Entry A233162 (R. H. Hardin, Dec 05 2013), offset 1:
Number of n X 1 0..7 arrays with no element x(i,j) adjacent to itself or value 7-x(i,j)
horizontally, diagonally, antidiagonally or vertically, top left element zero, and 1 appearing
before 2 3 4 5 and 6, 2 appearing before 3 4 and 5, and 3 appearing before 4 in row major order
(unlabeled 8-colorings with no clashing color pairs).
Data: 1, 1, 3, 11, 48, 236, 1248, 6896, 39168, 226496, ...

Formula section conjectures:
* Empirical: a(n) = 12*a(n-1) - 44*a(n-2) + 48*a(n-3) for n > 4.
* Conjectures from Colin Barker, Feb 18 2018:
  G.f.: x*(1 - 11*x + 35*x^2 - 29*x^3) / ((1 - 2*x)*(1 - 4*x)*(1 - 6*x)).
  a(n) = (2^(n-6)*(90 + 9*2^n + 2*3^n)) / 9 for n > 1.

Formalization notes:
* An n X 1 0..7 array is modeled as `x : Fin n → Fin 1 → Fin 8`, where `x i j` is entry x(i,j)
  in row `i` (0 = top) and column `j` (0 = left).
* Two entries `u, v : Fin 8` clash iff `u = v ∨ u.val + v.val = 7`.
* `noClash` requires that no two horizontally, vertically, diagonally, or antidiagonally adjacent
  entries clash.
* Row major order places `(i', j')` before `(i, j)` iff `i' < i` or (`i' = i` and `j' < j`).
* `topLeftZero` requires `x(0,0) = 0`; `oneBefore` requires every entry in `{2, 3, 4, 5, 6}` to
  have an earlier `1`; `twoBefore` requires every entry in `{3, 4, 5}` to have an earlier `2`;
  `threeBefore` requires every entry equal to `4` to have an earlier `3`.
* `theorem main` states the conjunction of all three conjectures: the empirical recurrence over ℤ
  for `n > 4`, the generating function identity over ℚ (offset 1, constant term 0), and Barker's
  closed form over ℚ for `n > 1` (using integer exponent `(n : ℤ) - 6` since `n - 6 < 0` for
  `n ∈ {2, 3, 4, 5}`).
-/

namespace OMA.S_oeis_a233162

open PowerSeries

/-- Two values in 0..7 clash when they are equal or sum to 7 (i.e. `v = 7 - u`). -/
def clash (u v : Fin 8) : Prop :=
  u = v ∨ u.val + v.val = 7

instance (u v : Fin 8) : Decidable (clash u v) := by
  unfold clash; infer_instance

/-- Row-major strict precedence on `Fin n × Fin k`. -/
def before {n k : ℕ} (i' : Fin n) (j' : Fin k) (i : Fin n) (j : Fin k) : Prop :=
  i'.val < i.val ∨ (i' = i ∧ j'.val < j.val)

instance {n k : ℕ} (i' : Fin n) (j' : Fin k) (i : Fin n) (j : Fin k) :
    Decidable (before i' j' i j) := by
  unfold before; infer_instance

/-- No element clashes with a horizontal, vertical, diagonal, or antidiagonal neighbor. -/
def noClash {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Prop :=
  (∀ i : Fin n, ∀ j₁ j₂ : Fin k, j₂.val = j₁.val + 1 → ¬ clash (x i j₁) (x i j₂)) ∧
  (∀ i₁ i₂ : Fin n, ∀ j : Fin k, i₂.val = i₁.val + 1 → ¬ clash (x i₁ j) (x i₂ j)) ∧
  (∀ i₁ i₂ : Fin n, ∀ j₁ j₂ : Fin k, i₂.val = i₁.val + 1 → j₂.val = j₁.val + 1 →
    ¬ clash (x i₁ j₁) (x i₂ j₂)) ∧
  (∀ i₁ i₂ : Fin n, ∀ j₁ j₂ : Fin k, i₂.val = i₁.val + 1 → j₁.val = j₂.val + 1 →
    ¬ clash (x i₁ j₁) (x i₂ j₂))

instance {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Decidable (noClash x) := by
  unfold noClash; infer_instance

/-- The top left element is 0. -/
def topLeftZero {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Prop :=
  ∀ (i : Fin n) (j : Fin k), i.val = 0 → j.val = 0 → x i j = 0

instance {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Decidable (topLeftZero x) := by
  unfold topLeftZero; infer_instance

/-- 1 appears before 2, 3, 4, 5, and 6 in row major order. -/
def oneBefore {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Prop :=
  ∀ (i : Fin n) (j : Fin k),
    (x i j = 2 ∨ x i j = 3 ∨ x i j = 4 ∨ x i j = 5 ∨ x i j = 6) →
    ∃ i' j', before i' j' i j ∧ x i' j' = 1

instance {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Decidable (oneBefore x) := by
  unfold oneBefore; infer_instance

/-- 2 appears before 3, 4, and 5 in row major order. -/
def twoBefore {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Prop :=
  ∀ (i : Fin n) (j : Fin k),
    (x i j = 3 ∨ x i j = 4 ∨ x i j = 5) →
    ∃ i' j', before i' j' i j ∧ x i' j' = 2

instance {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Decidable (twoBefore x) := by
  unfold twoBefore; infer_instance

/-- 3 appears before 4 in row major order. -/
def threeBefore {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Prop :=
  ∀ (i : Fin n) (j : Fin k), x i j = 4 →
    ∃ i' j', before i' j' i j ∧ x i' j' = 3

instance {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Decidable (threeBefore x) := by
  unfold threeBefore; infer_instance

/-- A233162(n): number of valid n X 1 0..7 arrays. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin 1 → Fin 8)).filter
    (fun x => noClash x ∧ topLeftZero x ∧ oneBefore x ∧ twoBefore x ∧ threeBefore x)).card

/-- Empirical recurrence and Colin Barker's g.f. and closed form conjectures for A233162. -/
theorem main :
    (∀ n : ℕ, 4 < n →
      (a n : ℤ) = 12 * a (n - 1) - 44 * a (n - 2) + 48 * a (n - 3)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - 2 * X) * (1 - 4 * X) * (1 - 6 * X)) =
      X * (1 - 11 * X + 35 * X ^ 2 - 29 * X ^ 3) ∧
    (∀ n : ℕ, 1 < n →
      (a n : ℚ) = ((2 : ℚ) ^ ((n : ℤ) - 6) * (90 + 9 * 2 ^ n + 2 * 3 ^ n)) / 9) := by
  sorry

end OMA.S_oeis_a233162

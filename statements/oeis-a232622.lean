import Mathlib

/-!
# OEIS A232622: incongruent domino tilings of the 3 X 2n board

Source: https://oeis.org/A232622 (OEIS Foundation, CC BY-SA 4.0).

Entry A232622 (R. J. Mathar, Nov 27 2013), offset 0: Number of incongruent domino tilings of the
3 X (2n) board. Data: 1, 2, 5, 14, 46, 156, 561, 2037, 7525, 27874, 103741, ...
Formula section:
* Conjecture: G.f.: (-1 + 3*x + 4*x^2 - 10*x^3 + 4*x^5 - x^6) /
  ((x - 1)*(x^2 - 4*x + 1)*(x^4 - 4*x^2 + 1)).
* a(n) = 5a(n-1) - a(n-2) - 19a(n-3) + 19a(n-4) + a(n-5) - 5a(n-6) + a(n-7) for n > 6.
  - Conjectured by Jean-François Alcover, Jan 21 2019

Formalization notes:
* The cells of the 3 X 2n board are the pairs (i, j) with i : Fin 3 (row) and j : Fin (2n)
  (column); two cells are adjacent when they agree in one coordinate and differ by one in the other.
* A domino tiling is encoded by its partner map `m`: the domino covering the cell p is {p, m p}.
  Such a map describes a tiling exactly when every cell is adjacent to its partner and the partner of
  the partner is the cell itself (`IsTiling`).
* The board has four symmetries (`sym`): the identity, the reflection swapping the top and bottom
  rows, the reflection swapping the first and last columns, and the rotation by a half turn (their
  composite). Two tilings are congruent (`Congruent`) when one is carried to the other by one of
  these symmetries, i.e. m' = s ∘ m ∘ s for a symmetry s (each symmetry is its own inverse).
* `a n` is the number of congruence classes of tilings: the number of distinct sets of the form
  {m' | m' is a tiling congruent to m} with m a tiling.
* The generating function is stated in the formal power series ring over the integers, multiplied
  out by its denominator, and the recurrence for every n > 6.
* A direct enumeration of these definitions gives 1, 2, 5, 14, 46, 156, 561 for n = 0..6, the
  entry's data.
-/

namespace OMA.S_oeis_a232622

open PowerSeries Finset

/-- The cells of the 3 X 2n board. -/
abbrev Cell (n : ℕ) := Fin 3 × Fin (2 * n)

/-- Adjacency of cells. -/
def Adj {n : ℕ} (p q : Cell n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

instance {n : ℕ} (p q : Cell n) : Decidable (Adj p q) := by unfold Adj; infer_instance

/-- `m` is the partner map of a domino tiling. -/
def IsTiling {n : ℕ} (m : Cell n → Cell n) : Prop :=
  ∀ p, Adj p (m p) ∧ m (m p) = p

instance {n : ℕ} (m : Cell n → Cell n) : Decidable (IsTiling m) := by unfold IsTiling; infer_instance

/-- The four symmetries of the board: identity, top-bottom reflection, left-right reflection and
the half turn. -/
def sym {n : ℕ} (g : Fin 4) (p : Cell n) : Cell n :=
  (if g.val % 2 = 1 then ⟨2 - p.1.val, by omega⟩ else p.1,
    if g.val / 2 = 1 then ⟨2 * n - 1 - p.2.val, by have := p.2.isLt; omega⟩ else p.2)

/-- Two partner maps are congruent when a symmetry carries one to the other. -/
def Congruent {n : ℕ} (m m' : Cell n → Cell n) : Prop :=
  ∃ g : Fin 4, ∀ p, m' p = sym g (m (sym g p))

instance {n : ℕ} (m m' : Cell n → Cell n) : Decidable (Congruent m m') := by
  unfold Congruent; infer_instance

/-- A232622(n): the number of congruence classes of domino tilings of the 3 X 2n board. -/
def a (n : ℕ) : ℕ :=
  ((univ.filter (IsTiling (n := n))).image
    (fun m => (univ.filter (IsTiling (n := n))).filter (Congruent m))).card

/-- The conjectured generating function and recurrence. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (X ^ 2 - 4 * X + 1) * (X ^ 4 - 4 * X ^ 2 + 1)) =
        -1 + 3 * X + 4 * X ^ 2 - 10 * X ^ 3 + 4 * X ^ 5 - X ^ 6 ∧
      ∀ n : ℕ, 6 < n →
        (a n : ℤ) = 5 * a (n - 1) - a (n - 2) - 19 * a (n - 3) + 19 * a (n - 4) + a (n - 5) -
          5 * a (n - 6) + a (n - 7) := by
  sorry

end OMA.S_oeis_a232622

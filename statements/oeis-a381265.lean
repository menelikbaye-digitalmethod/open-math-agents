import Mathlib

/-!
# A381265: a(n) is the number of solid (3D) partitions of n with 2 layers and second layer a plane partition of 3.

Source: https://oeis.org/A381265 (OEIS Foundation, CC BY-SA 4.0)
Credit: @EmadY

Entry, offset 3. Data: 6, 21, 57, 138, 294, 606, 1170, 2208, 4008, 7176, 12492, 21510, ...
Comment in the entry: "Conjecture: equal to 3*(2*A000219 -A000990 -2*A000041 +1) tested up to
n=20."

Formalization notes:
* A plane partition is identified with its diagram: the finite set of cells (i, j, k) of ℕ³ with
  k < π(i, j), where π(i, j) is the entry in row i and column j. A finite set of cells is a
  diagram exactly when it is closed under decreasing any one coordinate by 1 (`IsDiagram`). A
  plane partition of n has n cells, all inside the box [0, n)³, so `PP n` lists them all.
* A solid partition with 2 layers is a pair of plane partitions (first layer, second layer)
  with the second layer entrywise at most the first, i.e. the diagram of the second layer is
  contained in that of the first.
* n is the size of the first layer. This is the reading forced by the entry: its example for
  a(3) = 6 lists the six pairs in which both layers are the same plane partition of 3, and the
  data (offset 3) agree with it (brute force for n <= 9).
* A000219(n) is the number of plane partitions of n, A000990(n) the number with at most two
  rows (every cell has row index i < 2), and A000041(n) the number of partitions of n
  (`Nat.Partition n`).
* The conjecture is stated for n >= 3 (the offset), over the integers.
-/

namespace OMA.S_oeis_a381265

/-- The cells of the box `[0, m)³`. -/
def box (m : ℕ) : Finset (ℕ × ℕ × ℕ) := Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m

/-- `D` is the diagram of a plane partition: it is closed under decreasing any one coordinate
of a cell by 1. -/
def IsDiagram (D : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ c ∈ D, (0 < c.1 → (c.1 - 1, c.2.1, c.2.2) ∈ D) ∧ (0 < c.2.1 → (c.1, c.2.1 - 1, c.2.2) ∈ D) ∧
    (0 < c.2.2 → (c.1, c.2.1, c.2.2 - 1) ∈ D)

instance (D : Finset (ℕ × ℕ × ℕ)) : Decidable (IsDiagram D) := by
  unfold IsDiagram; infer_instance

/-- The plane partitions of `n`, as diagrams. -/
def PP (n : ℕ) : Finset (Finset (ℕ × ℕ × ℕ)) :=
  (box n).powerset.filter (fun D => IsDiagram D ∧ D.card = n)

/-- A381265(n): solid partitions with two layers, the first a plane partition of `n` and the
second a plane partition of `3` lying under it. -/
def a (n : ℕ) : ℕ := ((PP n ×ˢ PP 3).filter (fun p => p.2 ⊆ p.1)).card

/-- A000219(n): the number of plane partitions of `n`. -/
def A000219 (n : ℕ) : ℕ := (PP n).card

/-- A000990(n): the number of plane partitions of `n` with at most two rows. -/
def A000990 (n : ℕ) : ℕ := ((PP n).filter (fun D => ∀ c ∈ D, c.1 < 2)).card

/-- A000041(n): the number of partitions of `n`. -/
def A000041 (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- The conjecture: a(n) = 3 (2 A000219(n) - A000990(n) - 2 A000041(n) + 1) for n >= 3. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (a n : ℤ) = 3 * (2 * (A000219 n : ℤ) - A000990 n - 2 * A000041 n + 1) := by
  sorry

end OMA.S_oeis_a381265

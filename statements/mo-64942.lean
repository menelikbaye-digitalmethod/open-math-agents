import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic

namespace OMA.S_mo_64942

abbrev Axis (n : ℕ) := Fin (3 * n + 2)
abbrev OrderTable (n : ℕ) := Axis n → Axis n → Bool

abbrev low {n : ℕ} : Axis n := ⟨0, by omega⟩
abbrev high {n : ℕ} : Axis n := ⟨1, by omega⟩
abbrev fixed {n : ℕ} (i : Fin n) : Axis n := ⟨2 + i, by omega⟩
abbrev start {n : ℕ} (i : Fin n) : Axis n := ⟨2 + n + i, by omega⟩
abbrev stop {n : ℕ} (i : Fin n) : Axis n := ⟨2 + 2 * n + i, by omega⟩

abbrev lt {n : ℕ} (o : OrderTable n) (a b : Axis n) := o a b = true
abbrev le {n : ℕ} (o : OrderTable n) (a b : Axis n) := ¬ lt o b a
abbrev eqLevel {n : ℕ} (o : OrderTable n) (a b : Axis n) := le o a b ∧ le o b a

/-- A gap is the open interval between two consecutive coordinate levels. -/
abbrev Gap {n : ℕ} (o : OrderTable n) (a b : Axis n) :=
  le o low a ∧ lt o a b ∧ le o b high ∧ ¬ ∃ c, lt o a c ∧ lt o c b

abbrev Rect (n : ℕ) := Axis n × Axis n × Axis n × Axis n

abbrev Covers {n : ℕ} (x y : OrderTable n) (r : Rect n) (a b c d : Axis n) :=
  le x r.1 a ∧ le x b r.2.1 ∧ le y r.2.2.1 c ∧ le y d r.2.2.2

abbrev Contact {n : ℕ} (x y : OrderTable n) (i j : Fin n) :=
  le x (start j) (fixed i) ∧ le x (fixed i) (stop j) ∧
  le y (start i) (fixed j) ∧ le y (fixed j) (stop i)

/-- Tested on the fixed-coordinate axis of the segments and the axis of their lengths. -/
abbrev Parallel {n : ℕ} (x y : OrderTable n) :=
  (∀ i : Fin n, lt x low (fixed i) ∧ lt x (fixed i) high ∧
    le y low (start i) ∧ lt y (start i) (stop i) ∧ le y (stop i) high ∧
    (lt y low (start i) ∨ lt y (stop i) high)) ∧
  ∀ i j : Fin n, i ≠ j → eqLevel x (fixed i) (fixed j) →
    lt y (stop i) (start j) ∨ lt y (stop j) (start i)

/-- On each interior elementary wall, a cut is present exactly when no tile spans it. -/
abbrev Walls {n : ℕ} (x y : OrderTable n) (rs : Finset (Rect n)) :=
  ∀ a c d, lt x low a → lt x a high → Gap y c d →
    (∃ i : Fin n, eqLevel x a (fixed i) ∧ le y (start i) c ∧ le y d (stop i)) ↔
    ¬ ∃ r ∈ rs, lt x r.1 a ∧ lt x a r.2.1 ∧ le y r.2.2.1 c ∧ le y d r.2.2.2

/-- The coordinate labels are the two boundaries, n supporting lines and 2n endpoints
on each axis. Grid cells refer to consecutive distinct levels, allowing tied coordinates. -/
def Valid {n : ℕ} (x y : OrderTable n) (rs : Finset (Rect n)) :=
  lt x low high ∧ lt y low high ∧ Parallel x y ∧ Parallel y x ∧
  (∀ i j : Fin n, Contact x y i j →
    ¬ (lt x (start j) (fixed i) ∧ lt x (fixed i) (stop j) ∧
       lt y (start i) (fixed j) ∧ lt y (fixed j) (stop i))) ∧
  (∀ i : Fin n, (Finset.univ.filter fun j => Contact x y i j).card = 3) ∧
  (∀ j : Fin n, (Finset.univ.filter fun i => Contact x y i j).card = 3) ∧
  (∀ r ∈ rs, le x low r.1 ∧ lt x r.1 r.2.1 ∧ le x r.2.1 high ∧
    le y low r.2.2.1 ∧ lt y r.2.2.1 r.2.2.2 ∧ le y r.2.2.2 high) ∧
  (∀ a b c d, Gap x a b → Gap y c d → (rs.filter fun r => Covers x y r a b c d).card = 1) ∧
  Walls x y rs ∧ Walls y x (rs.image fun r => (r.2.2.1, r.2.2.2, r.1, r.2.1))

set_option synthInstance.maxSize 1200 in
instance {n : ℕ} (x y : OrderTable n) (rs : Finset (Rect n)) : Decidable (Valid x y rs) := by
  unfold Valid
  infer_instance

abbrev Layout (n : ℕ) (A : Type) := (Axis n → A) × (Axis n → A) × Finset (Rect n)

def table {n : ℕ} {A : Type} [LinearOrder A] (a : Axis n → A) : OrderTable n :=
  fun i j => decide (a i < a j)

abbrev ContactGraph (n : ℕ) := Fin n → Fin n → Bool

def matchesGraph {n : ℕ} (g : Option (ContactGraph n)) (x y : OrderTable n) : Bool :=
  match g with
  | none => true
  | some g => decide ((fun i j => decide (Contact x y i j)) = g)

def enumerate (n : ℕ) (g : Option (ContactGraph n)) : Finset (Layout n (Axis n)) :=
  Finset.univ.filter fun p =>
    Valid (table p.1) (table p.2.1) p.2.2 ∧ matchesGraph g (table p.1) (table p.2.1)

/-- Enumerate every restricted square partition up to the coordinate orders that determine
its contacts and tiles. The search can optionally require a specified contact graph.
Every output order is realizable in the unit square. -/
theorem main : ∀ (n : ℕ) (g : Option (ContactGraph n)),
    (∀ p : Layout n ℝ, Valid (table p.1) (table p.2.1) p.2.2 →
      matchesGraph g (table p.1) (table p.2.1) →
      ∃ q ∈ enumerate n g, table q.1 = table p.1 ∧ table q.2.1 = table p.2.1 ∧ q.2.2 = p.2.2) ∧
    (∀ q ∈ enumerate n g, ∃ p : Layout n ℝ,
      p.1 low = 0 ∧ p.1 high = 1 ∧ p.2.1 low = 0 ∧ p.2.1 high = 1 ∧
      Valid (table p.1) (table p.2.1) p.2.2 ∧ matchesGraph g (table p.1) (table p.2.1) ∧
      table p.1 = table q.1 ∧ table p.2.1 = table q.2.1 ∧ p.2.2 = q.2.2) := by sorry

end OMA.S_mo_64942

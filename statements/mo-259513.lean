import Mathlib

/-!
# Lattice paths in polytopes

Source: https://mathoverflow.net/questions/259513
Credit: @Venkat-RJ

A bounded system of rational weak inequalities specifies a closed polytope.
A site is an integer point satisfying every inequality, and one step changes
exactly one coordinate by one. The source explicitly allows the standard
integer lattice. Bounds on rational points express boundedness for this
rational facet input. The universal condition includes empty and one-point sets.

This proposes a concrete algorithmic criterion. A finite cutoff trial tests
whether any rational point reaches the next integral coordinate beyond the box.
If so, the algorithm may try a larger box. Otherwise it returns whether the
finite lattice graph is pairwise connected. Correctness requires that some
cutoff succeeds and that every returned answer agrees with unrestricted paths.
-/

open Finset

namespace OMA.S_mo_259513

structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  rhs : ℚ
  deriving DecidableEq

def accepts {n : ℕ} (r : Row n) (p : Fin n → ℚ) : Prop :=
  ∑ i, r.coeff i * p i ≤ r.rhs

instance {n} (r : Row n) (p : Fin n → ℚ) : Decidable (accepts r p) := inferInstanceAs (Decidable (_ ≤ _))

def feasible {n : ℕ} (S : Finset (Row n)) (p : Fin n → ℚ) : Prop :=
  ∀ r ∈ S, accepts r p

instance {n} (S : Finset (Row n)) (p : Fin n → ℚ) : Decidable (feasible S p) :=
  inferInstanceAs (Decidable (∀ r ∈ S, accepts r p))

def tailRow {n} (r : Row (n+1)) : Row n := ⟨fun i => r.coeff i.succ,r.rhs⟩

def leftSide {n} (r : Row (n+1)) (x : Fin n → ℚ) : ℚ := ∑ i, r.coeff i.succ * x i

def bound {n} (r : Row (n+1)) (x : Fin n → ℚ) : ℚ := (r.rhs - leftSide r x) / r.coeff 0

def paired {n} (l u : Row (n+1)) : Row n :=
  ⟨fun i => u.coeff i.succ / u.coeff 0 - l.coeff i.succ / l.coeff 0,
    u.rhs/u.coeff 0 - l.rhs/l.coeff 0⟩

def lowers {n} (S : Finset (Row (n+1))) := S.filter fun r => r.coeff 0 < 0

def uppers {n} (S : Finset (Row (n+1))) := S.filter fun r => 0 < r.coeff 0

def projection {n} (S : Finset (Row (n+1))) : Finset (Row n) :=
  ((S.filter fun r => r.coeff 0 = 0).image tailRow) ∪
  (((lowers S) ×ˢ (uppers S)).image fun q => paired q.1 q.2)

def hasRational : (n : ℕ) → Finset (Row n) → Bool
  | 0, S => decide (feasible S (fun _ => 0))
  | n+1, S => hasRational n (projection S)

def rationallyBounded {n} (S : Finset (Row n)) : Prop :=
  ∃ R : ℕ, ∀ p, feasible S p → ∀ i, -(R : ℚ) ≤ p i ∧ p i ≤ R

def outside {n} (i : Fin n) (R : ℕ) (sign : ℚ) : Row n :=
  ⟨Pi.single i sign, -((R : ℚ)+1)⟩

def fits {n} (S : Finset (Row n)) (R : ℕ) : Bool :=
  decide (∀ i : Fin n, hasRational n (insert (outside i R 1) S) = false ∧
    hasRational n (insert (outside i R (-1)) S) = false)

def isSite {n} (S : Finset (Row n)) (p : Fin n → ℤ) : Prop := feasible S (fun j => p j)

instance {n} (S : Finset (Row n)) (p : Fin n → ℤ) : Decidable (isSite S p) :=
  inferInstanceAs (Decidable (feasible S _))

def intRange (R : ℕ) : Finset ℤ :=
  (Finset.range (2*R+1)).image fun k : ℕ => (k : ℤ) - R

def box {n : ℕ} (R : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => intRange R

def step {n} (p q : Fin n → ℤ) : Prop := ∃ i, (p i+1 = q i ∨ q i+1 = p i) ∧
  ∀ j, j ≠ i → p j = q j

def graph {n} (S : Finset (Row n)) : SimpleGraph {p // isSite S p} where
  Adj p q := step p.val q.val
  symm := by constructor; rintro a b ⟨i,h,rest⟩; exact ⟨i,h.symm,fun j hj => (rest j hj).symm⟩
  loopless := by constructor; intro a; rintro ⟨i,h,_⟩; rcases h with h|h <;> omega

instance {n} (S : Finset (Row n)) : DecidableRel (graph S).Adj := fun p q =>
  inferInstanceAs (Decidable (∃ i, (p.val i+1=q.val i ∨ q.val i+1=p.val i) ∧
    ∀ j, j ≠ i → p.val j = q.val j))

abbrev Small {n} (S : Finset (Row n)) (R : ℕ) :=
  {p : Fin n → ℤ // p ∈ box R ∧ isSite S p}

instance smallFintype {n} (S : Finset (Row n)) (R : ℕ) : Fintype (Small S R) :=
  Fintype.subtype ((box R).filter (isSite S)) (by intro p; exact mem_filter)

def includeSmall {n} (S : Finset (Row n)) (R : ℕ) (p : Small S R) : {p // isSite S p} :=
  ⟨p.val,p.property.2⟩

def smallGraph {n} (S : Finset (Row n)) (R : ℕ) : SimpleGraph (Small S R) :=
  (graph S).comap (includeSmall S R)

instance {n} (S : Finset (Row n)) (R : ℕ) : DecidableRel (smallGraph S R).Adj :=
  fun p q => inferInstanceAs (Decidable ((graph S).Adj (includeSmall S R p) (includeSmall S R q)))

/-- A successful cutoff certifies that the finite graph includes every lattice point. -/
def trial {n} (S : Finset (Row n)) (R : ℕ) : Option Bool :=
  if fits S R then some (decide (smallGraph S R).Preconnected) else none

theorem main : ∀ (n : ℕ) (S : Finset (Row n)), rationallyBounded S →
    (∃ R b, trial S R = some b) ∧ ∀ R b, trial S R = some b →
      (b = true ↔ ∀ p q, (graph S).Reachable p q) := by
  sorry

end OMA.S_mo_259513

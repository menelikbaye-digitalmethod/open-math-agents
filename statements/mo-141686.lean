import Mathlib

/-!
# Balanced independent sets in even rectangular and toroidal grids

Source: https://mathoverflow.net/questions/141686
Credit: @Venkat-RJ

For Question 2 we determine the largest total number of vertices of an
independent set with equal numbers of both checkerboard colors. On the
2m by 2n grid with 1 ≤ m ≤ n, the answer is 2mn minus twice the ceiling of
m/2 with open boundaries and 2mn minus 2m with periodic boundaries.

Boris Bukh's comment on the question describes a construction using opposite
checkerboard phases. For prior work on full alternating rows and columns and
on square-lattice isoperimetry, see the references in the accompanying proof notes.
-/

namespace OMA.S_mo_141686

abbrev Grid (m n : ℕ) := Fin (2*m) × Fin (2*n)

def adjacent {m n : ℕ} (x y : Grid m n) : Prop :=
  (x.1.val - y.1.val + (y.1.val - x.1.val)) + (x.2.val - y.2.val + (y.2.val - x.2.val)) = 1

def independent {m n : ℕ} (s : Finset (Grid m n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ adjacent x y

def parity {m n : ℕ} (x : Grid m n) : Bool := decide (x.1.val % 2 = x.2.val % 2)

def countColor {m n : ℕ} (s : Finset (Grid m n)) (b : Bool) : ℕ :=
  (s.filter (fun x => parity x = b)).card

def balanced {m n : ℕ} (s : Finset (Grid m n)) := countColor s true = countColor s false

def attainable (m n : ℕ) : Set ℕ :=
  {k | ∃ s : Finset (Grid m n), independent s ∧ balanced s ∧ s.card = k}

def next {k : ℕ} (i : Fin (2*k)) := finRotate (2*k) i

def torIndependent {m n : ℕ} (s : Finset (Grid m n)) : Prop :=
  ∀ p ∈ s, (next p.1,p.2) ∉ s ∧ (p.1,next p.2) ∉ s

def torAttainable (m n : ℕ) : Set ℕ :=
  {k | ∃ s : Finset (Grid m n), torIndependent s ∧ balanced s ∧ s.card = k}

theorem main : ∀ m n : ℕ, 0 < m → 0 < n →
    IsGreatest (attainable m n) (2*(min m n*(max m n-1)+min m n/2)) ∧
    IsGreatest (torAttainable m n) (2*min m n*(max m n-1)) := by
  sorry

end OMA.S_mo_141686

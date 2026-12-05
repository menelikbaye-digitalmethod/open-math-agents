import Mathlib

/-!
# Equality positions and ladder Hamiltonian paths

Source: https://oeis.org/A333574 (Wesley Ivan Hurt, 2021).

The ladder path starts at the designated vertex of the left rail and finishes
at the designated vertex of the right rail. Each selected edge set is counted
once. The two endpoints have degree one, all other vertices have degree two,
and the selected spanning graph is connected.

A339399 lists the two parts of each partition, ordered first by the total and
then by the lesser part. A103128 gives `⌊√(2k−1)⌋` at position `k`.
-/

namespace OMA.S_oeis_a333574

structure Mask where
  left : ℕ → Bool
  right : ℕ → Bool
  rung : ℕ → Bool

/-- A rail mask at index `i` picks the edge between rows `i-1` and `i`.
Rung masks use zero-based row indices. The outside bits are fixed to false. -/
def Supported (g : Mask) (n : ℕ) : Prop :=
  (∀ i, i = 0 ∨ n ≤ i → g.left i = false ∧ g.right i = false) ∧
  (∀ i, n ≤ i → g.rung i = false)

def Degrees (g : Mask) (n p q : ℕ) : Prop :=
  ∀ i < n,
    (g.left i).toNat + (g.left (i+1)).toNat + (g.rung i).toNat = (if i = p then 1 else 2) ∧
    (g.right i).toNat + (g.right (i+1)).toNat + (g.rung i).toNat = (if i = q then 1 else 2)

/-- The two Boolean column tags distinguish the left and right rails. -/
def Compatible (g : Mask) (f : ℕ → Bool → Bool) : Prop :=
  (∀ i, g.rung i = true → f i false = f i true) ∧
  (∀ i, g.left i = true → f (i-1) false = f i false) ∧
  (∀ i, g.right i = true → f (i-1) true = f i true)

def Connected (g : Mask) (n : ℕ) : Prop :=
  ∀ f, Compatible g f → ∀ i < n, ∀ j < n, ∀ (b c : Bool), f i b = f j c

/-- Spanning paths are characterized by connectedness and the degrees 1, 1, 2, ... , 2.
The orientation is uniquely determined by the endpoint on the left rail. -/
def Paths (n : ℕ) (p q : Fin n) :=
  {g : Mask // Supported g n ∧ Degrees g n p.val q.val ∧ Connected g n}

noncomputable def ladderCount (n : ℕ) : ℕ := ∑ p : Fin n, ∑ q : Fin n, Nat.card (Paths n p q)

/-- Number of unordered positive two-part partitions at smaller totals. -/
def before (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, j / 2

/-- The value at one-based position `k` of the consecutive two-part partition list. -/
def partitionEntry (k v : ℕ) : Prop :=
  ∃ n s : ℕ, 2 ≤ n ∧ 1 ≤ s ∧ 2*s ≤ n ∧
    ((k = 2*before n + 2*s - 1 ∧ v = s) ∨ (k = 2*before n + 2*s ∧ v = n-s))

theorem main : ∀ k : ℕ,
    (∃ n : ℕ, 0 < n ∧ ladderCount n = k) ↔ partitionEntry k (Nat.sqrt (2*k-1)) := by
  sorry

end OMA.S_oeis_a333574

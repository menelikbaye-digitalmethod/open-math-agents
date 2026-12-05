import Mathlib

/-!
# Exact nonadaptive testing with one defective and one inhibitor

A test records a positive outcome precisely when its pool contains the defective
bottle and omits the distinct inhibitor. All pools are chosen before any outcome
is seen. The question asks for the fewest tests, including exact finite cases.
In the variant that asks for both bottles, the ordered pair must be recovered.

Source: https://mathoverflow.net/questions/277981
-/

open Finset

namespace OMA.S_mo_277981

abbrev Pool (n : ℕ) := Finset (Fin n)
abbrev State (n : ℕ) := Fin n × Fin n

def positive {n : ℕ} (r : Pool n) (x : State n) : Prop :=
  x.1 ∈ r ∧ x.2 ∉ r

instance {n : ℕ} (r : Pool n) (x : State n) : Decidable (positive r x) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Works {n k : ℕ} (rows : Fin k → Pool n) : Prop :=
  ∀ p a q b : Fin n, p ≠ a → q ≠ b →
    (∀ i, (p ∈ rows i ∧ a ∉ rows i) ↔ (q ∈ rows i ∧ b ∉ rows i)) → p = q

/-- With the flag set, distinct ordered states must be distinguished.
Otherwise only states with different defective bottles must be distinguished. -/
def conflicts (n : ℕ) (both : Bool) : Finset (State n × State n) :=
  univ.filter fun (x, y) => x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧
    (if both then x ≠ y else x.1 ≠ y.1)

def Identifies {n k : ℕ} (both : Bool) (rows : Fin k → Pool n) : Prop :=
  ∀ e ∈ conflicts n both, ∃ i, ¬ (positive (rows i) e.1 ↔ positive (rows i) e.2)

instance {n k : ℕ} (both : Bool) (r : Fin k → Pool n) : Decidable (Identifies both r) :=
  inferInstanceAs (Decidable (∀ e ∈ conflicts n both, ∃ i, ¬ (positive (r i) e.1 ↔ positive (r i) e.2)))

/-- The one-pool count is computed directly from forced bottle memberships.
P must be included and A must be omitted. Each conflicting pair contributes
the four terms in the equality indicator of its two binary outcomes. -/
def poolExpansion {n : ℕ} : List (State n × State n) → Pool n → Pool n → ℤ
  | [], P, A =>
      if P ⊆ Aᶜ then (2 : ℤ) ^ (n - A.card - P.card) else 0
  | (x,y) :: es, P, A =>
      poolExpansion es P A
      - poolExpansion es (insert x.1 P) (insert x.2 A)
      - poolExpansion es (insert y.1 P) (insert y.2 A)
      + 2 * poolExpansion es (insert x.1 (insert y.1 P)) (insert x.2 (insert y.2 A))

/-- A fixed enumeration for the recursive evaluation of a conflict set. -/
def orderedPairs {n : ℕ} (E : Finset (State n × State n)) : List (State n × State n) :=
  letI : Std.Total (fun a b : State n × State n => Encodable.encode a ≤ Encodable.encode b) :=
    ⟨fun _ _ => le_total _ _⟩
  letI : IsTrans (State n × State n) (fun a b : State n × State n => Encodable.encode a ≤ Encodable.encode b) :=
    ⟨fun _ _ _ => le_trans⟩
  letI : Std.Antisymm (fun a b : State n × State n => Encodable.encode a ≤ Encodable.encode b) :=
    ⟨fun _ _ h k => Encodable.encode_injective (le_antisymm h k)⟩
  E.sort (fun a b : State n × State n => Encodable.encode a ≤ Encodable.encode b)

/-- Inclusion-exclusion over pairs of distinguishable states. -/
def designCount (n k : ℕ) (both : Bool) : ℤ :=
  ∑ E ∈ (conflicts n both).powerset, (-1 : ℤ) ^ E.card * (poolExpansion (orderedPairs E) ∅ ∅) ^ k

/-- A finite arithmetic expression for the minimum. The bound n is provided
by individual tests for the defective, and 2n by individual tests and their
complements for recovery of both bottles. -/
def testNumber (n : ℕ) (both : Bool) : ℕ :=
  ((range (2 * n)).filter fun k => designCount n k both = 0).card

/-- If either substance alone gives a positive result and together they cancel,
the observation is the exclusive-or of the two memberships. -/
def symmetricPositive {n : ℕ} (r : Pool n) (p a : Fin n) : Prop :=
  (p ∈ r ∧ a ∉ r) ∨ (a ∈ r ∧ p ∉ r)

/-- Number of points in projective dimension m over a field of order q. -/
def pgPoints (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => q * pgPoints q m + 1

/-- Each line has q+1 points and each pair of points determines a line. -/
def pgLines (q m : ℕ) : ℕ :=
  pgPoints q m * (pgPoints q m - 1) / (q * (q + 1))

noncomputable def pgDimension (q n : ℕ) : ℕ :=
  sInf {m : ℕ | n ≤ pgLines q m}

def ProjectiveAnswer : Prop :=
  ∀ n : ℕ, ∃ q : ℕ, (q = 2 ∨ q = 3) ∧ n ≤ pgLines q (pgDimension q n) ∧
    ∀ q' m' : ℕ, 2 ≤ q' → n ≤ pgLines q' m' →
      pgPoints q (pgDimension q n) ≤ pgPoints q' m'

def ProjectiveThousand : Prop :=
  pgPoints 3 4 = 121 ∧ pgLines 3 4 = 1210 ∧
    ∀ q m : ℕ, 2 ≤ q → 1000 ≤ pgLines q m → 121 ≤ pgPoints q m

def LowWeightBound : Prop :=
  ∀ n m : ℕ, ∀ rows : Fin m → Pool n, Works rows →
    (∀ p : Fin n, (Finset.univ.filter fun i => p ∈ rows i).card ≤ 2) → n ≤ m + 1

def BoundedWeightCount : Prop :=
  ∀ n m r : ℕ, ∀ rows : Fin m → Pool n, Works rows →
    (∀ p : Fin n, (Finset.univ.filter fun i => p ∈ rows i).card ≤ 2*r) →
    n ≤ (Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ r).card

theorem main :
    (∀ n, IsLeast {k | ∃ rows : Fin k → Pool n, Works rows} (testNumber n false)) ∧
    (∀ n, IsLeast {k | ∃ rows : Fin k → Pool n, Identifies true rows} (testNumber n true)) ∧
    (∀ n ≤ 7, IsLeast {k | ∃ rows : Fin k → Pool n, Works rows} (n - 1)) ∧
    IsLeast {k | ∃ rows : Fin k → Pool 8, Works rows} 6 ∧
    IsLeast {k | ∃ rows : Fin k → Pool 9, Works rows} 7 ∧
    (∀ k, ∀ rows : Fin k → Pool 1000, Works rows → 17 ≤ k) ∧
    BoundedWeightCount ∧ ProjectiveAnswer ∧ ProjectiveThousand ∧
    (∀ n, 2 ≤ n → ∀ k, ∀ r : Fin k → Pool n,
      ∃ p a : Fin n, p ≠ a ∧
        ∀ i, symmetricPositive (r i) p a ↔ symmetricPositive (r i) a p) := by sorry

end OMA.S_mo_277981

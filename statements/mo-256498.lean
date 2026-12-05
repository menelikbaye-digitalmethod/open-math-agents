import Mathlib

/-!
# Orbit-weighted plane partitions at q = -1 and alternating-sign matrices

Source: https://mathoverflow.net/questions/256498
Credit: @romechenko

Sorted triples index coordinate-permutation orbits in the cube.
A totally symmetric plane partition is a down-set in this orbit poset.
Stembridge's q = -1 phenomenon identifies the signed count by number
of occupied orbits with the count of self-complementary objects.
An equivalence with alternating-sign matrices states the proposed
combinatorial connection for a cube of side 2n.
-/

open Polynomial

namespace OMA.S_mo_256498

abbrev Orbit (m : ℕ) :=
  {p : Fin m × Fin m × Fin m // p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2}

abbrev PlanePartition (m : ℕ) :=
  {P : Finset (Orbit m) // ∀ p ∈ P, ∀ q : Orbit m,
    q.1.1 ≤ p.1.1 → q.1.2.1 ≤ p.1.2.1 → q.1.2.2 ≤ p.1.2.2 → q ∈ P}

noncomputable local instance (m : ℕ) : Fintype (Orbit m) := Fintype.ofFinite _
noncomputable local instance (m : ℕ) : Fintype (PlanePartition m) := Fintype.ofFinite _

def reflectedOrbit {m : ℕ} (p : Orbit m) : Orbit m :=
  ⟨(p.1.2.2.rev, p.1.2.1.rev, p.1.1.rev),
    Fin.rev_le_rev.mpr p.2.2, Fin.rev_le_rev.mpr p.2.1⟩

abbrev SelfComplementary (m : ℕ) :=
  {P : PlanePartition m // ∀ p : Orbit m, p ∈ P.1 ↔ reflectedOrbit p ∉ P.1}

def orbitIndex {m : ℕ} (p : Orbit m) : ℕ :=
  p.1.1.val + p.1.2.1.val + p.1.2.2.val + 1

noncomputable def orbitEnumerator (m : ℕ) : ℤ[X] :=
  ∑ P : PlanePartition m, X ^ P.1.card

def IsAlternatingLine {n : ℕ} (line : Fin n → ℤ) : Prop :=
  (∑ i : Fin n, line i) = 1 ∧
    ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (· ≤ k), line i) ∈ ({0, 1} : Set ℤ)

abbrev AlternatingSignMatrix (n : ℕ) :=
  {M : Matrix (Fin n) (Fin n) ℤ //
    (∀ i, IsAlternatingLine (M i)) ∧ (∀ j, IsAlternatingLine fun i => M i j)}

theorem main :
    (∀ m : ℕ,
      orbitEnumerator m * (∏ p : Orbit m, (1 - X ^ orbitIndex p)) =
        ∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1))) ∧
    (∀ m : ℕ,
      (orbitEnumerator m).eval (-1) = (Nat.card (SelfComplementary m) : ℤ)) ∧
    (∀ n : ℕ, Nonempty (SelfComplementary (2 * n) ≃ AlternatingSignMatrix n)) := by
  sorry

end OMA.S_mo_256498

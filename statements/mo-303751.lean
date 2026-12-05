import Mathlib

/-!
# Counting symmetric subsets with lattice-free relative interior

Source: https://mathoverflow.net/questions/303751
Credit: @romechenko

The formula uses forbidden families of at most n + 1 opposite pairs.
A family is forbidden when its convex hull reaches strictly beyond a
nonzero lattice point on that point's ray. Inclusion–exclusion counts
the admissible families, and averaging counts over coordinate permutations
gives the number of orbits.
-/

namespace OMA.S_mo_303751

open scoped BigOperators

abbrev LatticePoint (n : ℕ) := Fin n → ℤ

abbrev OppositePair (n : ℕ) := Finset (LatticePoint n)

def realPoint {n : ℕ} (x : LatticePoint n) : Fin n → ℝ :=
  fun i => x i

noncomputable def latticeBall (n : ℕ) (r : ℝ) : Finset (LatticePoint n) := by
  classical
  let box := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-⌊r⌋) ⌊r⌋)
  exact box.filter fun x => (∑ i, ((x i : ℤ) : ℝ) ^ 2) ≤ r ^ 2

noncomputable def oppositePairs (n : ℕ) (r : ℝ) : Finset (OppositePair n) := by
  classical
  exact ((latticeBall n r).erase 0).image fun x => {x, -x}

noncomputable def admissible (n : ℕ) (r : ℝ) : Finset (Finset (LatticePoint n)) := by
  classical
  exact (latticeBall n r).powerset.filter fun S =>
    0 ∈ S ∧ (∀ x ∈ S, -x ∈ S) ∧
    ∀ z : LatticePoint n,
      realPoint z ∈ intrinsicInterior ℝ (convexHull ℝ (realPoint '' (S : Set _))) →
        z = 0

noncomputable def forbiddenFamilies (n : ℕ) (r : ℝ) :
    Finset (Finset (OppositePair n)) := by
  classical
  exact (oppositePairs n r).powerset.filter fun A =>
    A.card ≤ n + 1 ∧ ∃ z ∈ latticeBall n r, z ≠ 0 ∧
      ∃ a : ℝ, 1 < a ∧ a • realPoint z ∈ convexHull ℝ
        (realPoint '' (↑(insert 0 (A.biUnion id)) : Set (LatticePoint n)))

noncomputable def permutePoints {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Finset (LatticePoint n)) : Finset (LatticePoint n) := by
  classical
  exact A.image fun x i => x (σ.symm i)

noncomputable def cyclesOfPairs {n : ℕ} (r : ℝ) (σ : Equiv.Perm (Fin n)) :
    Finset (Finset (OppositePair n)) := by
  classical
  exact (oppositePairs n r).image fun P =>
    (Finset.range (orderOf σ)).image fun j => permutePoints (σ ^ j) P

noncomputable def orbitCount (n : ℕ) (r : ℝ) : ℕ := by
  classical
  exact ((admissible n r).image fun S =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ => permutePoints σ S).card

noncomputable def fixedCountFormula {n : ℕ} (r : ℝ) (σ : Equiv.Perm (Fin n)) : ℤ := by
  classical
  exact ∑ F ∈ (forbiddenFamilies n r).powerset,
    (-1 : ℤ) ^ F.card *
      2 ^ ((cyclesOfPairs r σ).filter fun C => Disjoint C (F.biUnion id)).card

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℝ), 0 < r →
    ((admissible n r).card : ℤ) = fixedCountFormula r (1 : Equiv.Perm (Fin n)) ∧
    (n.factorial : ℤ) * (orbitCount n r : ℤ) = ∑ σ : Equiv.Perm (Fin n),
      fixedCountFormula r σ := by
  sorry

end OMA.S_mo_303751

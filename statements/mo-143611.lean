import Mathlib

/-!
# Expected sizes of layers in a random order of dimension d

Source: https://mathoverflow.net/questions/143611
Credit: @romechenko

Independently uniform linear orders on n labeled points are intersected.
Layer 1 is the set of minimal elements. Layer k consists of points
whose longest chain ending there has length k. The exact expectation
uses the height law on the points below a tagged point. In dimension
two, each fixed layer has an explicit logarithmic asymptotic.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_mo_143611

abbrev Orders (d n : ℕ) := Fin d → Equiv.Perm (Fin n)

def Precedes {d n : ℕ} (p : Orders d n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ a, p a i < p a j

noncomputable def chainLength {d n : ℕ} (p : Orders d n) (S : Finset (Fin n)) : ℕ := by
  classical
  exact (S.powerset.filter fun T =>
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Precedes p i j ∨ Precedes p j i).sup Finset.card

noncomputable def depth {d n : ℕ} (p : Orders d n) (i : Fin n) : ℕ := by
  classical
  exact chainLength p (Finset.univ.filter (fun j => Precedes p j i)) + 1

noncomputable def layerMean (d n k : ℕ) : ℝ := by
  classical
  exact (∑ p : Orders d n, ((Finset.univ.filter fun i => depth p i = k).card : ℝ)) /
    (Fintype.card (Orders d n) : ℝ)

noncomputable def heightMass (d n h : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : Orders d n => chainLength p Finset.univ = h).card : ℝ) /
    (Fintype.card (Orders d n) : ℝ)

noncomputable def layerConstant (k : ℕ) : ℝ :=
  ∑' m : ℕ, heightMass 2 m (k - 1)

def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc 0 1

theorem main :
    (∀ d n k : ℕ, 0 < d → 0 < k →
      layerMean d (n + 1) k =
        (n + 1 : ℕ) * ∫ x in unitCube d,
          let q := ∏ a, x a
          ∑ m ∈ Finset.range (n + 1),
            (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) * heightMass d m (k - 1)) ∧
    (∀ n k : ℕ, 0 < k →
      layerMean 2 n k =
        ∑ j ∈ Finset.range n,
          (∑ m ∈ Finset.range (j + 1), heightMass 2 m (k - 1)) / ((j : ℝ) + 1)) ∧
    (∀ k : ℕ, 0 < k →
      Summable (fun m : ℕ => heightMass 2 m (k - 1)) ∧
      Tendsto (fun n : ℕ => layerMean 2 n k / Real.log n) atTop (𝓝 (layerConstant k))) ∧
    layerConstant 1 = 1 ∧ layerConstant 2 = Real.exp 1 - 1 := by
  sorry

end OMA.S_mo_143611

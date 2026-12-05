import Mathlib

/-!
# An isolated clique in the symmetrized nearest-neighbor graph

Source: https://mathoverflow.net/questions/488583
Credit: @romechenko

An edge is present when either endpoint chooses the other. Equal
distances are ordered by sample index. The probability depends on
the sampling law. For independent uniform samples from the unit
interval, a block of 3(k+1) sorted points gives a uniform positive
chance of an isolated clique when k is fixed.
-/

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_488583

def chooses {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (k : ℕ) (i j : Fin n) : Prop := by
  classical
  exact i ≠ j ∧
    (Finset.univ.filter fun l =>
      l ≠ i ∧ (dist (x i) (x l) < dist (x i) (x j) ∨
        (dist (x i) (x l) = dist (x i) (x j) ∧ l < j))).card < k

def adjacent {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (k : ℕ) (i j : Fin n) : Prop :=
  chooses x k i j ∨ chooses x k j i

def HasCliqueComponent {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k + 1 ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → adjacent x k i j) ∧
    ∀ i ∈ S, ∀ j ∉ S, ¬ adjacent x k i j

noncomputable def unitSamples (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)

noncomputable def probability (n k : ℕ) : ℝ :=
  ((unitSamples n) {x | HasCliqueComponent x k}).toReal

noncomputable def blockProbability (k : ℕ) : ℝ :=
  (1 - Real.exp (-1)) ^ (3 * k) * Real.exp (-(2 * (k : ℝ)))

theorem main :
    (∀ (M : Type*) [Dist M] (n k : ℕ) (x : Fin n → M),
      HasCliqueComponent x k ↔
        ∃ S : Finset (Fin n), S.card = k + 1 ∧
          (∀ i ∈ S, ∀ j, chooses x k i j ↔ j ∈ S ∧ i ≠ j) ∧
          ∀ j ∉ S, ∀ i ∈ S, ¬ chooses x k j i) ∧
    (∀ n k : ℕ, 0 < k →
      1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤ probability n k) ∧
    (∀ k : ℕ, 0 < k → Tendsto (fun n => probability n k) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_488583

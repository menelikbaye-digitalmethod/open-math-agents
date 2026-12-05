import Mathlib

/-! # The Borel complexity of a set related to decompositions of real numbers
https://mathoverflow.net/questions/506545

The block indicator uses the expansion digits `a`, as in the displayed definition in the question. Positions are indexed from zero. -/
namespace OMA.S_mo_506545
open Filter
open scoped Topology
abbrev Bases := ℕ → {q : ℕ // 2 ≤ q}
def prodBase (Q : Bases) (n : ℕ) : ℕ := ∏ j ∈ Finset.range n, (Q j).1
noncomputable def digit (Q : Bases) (x : ℝ) (j : ℕ) : ℕ :=
  (⌊(prodBase Q (j+1) : ℝ) * x⌋ % (Q j).1).toNat
noncomputable def occurrences (Q : Bases) (x : ℝ) {k : ℕ} (B : Fin k → ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun j => ∀ i : Fin k, digit Q x (j + i.val) = B i).card
noncomputable def expected (Q : Bases) (x : ℝ) {k : ℕ} (B : Fin k → ℕ) (n : ℕ) : ℝ := by
  classical
  exact ∑ j ∈ Finset.range n,
    (if ∀ i : Fin k, B i < digit Q x (j + i.val + 2) then 1 else 0) /
      (∏ i : Fin k, ((Q (j + i.val)).1 : ℝ))
def Normal (Q : Bases) (x : ℝ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ B : Fin k → ℕ,
    Tendsto (expected Q x B) atTop atTop →
    Tendsto (fun n => (occurrences Q x B n : ℝ) / expected Q x B n) atTop (𝓝 1)
noncomputable def intervalCount (Q : Bases) (x u v : ℝ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun j =>
    Int.fract ((prodBase Q (j+1) : ℝ) * x) ∈ Set.Ico u v).card
def DistributionNormal (Q : Bases) (x : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
    Tendsto (fun n => (intervalCount Q x u v n : ℝ) / (n : ℝ)) atTop (𝓝 (v-u))
theorem main : MeasurableSet {Q : Bases | {x : ℝ | Normal Q x} = {x : ℝ | DistributionNormal Q x}} := by
  sorry
end OMA.S_mo_506545

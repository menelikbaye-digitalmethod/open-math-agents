import Mathlib

/-!
# Benford law for lower-dimensional frames of unrestricted box fragmentation

Source: https://arxiv.org/abs/2308.07404
Credit: @marcusbuffett

Conjectures 1.11 and 1.12 for the independent uniform cuts used in Section 3.
Every box is cut once in each coordinate, and each cut of an existing piece
uses a fresh independent uniform ratio. An iteration therefore has (2^m)
children. A lower-dimensional frame measures the sum of the (d)-face volumes.
The common multiplicity of congruent faces is included below.

The two moments are specified by conditioning on one full iteration of cuts.
Within an iteration the child size vectors are correlated. The future
fragmentations of distinct children are independent conditional on the cuts.
-/

open MeasureTheory Filter Topology
open scoped BigOperators

namespace OMA.S_arxiv_2308_07404

abbrev Sides (m : ℕ) := Fin m → ℝ
abbrev Child (m : ℕ) := Fin m → Bool
abbrev Cuts (m : ℕ) := (Fin m × Child m) → ℝ

noncomputable def uniformCut : Measure ℝ := volume.restrict (Set.Ioo 0 1)

noncomputable def cutLaw (m : ℕ) : Measure (Cuts m) := Measure.pi fun _ => uniformCut

def cutIndex {m : ℕ} (b : Child m) (i : Fin m) : Fin m × Child m :=
  (i, fun j => if j < i then b j else false)

def childFactors {m : ℕ} (p : Cuts m) (b : Child m) : Sides m :=
  fun i => if b i then p (cutIndex b i) else 1 - p (cutIndex b i)

def childSides {m : ℕ} (x : Sides m) (p : Cuts m) (b : Child m) : Sides m :=
  fun i => x i * childFactors p b i

noncomputable def frameVolume {m : ℕ} (d : ℕ) (x : Sides m) : ℝ :=
  2 ^ (m - d) * ∑ s ∈ Finset.univ.powersetCard d, ∏ i ∈ s, x i

noncomputable def observation {m : ℕ} (d : ℕ) (s : ℝ) (x : Sides m) : ℝ :=
  if Int.fract (Real.logb 10 (frameVolume d x)) ≤ Real.logb 10 s
  then 1 - Real.logb 10 s else -Real.logb 10 s

noncomputable def mean {m : ℕ} (g : Sides m → ℝ) : ℕ → Sides m → ℝ
  | 0, x => g x
  | n + 1, x =>
    ∫ p, (∑ b : Child m, mean g n (childSides x p b)) / (2 : ℝ) ^ m ∂cutLaw m

noncomputable def squareMean {m : ℕ} (g : Sides m → ℝ) : ℕ → Sides m → ℝ
  | 0, x => g x ^ 2
  | n + 1, x =>
    ∫ p, (∑ b : Child m, ∑ c : Child m,
      if b = c then squareMean g n (childSides x p b)
      else mean g n (childSides x p b) * mean g n (childSides x p c)) /
      ((2 : ℝ) ^ m) ^ 2 ∂cutLaw m

theorem main :
    ∀ (m d : ℕ), 0 < d → d < m →
    ∀ (x : Sides m), (∀ i, 0 < x i) →
    ∀ s : ℝ, 1 ≤ s → s < 10 →
      Tendsto (fun n => mean (observation d s) n x) atTop (𝓝 0) ∧
      Tendsto (fun n => squareMean (observation d s) n x -
        (mean (observation d s) n x) ^ 2) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2308_07404

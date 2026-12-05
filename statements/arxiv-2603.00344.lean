import Mathlib

/-!
# The exponent constant for annealed Galton–Watson return probabilities

Remark 1.2(v) of https://arxiv.org/abs/2603.00344 asks for matching
asymptotic constants in (1.5) and (1.6), at the root and at even times.
-/

namespace OMA.S_arxiv_2603_00344

open MeasureTheory

abbrev Vertex := List ℕ
abbrev Offspring := Vertex → ℕ

def present (offspring : Offspring) : Vertex → Prop
  | [] => True
  | j :: parent => present offspring parent ∧ j < offspring parent

def survives (offspring : Offspring) : Prop :=
  ∀ depth : ℕ, ∃ v : Vertex, v.length = depth ∧ present offspring v

def neighbors (offspring : Offspring) (v : Vertex) : Finset Vertex :=
  let children := (Finset.range (offspring v)).image (fun j => j :: v)
  match v with
  | [] => children
  | _ :: parent => insert parent children

noncomputable def returnFrom (offspring : Offspring) : ℕ → Vertex → ℝ
  | 0, v => if v = [] then 1 else 0
  | t + 1, v =>
      let nbrs := neighbors offspring v
      (∑ w ∈ nbrs, returnFrom offspring t w) / nbrs.card

noncomputable def treeLaw (μ : PMF ℕ) : Measure Offspring :=
  Measure.infinitePi (fun _ : Vertex => μ.toMeasure)

noncomputable def annealedReturn (μ : PMF ℕ) (t : ℕ) : ℝ :=
  let law := treeLaw μ
  let infiniteTrees : Set Offspring := {o | survives o}
  (∫ o, returnFrom o t [] ∂(law.restrict infiniteTrees)) / (law infiniteTrees).toReal

theorem main :
    ∀ μ : PMF ℕ,
      (∑' k : ℕ, (k : ENNReal) * μ k) < ⊤ →
      1 < (∑' k : ℕ, (k : ENNReal) * μ k) →
      (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
      ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto
          (fun n : ℕ =>
            -Real.log (annealedReturn μ (2 * n)) / (2 * (n : ℝ)) ^ ((1 : ℝ) / 3))
          Filter.atTop (nhds c) := by
  sorry

end OMA.S_arxiv_2603_00344

import Mathlib

/-!
# Strict separation of contact-process thresholds on the lattice

Fernley and Jacob, Section 1, https://arxiv.org/abs/2609.09972.
The open comparison concerns the nearest-neighbor process on the
integer lattice. Following the paper's graphical duality description,
the upper invariant infection consists of all starting sites whose
single-source infections survive in the same graphical environment.
-/

namespace OMA.S_arxiv_2609_09972

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

abbrev Site (d : ℕ) := Fin d → ℤ

def Nearest {d : ℕ} (x y : Site d) : Prop :=
  (∑ i : Fin d, (x i - y i).natAbs) = 1

abbrev DirectedEdge (d : ℕ) := {e : Site d × Site d // Nearest e.1 e.2}

abbrev Mark (d : ℕ) := Site d ⊕ DirectedEdge d

/-- Independent exponential interarrival times, indexed by clock and arrival. -/
abbrev Clocks (d : ℕ) := (Mark d × ℕ) → ℝ

noncomputable def clockLaw (d : ℕ) : Measure (Clocks d) :=
  Measure.infinitePi (fun _ : Mark d × ℕ => expMeasure 1)

noncomputable def arrival {d : ℕ} (w : Clocks d) (mark : Mark d) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), w (mark, j)

noncomputable def arrowTime {d : ℕ} (w : Clocks d) (r : ℝ≥0)
    (e : DirectedEdge d) (k : ℕ) : ℝ :=
  arrival w (Sum.inr e) k / (r : ℝ)

/-- Infection paths wait across intervals without recoveries and jump
along the directed infection arrows. -/
inductive Reaches {d : ℕ} (w : Clocks d) (r : ℝ≥0) (origin : Site d) : Site d → ℝ → Prop
  | start : Reaches w r origin origin 0
  | wait {v : Site d} {s t : ℝ} :
      Reaches w r origin v s → s ≤ t →
        (∀ k, arrival w (Sum.inl v) k ∉ Set.Ioc s t) →
        Reaches w r origin v t
  | jump (e : DirectedEdge d) (k : ℕ) :
      0 < r → Reaches w r origin e.val.1 (arrowTime w r e k) →
        Reaches w r origin e.val.2 (arrowTime w r e k)

def Survives {d : ℕ} (w : Clocks d) (r : ℝ≥0) (v : Site d) : Prop :=
  ∀ t : ℕ, ∃ x : Site d, Reaches w r v x (t : ℝ)

/-- By local finiteness, an infinite cluster at the origin is equivalent
to simple paths of every finite length within the surviving sites. -/
def OriginPercolates {d : ℕ} (w : Clocks d) (r : ℝ≥0) : Prop :=
  ∀ n : ℕ, ∃ path : Fin (n + 1) → Site d,
    path 0 = 0 ∧ Function.Injective path ∧ (∀ i, Survives w r (path i)) ∧
    ∀ i j, i.val + 1 = j.val → Nearest (path i) (path j)

noncomputable def survivalThreshold (d : ℕ) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | ∃ r : ℝ≥0, x = (r : ℝ≥0∞) ∧
    clockLaw d {w | Survives w r (0 : Site d)} = 0}

noncomputable def percolationThreshold (d : ℕ) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | ∃ r : ℝ≥0, x = (r : ℝ≥0∞) ∧
    clockLaw d {w | OriginPercolates w r} = 0}

theorem main : ∀ d : ℕ, 2 ≤ d → survivalThreshold d < percolationThreshold d := by
  sorry

end OMA.S_arxiv_2609_09972

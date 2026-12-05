import Mathlib

/-!
# Zero-One law for Hamiltonian path subgraphs of Hamming Distance Graphs?

Source: https://mathoverflow.net/questions/338603
Credit: @priit2000

The first two questions ask for limiting probabilities as the sample size
tends to infinity. We state their proposed values. For a random path count,
superpolynomial growth with probability tending to one means exceeding every
fixed polynomial scale with probability tending to one. The final question
asks for a threshold strictly below one in the exponent parameter.
-/

namespace OMA.S_mo_338603

open Filter
open scoped Topology

abbrev Vertex (d : ℕ) := Fin d → Bool

/-- The strict Hamming distance cutoff, with a real exponent. -/
def Adj {d : ℕ} (α β : ℝ) (v w : Vertex d) : Prop :=
  0 < hammingDist v w ∧ (hammingDist v w : ℝ) < β * (d : ℝ) ^ α

/-- An ordering of exactly the vertices of the sampled subset gives an
oriented Hamilton path precisely when every consecutive pair is adjacent. -/
def pathOrdering {d : ℕ} (α β : ℝ) (s : Finset (Vertex d))
    (p : Fin s.card ≃ ↥s) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < s.card),
    Adj α β (p ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩).val (p ⟨i + 1, hi⟩).val

/-- For two or more vertices reversal pairs the two distinct ordered
traversals of each undirected path. The empty and singleton orderings
are each fixed by reversal. -/
noncomputable def pathCount {d : ℕ} (α β : ℝ) (s : Finset (Vertex d)) : ℕ :=
  let oriented := Nat.card {p : Fin s.card ≃ ↥s // pathOrdering α β s p}
  if s.card ≤ 1 then oriented else oriented / 2

/-- Probability of at least `t` paths in the subgraph induced by a uniform
`n`-element subset. The dimension growth hypothesis ensures that samples
exist for all sufficiently large `n`. -/
noncomputable def pathProbability (α β : ℝ) (d n t : ℕ) : ℝ := by
  classical
  let samples := (Finset.univ : Finset (Vertex d)).powersetCard n
  exact ((samples.filter fun s ↦ t ≤ pathCount α β s).card : ℝ) / samples.card

/-- The dimension sequence satisfies `d(n) = ω(log n)`. -/
def growsFasterThanLog (d : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ ↦ (d n : ℝ) / Real.log (n : ℝ)) atTop atTop

/-- A threshold strictly inside the allowed exponent range at fixed
dimension growth and fixed β. Its value at the threshold is unspecified. -/
def hasInteriorThreshold (d : ℕ → ℕ) (β : ℝ) : Prop :=
  ∃ a ∈ Set.Ioo (0 : ℝ) 1,
    (∀ α ∈ Set.Ioo (0 : ℝ) a,
      Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 0)) ∧
    (∀ α ∈ Set.Ioc a 1,
      Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 1))

/-- Proposed answers to the three questions. In the second limit, the
exponent is an arbitrary fixed positive integer. In the phase with limit
one this is equivalent, by diagonalization, to a deterministic exponent
tending to infinity for which the corresponding probability tends to one. -/
theorem main :
    ∀ (d : ℕ → ℕ), growsFasterThanLog d →
    ∀ β ∈ Set.Ioc (0 : ℝ) 1,
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        let q : ℝ := if α = 1 ∧ 1 / 2 ≤ β then 1 else 0
        Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 q) ∧
        ∀ C : ℕ, 0 < C →
          Tendsto (fun n ↦ pathProbability α β (d n) n (n ^ C)) atTop (𝓝 q)) ∧
      ¬hasInteriorThreshold d β := by
  sorry

end OMA.S_mo_338603

import Mathlib

/-!
# Maximum fractional chromatic number of a 4-regular triangle-free graph (updated)

Source: https://mathoverflow.net/questions/123918
Credit: @CrimsonSithria

The source asks how large the fractional chromatic number of a triangle-free graph of maximum
degree at most `4` can be. Its best lower bound is `13/4`, attained by a 13-vertex graph, and
it asks whether the upper bound `7/2` can be improved. Later literature records the natural
sharp conjecture: the supremum is exactly `13/4` (see Tianjiao Dai's 2023 thesis, Chapter 3,
and the 5 October 2023 GALaC seminar abstract, which reports the improved upper bound
`3.4663` while noting the conjectured value `3.25`).

Modelling choices:
* Despite the title's abbreviation “4-regular”, the body of the question says maximum degree
  at most `4`; `main` uses that stated class.
* Graphs are finite simple graphs. Since every finite graph can be relabelled, the supremum is
  taken over graphs on `Fin n` for `n : ℕ`.
* The source calls the extremal value a maximum, but it is not known to be attained. It is
  therefore formalized as a supremum `z`.
* Mathlib does not currently provide the fractional chromatic number, so fractional colourings
  are defined here. A fractional colouring assigns nonnegative real weights to independent
  sets so that every vertex is covered by total weight at least `1`; the fractional chromatic
  number is the infimum of the total weights.
-/

namespace OMA.S_mo_123918

/-- `w` is a fractional colouring of `G`: nonnegative weights supported on independent sets,
covering every vertex with total weight at least `1`. -/
structure IsFractionalColoring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  indep : ∀ S, w S ≠ 0 → G.IsIndepSet (S : Set V)
  cover : ∀ v, 1 ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S), w S

/-- The fractional chromatic number of a finite graph. -/
noncomputable def fractionalChromaticNumber {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  sInf {t | ∃ w : Finset V → ℝ, IsFractionalColoring G w ∧ ∑ S, w S = t}

/-- The supremum of fractional chromatic numbers of finite triangle-free graphs with maximum
degree at most `4`. -/
noncomputable def z : ℝ :=
  sSup {r : ℝ | ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
    G.CliqueFree 3 ∧ G.maxDegree ≤ 4 ∧ fractionalChromaticNumber G = r}

/-- The sharp form of the extremal problem: the supremum is `13/4`. -/
theorem main : z = 13 / 4 := by
  sorry

end OMA.S_mo_123918

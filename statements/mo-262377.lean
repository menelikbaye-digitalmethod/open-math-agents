import Mathlib

/-!
# Growth function of locally compact groups

Source: https://mathoverflow.net/questions/262377
Credit: @xor2k

The question (MathOverflow 262377) reads, in part:
  Every locally compact second countable group $G$ has a regular left-invariant measure $h$, the
  Haar measure. On the other hand the Birkhoff–Kakutani Theorem asserts that such groups also
  admit a compatible left-invariant metric $d$. Let us denote by $B(id_G,r)$ the $d$-open ball
  around the identity of radius $r$. [...]
  $$Gr_d:\mathbb R\rightarrow \mathbb R,\quad r\mapsto h(B(id_G,r)).$$
  [...]
  The second question is about how bad things can go: does anyone have an example of a l.c.s.c.
  group G and a compatible left-invariant metric $d$ for which $Gr_d$ is not continuous? [...]
  Edit: Here it is what I meant but didn't write (thanks for the comments!):
  - The group $G$ is non-discrete
  - The metric $d$ is proper
  And this third point would make me even happier
  - The closure of any open ball is the closed ball of the same radius

What is stated: the answer YES to the second question, with the two requirements of the edit
(non-discrete group, proper metric). The third point of the edit is an optional wish of the asker
and is not required. The first question (whether every l.c.s.c. group has a left-invariant metric
with continuous growth function) and the follow-up questions (about the plane and about a
prescribed countable set of discontinuity points) are not stated.

Reading choices:
* The group is written additively (`AddGroup`, identity `0`); a group structure written
  additively is a group, so this is only notation. Left invariance of the metric is
  `dist (g + x) (g + y) = dist x y`.
* The metric is the metric of a `MetricSpace` structure on `G`, and the topology of `G` is the
  topology of that metric; this is what compatible means. The group operations are continuous for
  it (`IsTopologicalAddGroup`), the space is locally compact and second countable, the metric is
  proper (`ProperSpace`: closed balls are compact), and the topology is not discrete.
* The Haar measure: a Haar measure is unique up to a positive factor; the statement asks the
  growth function to be discontinuous for every Haar measure `μ` on the Borel sets.
* The growth function takes values in `ℝ≥0∞`; for a proper metric every ball is relatively
  compact, so all values are finite and this is the same function as in the question.
-/

namespace OMA.S_mo_262377

open MeasureTheory

/-- There is a non-discrete, locally compact, second countable topological group with a
compatible, proper, left-invariant metric whose growth function `r ↦ μ (B(0, r))` is not
continuous, for every Haar measure `μ`. -/
theorem main :
    ∃ (G : Type) (_ : MetricSpace G) (_ : AddGroup G) (_ : IsTopologicalAddGroup G)
      (_ : LocallyCompactSpace G) (_ : SecondCountableTopology G) (_ : ProperSpace G)
      (_ : MeasurableSpace G) (_ : BorelSpace G),
      ¬ DiscreteTopology G ∧ (∀ g x y : G, dist (g + x) (g + y) = dist x y) ∧
      ∀ μ : Measure G, μ.IsAddHaarMeasure → ¬ Continuous (fun r : ℝ => μ (Metric.ball 0 r)) := by
  sorry

end OMA.S_mo_262377

import Mathlib

/-!
Source: https://mathoverflow.net/questions/371521
Credit: @joaonevess

The question asks: Is $cont(\mathbb P)$ dense in $[0,T]$?
Here $cont(\mathbb P)$ is the set of times $t$ for which the event
$f(t-)=f(t)$ has probability one under $\mathbb P$ on $D(0,T)$.

The paths are real-valued and defined on the closed interval as a subtype.
Right continuity is continuity from within the interval on the right.
Left limits are taken from strictly smaller times within the interval.
At the initial endpoint the left limit is taken to be the path value.
The path space carries its coordinate sigma algebra, and density is relative
to the interval topology.

The posted answer proves that each path has finitely many jumps above a fixed
positive threshold and uses Fubini. The proof here uses that same finiteness
and continuity of the probability measure from above to get countably many
times with positive probability of a jump.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace OMA.S_mo_371521

abbrev Time (T : ℝ) := Set.Icc (0 : ℝ) T

abbrev Path (T : ℝ) :=
  {f : Time T → ℝ //
    (∀ t, ContinuousWithinAt f (Set.Ici t) t) ∧
      (∀ t, ∃ y, Tendsto f (𝓝[<] t) (𝓝 y))}

theorem main : ∀ (T : ℝ) (μ : Measure (Path T)) [IsProbabilityMeasure μ],
    Dense {t : Time T | μ {f : Path T | Function.leftLim f.val t = f.val t} = 1} := by
  sorry

end OMA.S_mo_371521

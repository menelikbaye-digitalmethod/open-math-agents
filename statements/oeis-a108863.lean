import Mathlib

/-!
# Dyck paths containing exactly one UUUD

Sources: https://oeis.org/A108863, https://oeis.org/A001006 and https://oeis.org/A001651.

An ascent of length at least three contributes exactly one occurrence at
its last three upsteps and following downstep. If the initial ascent has
length k, its k successive first descents separate k independent Dyck
subpaths, of total semilength n-k. A downstep separates each subpath
from the previous one, so this decomposition creates no extra occurrence.

The sequence short counts paths with no long ascent. Their initial
ascent has length zero (the empty path), one or two, giving the first
recursion. Its generating function is the Motzkin series M. The forest
recursion counts an arbitrary ordered list of such subpaths, each one
accompanied by one initial upstep and its matched downstep. Forests
with at most two members are counted by short. For a single long ascent,
either it is the initial ascent (forest minus short), or it lies in the
only child or in one of two children. This gives a, with empty-path count 0.

The Motzkin transform in this conjecture substitutes t=x*M(x) in the
input generating function. The positive numbers not divisible by three
are 3j+1,3j+2 for j=0,1,..., so their series starting at power zero is
(1+t+t^2)/((1-t)^2*(1+t)). The three prefixed zeros contribute t^3.
The denominator has constant coefficient one, hence the displayed identity
is equivalent coefficient by coefficient to the full transform conjecture.
-/

namespace OMA.S_oeis_a108863

def short : ℕ → ℤ
  | 0 => 1
  | n+1 => short n + ∑ i : Fin n, short i.val * short (n-1-i.val)
termination_by n => n
decreasing_by all_goals omega

def forest : ℕ → ℤ
  | 0 => 1
  | n+1 => ∑ i : Fin (n+1), short i.val * forest (n-i.val)
termination_by n => n
decreasing_by all_goals omega

def a : ℕ → ℤ
  | 0 => 0
  | n+1 => forest (n+1) - short (n+1) + a n +
      2 * ∑ i : Fin n, short i.val * a (n-1-i.val)
termination_by n => n
decreasing_by all_goals omega

noncomputable def M : PowerSeries ℤ := PowerSeries.mk short
noncomputable def t : PowerSeries ℤ := M * PowerSeries.X
noncomputable def A : PowerSeries ℤ := PowerSeries.mk a

theorem main : A * (1-t)^2 * (1+t) = t^3 * (1+t+t^2) := by
  sorry

end OMA.S_oeis_a108863

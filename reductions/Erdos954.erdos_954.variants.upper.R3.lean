import FormalConjectures.ErdosProblems.«954»
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Support

/-!
# Rosen's sequence: compactness and a continuum convolution inequality

Let `R(x)` be the pair count in the target. The scaled counting measures place
mass `1/√N` at every positive selected term divided by `N`. This separates the
arithmetic question of identifying their subsequential limits from a question
about convolution of locally finite measures on the nonnegative real line.

The short-interval bound that motivates the measure hypothesis is as follows.
An interval `(u,v]` of length at most `4^d` contains at most `8 * 2^d` selected
terms. It suffices to take `v` selected, so `R(v)=v` and `R(u)≥u`. For
`t=4^(d-1)`, pair the selected terms in `(u,v-t]` with every positive selected
term at most `t`. Those sums lie in `(u,v]`, with multiplicity at most two per
unordered pair. There are at least `2^(d-1)` available small terms, since the
first `m` positive terms are at most `m²`. Thus the first part contains at
most `8 * 2^(d-1)` terms, and the last `t` integers use the induction bound.
In particular, weak limits of the scaled counting measures have no atoms and
satisfy the stated square-root bound, with constant `16`.

For the compactness step, the local counts give locally uniform subsequential
convergence of the interpolated distribution functions. The square-root
bound makes the boundary of each pair-sum region null for the product of the
limiting measures. The zero-index pairs and diagonal pairs contribute only
`O(√N)` on bounded scaled intervals. The inequality `R(x)≥x` therefore passes
to the limit. At any point in the support of the limiting measure, selected
terms approach it along the same scales, and their exact resets `R(v)=v`
give equality there.
-/

-- Credit: @jangsa

open Filter MeasureTheory
open scoped Topology NNReal

namespace OMA.R_Erdos954_erdos_954_variants_upper_R3

/-- Continuum inequality under the local bound and the reset condition. -/
def H1 : Prop :=
  ∀ μ : Measure ℝ≥0,
    let pairMass := fun x : ℝ≥0 =>
      ((μ.prod μ).real {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ x}) / 2
    IsLocallyFiniteMeasure μ → μ {0} = 0 →
    (∀ x y : ℝ≥0, x ≤ y → μ.real (Set.Ioc x y) ≤ 16 * Real.sqrt ((y : ℝ) - x)) →
    (∀ x : ℝ≥0, (x : ℝ) ≤ pairMass x) →
    (∀ x ∈ μ.support, pairMass x = (x : ℝ)) → pairMass 1 ≤ 1

/-- Identification of cluster limits for the scaled pair counts. -/
def H2 : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    ∃ (j : ℕ → ℕ) (μ : Measure ℝ≥0),
      let pairMass := fun x : ℝ≥0 =>
        ((μ.prod μ).real {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ x}) / 2
      Tendsto j atTop atTop ∧ IsLocallyFiniteMeasure μ ∧ μ {0} = 0 ∧
      (∀ x y : ℝ≥0, x ≤ y → μ.real (Set.Ioc x y) ≤ 16 * Real.sqrt ((y : ℝ) - x)) ∧
      (∀ x : ℝ≥0, (x : ℝ) ≤ pairMass x) ∧
      (∀ x ∈ μ.support, pairMass x = (x : ℝ)) ∧
      Tendsto (fun k : ℕ => (Erdos954.solutionCount (n (j k)) : ℝ) / (n (j k) : ℝ))
        atTop (𝓝 (pairMass 1))

theorem main : H1 → H2 → type_of% @Erdos954.erdos_954.variants.upper := by
  intro hShape hLimit ε hε
  rw [eventually_atTop]
  by_contra! hFailure
  choose n hn hLarge using fun k : ℕ => hFailure (k + 1)
  have hn' : Tendsto n atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (eventually_ge_atTop k).mono fun i hi => le_trans (by omega) (hn i)
  obtain ⟨j, μ, hj, hFin, h0, hLocal, hLower, hReset, hConverges⟩ := hLimit n hn'
  have hUpper := hShape μ hFin h0 hLocal hLower hReset
  have hEvery : ∀ᶠ k : ℕ in atTop,
      1 + ε ≤ (Erdos954.solutionCount (n (j k)) : ℝ) / (n (j k) : ℝ) := by
    refine Eventually.of_forall fun k => ?_
    have hposNat : 0 < n (j k) := by have := hn (j k); omega
    have hpos : (0 : ℝ) < n (j k) := by exact_mod_cast hposNat
    exact (le_div_iff₀ hpos).mpr (hLarge (j k)).le
  have hLowerLimit := ge_of_tendsto hConverges hEvery
  linarith

end OMA.R_Erdos954_erdos_954_variants_upper_R3

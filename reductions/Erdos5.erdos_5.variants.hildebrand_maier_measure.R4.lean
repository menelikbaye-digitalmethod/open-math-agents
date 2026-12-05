import FormalConjectures.ErdosProblems.«5»
import Mathlib

/-!
# Erdős Problem 5: linear measure of the limit points, from Merikoski's four-shift theorem

Target: there is c > 0 with lambda(S cap [0,T]) >= c T for all sufficiently large T, where
S = limitPointSet is the set of finite limit points of the normalised prime gaps.

The reduction splits the theorem into two real statements.

H1 is Merikoski's four-shift theorem [Me20, Theorem 1]: for any four reals
beta_1 <= beta_2 <= beta_3 <= beta_4, some difference beta_j - beta_i (i < j) is a limit point.
It is the published analytic core; it also implies the nine-shift theorem of
[BFM16, Theorem 1.1] by taking four of the nine points.

H2 is a purely combinatorial packing step: if 3 * lambda(S cap [0,T]) < T, then [0,T] contains
four strictly increasing points with all pairwise differences outside S. It is proved by the
left-greedy argument already merged as H1 of the R1 reduction: take a point x near the left end
of the remaining set, discard a small interval of length eps together with the forbidden
translate x + (S cap [0,T]) of measure lambda(S cap [0,T]), and iterate three times.

main: if lambda(S cap [0,T]) were < T/3, H2 would give four points in [0,T] whose pairwise
differences avoid S, contradicting H1. Hence lambda(S cap [0,T]) >= T/3 for every T > 0, which
is the target with c = 1/3 (the constant of [Me20, Corollary 2]). No primes enter the argument
after H1.

Credit: @joe-salamy. H2 is the same left-greedy packing as selectPoint and pack in the merged
reduction Erdos5.erdos_5.variants.hildebrand_maier_measure.R1 by @marcusbuffett.
-/

open Filter MeasureTheory Real Set Erdos5
open scoped Topology

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4

/-- [Me20, Theorem 1]: for four reals beta_1 <= beta_2 <= beta_3 <= beta_4, at least one of the
differences beta_j - beta_i with i < j belongs to the set of limit points of the normalised
prime gaps. -/
def H1 : Prop := ∀ β : Fin 4 → ℝ, Monotone β →
    ∃ i j, i < j ∧ β j - β i ∈ limitPointSet

/-- Four-point packing: a set S meeting [0,T] in measure less than T/3 leaves room for four
strictly increasing points of [0,T] whose pairwise differences all avoid S. -/
def H2 : Prop := ∀ (S : Set ℝ) (T : ℝ), 0 < T →
    3 * volume.real (S ∩ Icc 0 T) < T →
    ∃ β : Fin 4 → ℝ, (∀ i, β i ∈ Icc 0 T) ∧ StrictMono β ∧
      ∀ i j, i < j → β j - β i ∉ S

theorem main : H1 → H2 → type_of% @Erdos5.erdos_5.variants.hildebrand_maier_measure := by
  intro h1 h2
  refine ⟨1/3, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hfin : volume (limitPointSet ∩ Icc 0 T) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).2
  by_contra hcon
  have hlt : volume.real (limitPointSet ∩ Icc 0 T) < (1/3)*T := not_le.mp hcon
  have h3 : 3 * volume.real (limitPointSet ∩ Icc 0 T) < T := by linarith
  obtain ⟨β, hβ, hmono, hav⟩ := h2 limitPointSet T hT h3
  obtain ⟨i, j, hij, hmem⟩ := h1 β hmono.monotone
  exact hav i j hij hmem

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4

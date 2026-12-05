import FormalConjectures.ErdosProblems.«218»

/-! Reduce the density to cancellation of a clipped gap difference and a near-tie estimate. -/

-- Reduction Erdos218.erdos_218.variants.le.R1 of Erdős Problem 218
-- Credit: @perturbedmuffin

namespace OMA.R_Erdos218_erdos_218_variants_le_R1

open Filter Finset
open scoped Topology BigOperators

/-- The antisymmetric clipped gap statistic has vanishing mean. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ n ∈ range N, max (-1) (min 1
      (((primeGap (n + 1) : ℝ) - primeGap n) / Real.sqrt (Real.log N)))) / N)
    atTop (𝓝 (0 : ℝ))

open Classical in
/-- Adjacent gaps differing by at most the square root of log N have density zero.
For primes up to X, cut off gaps at (log X)^(4/3) using the total length of the gaps.
Only O((log X)^(11/6)) pairs of short gaps remain in the near-diagonal strip, so a
uniform upper-bound sieve for prime triples suffices. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    (((range N).filter fun n =>
      |(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log N)).card : ℝ) / N)
    atTop (𝓝 0)

private theorem scoreBounds (d w : ℝ) (hw : 0 < w) :
    let center := (1 + max (-1) (min 1 (d / w))) / 2
    let near : ℝ := if |d| ≤ w then 1 else 0
    let hit : ℝ := if 0 ≤ d then 1 else 0
    center - near ≤ hit ∧ hit ≤ center + near := by
  dsimp only
  by_cases hn : |d| ≤ w
  · have hlo : -1 ≤ max (-1) (min 1 (d / w)) := le_max_left _ _
    have hhi : max (-1) (min 1 (d / w)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    simp only [if_pos hn]
    split <;> constructor <;> linarith
  · simp only [if_neg hn, sub_zero, add_zero]
    by_cases hsign : 0 ≤ d
    · have hdiv : 1 ≤ d / w := (le_div_iff₀ hw).mpr (by
        have hd : w < d := by simpa [abs_of_nonneg hsign] using lt_of_not_ge hn
        simpa using hd.le)
      norm_num [hsign, min_eq_left hdiv, max_def]
    · have hd : d < 0 := lt_of_not_ge hsign
      have hdiv : d / w ≤ -1 := (div_le_iff₀ hw).mpr (by
        have habs := lt_of_not_ge hn
        rw [abs_of_neg hd] at habs
        linarith)
      have hone : d / w ≤ 1 := hdiv.trans (by norm_num)
      norm_num [hsign, min_eq_right hone, max_eq_left hdiv]

private theorem sumIndicator (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ range N, (if P n then (1 : ℝ) else 0)) = ((range N).filter P).card := by
  rw [← sum_filter]
  simp

private theorem density_eq_sum (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Set.partialDensity {n | P n} Set.univ N =
      (∑ n ∈ range N, (if P n then (1 : ℝ) else 0)) / N := by
  have hs : (({n | P n} ∩ Set.univ) ∩ Set.Iio N) = ↑((range N).filter P) := by
    ext n
    simp [and_comm]
  have hu : (Set.univ ∩ Set.Iio N : Set ℕ) = ↑(range N) := by
    ext n
    simp
  rw [Set.partialDensity, hs, hu, Set.ncard_coe_finset, Set.ncard_coe_finset,
    card_range, sumIndicator]

theorem main : H1 → H2 → type_of% @Erdos218.erdos_218.variants.le := by
  classical
  intro hScore hNear
  unfold H1 at hScore
  unfold H2 at hNear
  unfold Set.HasDensity
  let d := fun n : ℕ => (primeGap (n + 1) : ℝ) - primeGap n
  let w := fun N : ℕ => Real.sqrt (Real.log N)
  let score := fun N n => max (-1) (min 1 (d n / w N))
  let center := fun N => (1 + (∑ n ∈ range N, score N n) / (N : ℝ)) / 2
  let near := fun N => (((range N).filter fun n => |d n| ≤ w N).card : ℝ) / (N : ℝ)
  have hCenter : Tendsto center atTop (𝓝 (1 / 2)) := by
    simpa [center, score, d, w] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hScore).div_const 2
  change Tendsto near atTop (𝓝 0) at hNear
  have hLower : Tendsto (fun N => center N - near N) atTop (𝓝 (1 / 2)) := by
    simpa using hCenter.sub hNear
  have hUpper : Tendsto (fun N => center N + near N) atTop (𝓝 (1 / 2)) := by
    simpa using hCenter.add hNear
  have hBounds : ∀ᶠ N : ℕ in atTop,
      center N - near N ≤ Set.partialDensity {n | primeGap n ≤ primeGap (n + 1)} Set.univ N ∧
      Set.partialDensity {n | primeGap n ≤ primeGap (n + 1)} Set.univ N ≤ center N + near N := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hN0 : (0 : ℝ) < N := by linarith
    have hw : 0 < w N := Real.sqrt_pos.mpr (Real.log_pos hN1)
    let c := fun n => (1 + score N n) / 2
    let e := fun n => if |d n| ≤ w N then (1 : ℝ) else 0
    let i := fun n => if primeGap n ≤ primeGap (n + 1) then (1 : ℝ) else 0
    have hPoint (n : ℕ) : c n - e n ≤ i n ∧ i n ≤ c n + e n := by
      have hsign : 0 ≤ d n ↔ primeGap n ≤ primeGap (n + 1) := by
        dsimp [d]
        rw [sub_nonneg, Nat.cast_le]
      simpa only [c, e, i, score, hsign] using scoreBounds (d n) (w N) hw
    have hlo := sum_le_sum (fun n (_ : n ∈ range N) => (hPoint n).1)
    have hhi := sum_le_sum (fun n (_ : n ∈ range N) => (hPoint n).2)
    rw [sum_sub_distrib] at hlo
    rw [sum_add_distrib] at hhi
    have hSumC : (∑ n ∈ range N, c n) = ((N : ℝ) + ∑ n ∈ range N, score N n) / 2 := by
      dsimp only [c]
      rw [← sum_div, sum_add_distrib]
      simp
    have hc : (∑ n ∈ range N, c n) / (N : ℝ) = center N := by
      rw [hSumC]
      dsimp only [center]
      field_simp [ne_of_gt hN0] <;> ring
    have he : (∑ n ∈ range N, e n) / (N : ℝ) = near N := by
      rw [show (∑ n ∈ range N, e n) = _ from sumIndicator N (fun n => |d n| ≤ w N)]
    have hi := density_eq_sum N (fun n => primeGap n ≤ primeGap (n + 1))
    change _ = (∑ n ∈ range N, i n) / (N : ℝ) at hi
    have hlo' := div_le_div_of_nonneg_right hlo hN0.le
    have hhi' := div_le_div_of_nonneg_right hhi hN0.le
    rw [sub_div, hc, he, ← hi] at hlo'
    rw [add_div, hc, he, ← hi] at hhi'
    exact ⟨hlo', hhi'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
    (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)

end OMA.R_Erdos218_erdos_218_variants_le_R1

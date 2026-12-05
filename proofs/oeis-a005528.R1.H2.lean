import OMAReductions.R_oeis_a005528_R1
import Mathlib

/-! Inversion of a positive density: if `count p N / N → L > 0`, then the set is infinite, the
`n`-th member `m = nth p (n - 1)` satisfies `count p (m + 1) = n`, so `n / (m + 1) → L`, hence
`(m + 1) / n → 1 / L` and `m / n → 1 / L`. -/

namespace OMA.Step_oeis_a005528_R1_H2

open Filter

theorem inv_density (p : ℕ → Prop) [DecidablePred p] (L : ℝ) (hL : 0 < L)
    (h : Tendsto (fun N : ℕ => (Nat.count p N : ℝ) / N) atTop (nhds L)) :
    Tendsto (fun n : ℕ => (Nat.nth p (n - 1) : ℝ) / n) atTop (nhds (1 / L)) := by
  have hinf : (setOf p).Infinite := by
    intro hfin
    have hb : ∀ N : ℕ, (Nat.count p N : ℝ) ≤ hfin.toFinset.card := fun N => by
      exact_mod_cast Nat.count_le_card hfin N
    have h0 : Tendsto (fun N : ℕ => (Nat.count p N : ℝ) / N) atTop (nhds 0) := by
      have hB : Tendsto (fun N : ℕ => (hfin.toFinset.card : ℝ) / N) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) hB
      exact div_le_div_of_nonneg_right (hb N) (Nat.cast_nonneg _)
    have := tendsto_nhds_unique h h0
    linarith
  have hmono : StrictMono (Nat.nth p) := Nat.nth_strictMono hinf
  have hm_top : Tendsto (fun n : ℕ => Nat.nth p (n - 1) + 1) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => Nat.nth p (n - 1)) atTop atTop :=
      hmono.tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
    exact Filter.tendsto_atTop_mono (fun n => Nat.le_succ _) h1
  have hc : ∀ n : ℕ, 1 ≤ n → Nat.count p (Nat.nth p (n - 1) + 1) = n := by
    intro n hn
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf,
      if_pos (Nat.nth_mem_of_infinite hinf _)]
    omega
  have hg : Tendsto (fun n : ℕ => (n : ℝ) / ((Nat.nth p (n - 1) + 1 : ℕ) : ℝ)) atTop
      (nhds L) := by
    have := h.comp hm_top
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp, hc n hn]
  have hinv : Tendsto (fun n : ℕ => ((Nat.nth p (n - 1) + 1 : ℕ) : ℝ) / n) atTop
      (nhds (1 / L)) := by
    have := hg.inv₀ hL.ne'
    rw [one_div]
    refine this.congr' ?_
    filter_upwards with n
    rw [inv_div]
  have hz : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have := hinv.sub hz
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards with n
  push_cast
  ring

end OMA.Step_oeis_a005528_R1_H2

theorem OMA.solution : OMA.R_oeis_a005528_R1.H2 := by
  intro p _ L hL h
  exact OMA.Step_oeis_a005528_R1_H2.inv_density p L hL h

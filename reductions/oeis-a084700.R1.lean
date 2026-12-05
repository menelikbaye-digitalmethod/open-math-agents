import OMAStatements.S_oeis_a084700
import Mathlib

namespace OMA.R_oeis_a084700_R1

open OMA.S_oeis_a084700

/-- The ratio log a(n) / (n log n) converges to a real limit. -/
def H1 : Prop := ∃ L : ℝ, Filter.Tendsto
    (fun n : ℕ => Real.log (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) Filter.atTop (nhds L)

/-- Lower bound: eventually log a(n) ≥ c n log n for some c > 0. -/
def H2 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    c ≤ Real.log (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084700.main := by
  rintro ⟨L, hL⟩ ⟨c, hc, hev⟩
  have hLc : c ≤ L := ge_of_tendsto hL hev
  have hL0 : 0 < L := lt_of_lt_of_le hc hLc
  refine ⟨L, hL0, ?_⟩
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, L * (n : ℝ) * Real.log (n : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn
    have h2 : 0 < Real.log (n : ℝ) := Real.log_pos h1
    have h3 : (0 : ℝ) < n := by linarith
    positivity
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  · have : Filter.Tendsto
        (fun n : ℕ => Real.log (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) / L)
        Filter.atTop (nhds (L / L)) := hL.div_const L
    rw [div_self hL0.ne'] at this
    refine this.congr' ?_
    filter_upwards [hev2] with n hn
    simp only [Pi.div_apply]
    rw [div_div, mul_comm ((n : ℝ) * Real.log (n : ℝ)) L, mul_assoc]

end OMA.R_oeis_a084700_R1

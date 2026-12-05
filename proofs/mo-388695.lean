import OMAStatements.S_mo_388695
import Mathlib

open Filter
open scoped Topology
open OMA.S_mo_388695 (shifted)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388695.main) := by
  intro h
  let u : ℕ → ℂ := fun _ => -1
  obtain ⟨outScale, argScale, c, d, hc, hlim⟩ := h u (by
    intro j
    norm_num [u])
  have hodd (n : ℕ) (hn : Odd n) (m : ℕ) (z : ℂ) :
      shifted u n m (-z) = -shifted u n m z := by
    induction m generalizing z with
    | zero => simpa [shifted] using hn.neg_pow z
    | succ m ih =>
      have hz₁ : -z + 1 = -(z - 1) := by ring
      have hz₂ : -z - 1 = -(z + 1) := by ring
      simp only [shifted, u, hz₁, hz₂, ih]
      ring
  have hzero (m : ℕ) : shifted u (2 * m + 1) m 0 = 0 := by
    have hp := hodd (2 * m + 1) ⟨m, by omega⟩ m 0
    simp only [neg_zero] at hp
    apply (mul_eq_zero.mp ?_).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
    linear_combination hp
  have hpath : Tendsto (fun m : ℕ => (m, 2 * m + 1)) atTop atTop := by
    refine tendsto_atTop.2 ?_
    rintro ⟨a, b⟩
    filter_upwards [eventually_ge_atTop (max a b)] with m hm
    change a ≤ m ∧ b ≤ 2 * m + 1
    refine ⟨(le_max_left a b).trans hm, ?_⟩
    have := (le_max_right a b).trans hm
    omega
  have hz : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 c) := by
    simpa [Function.comp_def, hzero] using (hlim 0).comp hpath
  exact hc (tendsto_nhds_unique hz tendsto_const_nhds)

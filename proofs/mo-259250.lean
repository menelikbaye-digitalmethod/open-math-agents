import OMAStatements.S_mo_259250
import Mathlib

namespace Aux259250
open Filter
open scoped Topology
open OMA.S_mo_259250

theorem two_eq_zero : (2 : K) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc (2 : K) = algebraMap (ZMod 2) K 2 := (map_ofNat (algebraMap (ZMod 2) K) 2).symm
    _ = 0 := by rw [h, map_zero]

theorem neg_eq (y : K) : -y = y := by
  linear_combination (-y) * two_eq_zero

end Aux259250

open Filter Topology OMA.S_mo_259250

theorem OMA.solution : type_of% @OMA.S_mo_259250.main := by
  refine ⟨fun x => ?_, ?_⟩
  · have h1 : Tendsto (fun h : K => h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    field_simp
    linear_combination (-(x * h)) * Aux259250.two_eq_zero
  · rintro ⟨U, hU, ⟨x, hx⟩, h⟩
    set a : K := HahnSeries.single 1 (1 : ZMod 2) with ha
    have hva : Valued.v a < 1 := by
      rw [ha, LaurentSeries.valuation_single_zpow]
      decide
    have ht : Tendsto (fun n : ℕ => x + a ^ n) atTop (𝓝 x) := by
      have := (Valued.tendsto_zero_pow_of_v_lt_one hva).const_add x
      simpa using this
    have hev := ht.eventually (hU.mem_nhds hx)
    obtain ⟨n, hn⟩ := hev.exists
    have hsq := h x hx _ hn
    have ha0 : a ≠ 0 := by
      rw [ha]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h3 | h3
    · have : a ^ n = 0 := by simpa using h3.symm
      exact pow_ne_zero n ha0 this
    · rw [Aux259250.neg_eq] at h3
      have : a ^ n = 0 := by simpa using h3.symm
      exact pow_ne_zero n ha0 this

import OMAStatements.S_mo_431729
import Mathlib

namespace OMA.P_mo_431729

noncomputable def f (n : ℕ) : ℚ := -1 / ((n : ℚ) + 1)

lemma f_strictMono : StrictMono f := by
  intro a b hab
  unfold f
  have ha : (0 : ℚ) < (a : ℚ) + 1 := by positivity
  have hb : (0 : ℚ) < (b : ℚ) + 1 := by positivity
  have : (a : ℚ) < b := by exact_mod_cast hab
  rw [div_lt_div_iff₀ ha hb]
  linarith

lemma f_neg (n : ℕ) : f n < 0 := by
  unfold f
  have : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) this

open Classical in
noncomputable def r : HahnSeries ℚ ℤ where
  coeff q := if q ∈ Set.range f then 1 else 0
  isPWO_support' := by
    have hsub : (Function.support fun q : ℚ => if q ∈ Set.range f then (1 : ℤ) else 0) ⊆
        Set.range f := by
      intro q hq
      by_contra h
      exact hq (if_neg h)
    refine Set.IsPWO.mono ?_ hsub
    rw [← Set.image_univ]
    exact (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone f_strictMono.monotone

end OMA.P_mo_431729

open OMA.P_mo_431729 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431729.main) := by
  intro H
  obtain ⟨p, hfin, hp⟩ := H ℚ ℤ r 0
  apply Set.infinite_range_of_injective f_strictMono.injective
  refine hfin.subset ?_
  rintro _ ⟨n, rfl⟩
  rw [HahnSeries.mem_support]
  intro h0
  have hmem : f n ∈ (r - p).support := by
    rw [HahnSeries.mem_support, HahnSeries.coeff_sub, h0]
    simp [r]
  exact absurd (hp _ hmem) (not_le.mpr (f_neg n))

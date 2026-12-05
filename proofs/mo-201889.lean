import OMAStatements.S_mo_201889
import Mathlib

open MeasureTheory Set

namespace Mo201889Proof

theorem main :
    ∃ G : ℝ → ℝ, (∀ t, 0 < G t) ∧
      ∀ f : ℝ → ℝ,
        (∀ u ∈ Ioi (0 : ℝ), 0 < f u) →
        ConvexOn ℝ (Ioi 0) (fun u => Real.log (f u)) →
        (∀ x ∈ Ioi (-1 : ℝ), IntegrableOn (fun u => u ^ x * f u) (Ioi 0)) →
        ConvexOn ℝ (Ioi (-1 : ℝ))
          (fun x => (∫ u in Ioi (0 : ℝ), u ^ x * f u) / G (x + 1)) := by
  refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
  intro f hf _ hInt
  have hInterval : Convex ℝ (Ioi (-1 : ℝ)) := convex_Ioi _
  refine ⟨hInterval, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a * x + b * y ∈ Ioi (-1 : ℝ) := hInterval hx hy ha hb hab
  have hxInt := (hInt x hx).const_mul a
  have hyInt := (hInt y hy).const_mul b
  simp only [div_one, smul_eq_mul]
  calc
    (∫ u in Ioi (0 : ℝ), u ^ (a * x + b * y) * f u) ≤
        ∫ u in Ioi (0 : ℝ), (a * (u ^ x * f u) + b * (u ^ y * f u)) := by
      apply integral_mono_ae (hInt _ hz) (hxInt.add hyInt)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have hlinear :
          Real.log u * (a * x + b * y) = a * (Real.log u * x) + b * (Real.log u * y) := by ring
      have hpow : u ^ (a * x + b * y) ≤ a * u ^ x + b * u ^ y := by
        simp only [Real.rpow_def_of_pos (show 0 < u from hu), hlinear]
        exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
      calc
        _ ≤ (a * u ^ x + b * u ^ y) * f u := mul_le_mul_of_nonneg_right hpow (hf u hu).le
        _ = _ := by simp only [Pi.add_apply]; ring
    _ = _ := by rw [integral_add hxInt hyInt, integral_const_mul, integral_const_mul]

end Mo201889Proof

theorem OMA.solution : type_of% @OMA.S_mo_201889.main := Mo201889Proof.main

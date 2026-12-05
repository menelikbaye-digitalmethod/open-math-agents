import OMAReductions.R_Erdos785_erdos_785_variants_chen_conjecture_R1

/-! A strict gap below three halves gives a single integer denominator valid eventually. -/

open Filter
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos785_erdos_785_variants_chen_conjecture_R1.H1 := by
  intro h A B hA hB ha hb cover lim
  obtain ⟨t, ht⟩ := eventually_atTop.1 cover
  specialize h A B hA hB ha hb ⟨t, fun n hn => Set.mem_add.1 (ht n hn)⟩
  obtain ⟨r, lower, upper⟩ := EReal.exists_between_coe_real lim
  have gap : 0 < 3 - 2*r := by linarith [EReal.coe_lt_coe_iff.1 upper]
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / (3-2*r))
  have pos : 0 < (q : ℝ) := (one_div_pos.2 gap).trans hq
  have coef : 2*(q : ℝ)*r ≤ 3*q-1 := by linarith [(div_lt_iff₀ gap).1 hq]
  have qpos : 0 < q := by exact_mod_cast pos
  have bound := eventually_lt_of_limsup_lt lower
  specialize h (by
    obtain ⟨N, hN⟩ := eventually_atTop.1 bound
    refine ⟨q, max N 1, qpos, fun x hx => ?_⟩
    have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have ratio := (div_lt_iff₀ xp).1 (EReal.coe_lt_coe_iff.1 (hN x (by omega)))
    apply (Nat.cast_le (α := ℝ)).1
    push_cast [show 1 ≤ 3*q by omega]
    nlinarith [mul_le_mul_of_nonneg_left ratio.le (show 0 ≤ 2*(q:ℝ) by positivity),
      mul_le_mul_of_nonneg_right coef xp.le])
  apply tendsto_atTop.2
  intro y
  obtain ⟨M, hy⟩ := exists_nat_gt y
  obtain ⟨N, hN⟩ := h M
  refine eventually_atTop.2 ⟨N, fun x hx => ?_⟩
  have num : (x:ℝ) + M ≤ Erdos785.counting A x * Erdos785.counting B x := by exact_mod_cast hN x hx
  linarith

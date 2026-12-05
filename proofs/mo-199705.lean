import OMAStatements.S_mo_199705
import Mathlib
open NumberField OMA.S_mo_199705
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199705.main) := by
 intro h
 let K := CyclotomicField 3 ℚ
 haveI : IsCyclotomicExtension {3} ℚ K := by
  exact CyclotomicField.isCyclotomicExtension 3 ℚ
 have hd : Module.finrank ℚ K = 2 := IsCyclotomicExtension.finrank (n := 3) K (Polynomial.cyclotomic.irreducible_rat (by decide))
 have hc : (discr K).natAbs = 3 := by
  rw [IsCyclotomicExtension.Rat.discr_prime (p := 3) (K := K)]; decide
 obtain ⟨L, _, _, _, hr, hu⟩ := h K (by omega) 2 (by decide)
 have hl := Module.finrank_mul_finrank ℚ K L
 rw [hd, hr] at hl
 have hb := NumberField.abs_discr_ge (K := L) (by omega)
 unfold UnramifiedFinite at hu
 rw [hc, hr] at hu
 have hi : |discr L| = 9 := by rw [← Int.natCast_natAbs, hu]; decide
 rw [← hl, hi] at hb
 have hp : (9/4 : ℝ)^4 ≤ (3*Real.pi/4)^4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 4
 norm_num at hb hp
 linarith

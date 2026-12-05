import OMAStatements.S_mo_346207
import Mathlib

open Finset OMA.S_mo_346207

theorem OMA.solution : type_of% @OMA.S_mo_346207.main := by
  classical
  intro R _ _ k x; ext n m
  have sp (g : ℕ → R) : (∑ i ∈ range k, g i) ^ m =
      ∑ b ∈ finsuppAntidiag (range k) m, (Nat.multinomial (range k) b : R) * ∏ i ∈ range k, g i ^ b i := by
    rw [sum_pow_eq_sum_piAntidiag, finsuppAntidiag, sum_map]
    exact (sum_attach (piAntidiag (range k) m) fun l => (Nat.multinomial (range k) l : R) * ∏ i ∈ range k, g i ^ l i).symm
  simp only [doubleEGF, PowerSeries.coeff_mk, PowerSeries.coeff_pow, U, map_sum, PowerSeries.coeff_prod]
  simp_rw [sp, Finset.sum_div, Finset.mul_sum]
  refine sum_congr rfl fun a ha => (Finset.sum_div ..).trans (sum_congr rfl fun b hb => ?_)
  have hfa : (∏ i ∈ range k, ((a i).factorial : R)) * Nat.multinomial (range k) a = n.factorial := by
    exact_mod_cast (mem_finsuppAntidiag.1 ha).1 ▸ Nat.multinomial_spec (range k) a
  have hfb : (∏ i ∈ range k, ((b i).factorial : R)) * Nat.multinomial (range k) b = m.factorial := by
    exact_mod_cast (mem_finsuppAntidiag.1 hb).1 ▸ Nat.multinomial_spec (range k) b
  have nz (t : ℕ) : (t.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 t.factorial_ne_zero
  have pnz (f : ℕ → ℕ) : (∏ i ∈ range k, ((f i).factorial : R)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => nz _
  simp only [← pow_mul, prod_div_distrib, prod_mul_distrib]
  rw [div_eq_div_iff (mul_ne_zero (nz n) (nz m)) (mul_ne_zero (pnz a) (pnz b)), ← hfa, ← hfb]; ring

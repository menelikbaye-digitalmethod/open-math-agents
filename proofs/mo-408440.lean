import OMAStatements.S_mo_408440
import Mathlib

open OMA.S_mo_408440

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408440.main) := by
  intro h
  have hs := h 0 0 1 1 (by norm_num) (by norm_num)
  have hm (p : ℕ) : orbitSize 0 0 p = 1 := by
    unfold orbitSize
    simp only [Int.cast_zero]
    have hz (n : ℕ) : ((fun x : ZMod p => (0 : Polynomial ℤ).eval₂ (Int.castRingHom (ZMod p)) x)^[n]) (0 : ZMod p) = 0 := by
      cases n with
      | zero => rfl
      | succ n => simp [Function.iterate_succ_apply']
    simp only [hz, Set.range_const, Set.ncard_singleton]
  apply Nat.Primes.not_summable_one_div
  refine Summable.of_nonneg_of_le (fun p => by positivity) ?_ (hs.mul_left (Real.exp 1 / Real.log 2))
  intro p
  change 1 / ((p : ℕ) : ℝ) ≤ (Real.exp 1 / Real.log 2) * (Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * Real.exp (1 * (orbitSize 0 0 (p : ℕ) : ℝ) ^ (1 : ℝ))))
  rw [hm]
  simp only [Nat.cast_one, Real.one_rpow, mul_one]
  have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
  have hpp : (0 : ℝ) < (p : ℕ) := by linarith
  have hl := Real.strictMonoOn_log.monotoneOn (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show ((p : ℕ) : ℝ) ∈ Set.Ioi 0 from hpp) hp
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := Real.exp_pos (1 : ℝ)
  calc
    1 / ((p : ℕ) : ℝ) = (Real.exp 1 / Real.log 2) * (Real.log 2 / (((p : ℕ) : ℝ) * Real.exp 1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (by positivity)) (by positivity)

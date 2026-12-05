import OMAStatements.S_oeis_a266225
import Mathlib

open OMA.S_oeis_a266225 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266225.main := fun n _ => by
  have k (P : ℕ) : ∃ x, 1 < x ∧ (P * x + x - 1).Prime := by
    obtain ⟨q, h1, h2, h3⟩ := Nat.forall_exists_prime_gt_and_modEq (2 * (P + 1)) (q := P + 1) (a := P) (by omega) (by simp)
    have e := Nat.div_add_mod q (P + 1)
    have c : 2 ≤ q / (P + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [Eq.trans h3 (Nat.mod_eq_of_lt (by omega))] at e
    generalize q / (P + 1) = d at e c
    exact ⟨d + 1, by omega, by convert h2 using 1; rw [← e]; ring_nf; omega⟩
  have h : ∃ x, qualifies n x := k _
  classical
  rw [a, dif_pos h]
  exact_mod_cast (Nat.find_spec h).1

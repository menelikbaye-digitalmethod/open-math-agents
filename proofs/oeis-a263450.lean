import OMAStatements.S_oeis_a263450
import Mathlib
-- Golfed: primes p = 1 mod 100 above any bound have a zero tens digit, so a(count p + 1) = 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a263450.main := Set.infinite_of_forall_exists_gt fun N => by
  obtain ⟨p, hp, h, e⟩ := Nat.exists_prime_gt_modEq_one (Nat.nth Nat.Prime N + 100) (by norm_num : 100 ≠ 0)
  have e : p % 100 = 1 := e
  refine ⟨Nat.count Nat.Prime p + 1, ⟨by omega, IsLeast.csInf_eq ⟨⟨one_pos, ?_⟩, fun _ h => h.1⟩⟩, by have := (Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime).2 (show Nat.nth Nat.Prime N < p by omega); omega⟩
  rw [Nat.add_sub_cancel, Nat.nth_count hp, pow_one, Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega), show p / 10 % 10 = 0 by omega]
  simp

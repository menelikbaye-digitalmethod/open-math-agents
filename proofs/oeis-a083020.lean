import OMAStatements.S_oeis_a083020
import Mathlib

-- Same counterexample as the first proof: at n = 73 the number is divisible by 29 ^ 2 = 841.
-- The residue is computed in ZMod 841 by reduce_mod_char.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083020.main) := fun h =>
  have d : ∀ x : ℕ, (x : ZMod 841) ^ 3 ^ 73 + 2 = 0 → 29 * 29 ∣ x ^ 3 ^ 73 + 2 := fun x hx =>
    (ZMod.natCast_eq_zero_iff _ 841).1 (by exact_mod_cast hx)
  Nat.squarefree_iff_prime_squarefree.1 (h 73) 29 (by norm_num) (d 3 (by reduce_mod_char))

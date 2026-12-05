import OMAStatements.S_mo_471006

-- The powers (X - 1)^(n+1) are infinitely many admissible polynomials for K = 2, t = 1 (told apart by degree).
open Polynomial OMA.S_mo_471006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471006.main) := fun h =>
  absurd (h 2 1 two_pos one_pos) <| Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (X - C 1) ^ (n + 1))
    (fun a b h => by simpa [-eq_intCast, -map_one] using congr_arg natDegree h)
    fun n => by simp [P, admissible, -eq_intCast, -map_one, Monic.pow, monic_X_sub_C, sub_eq_zero, Multiset.sum_nsmul]; norm_cast

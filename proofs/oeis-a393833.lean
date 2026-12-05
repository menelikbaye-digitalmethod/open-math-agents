import OMAStatements.S_oeis_a393833
import Mathlib.NumberTheory.LSeries.PrimesInAP

open OMA.S_oeis_a393833

theorem OMA.solution : type_of% @OMA.S_oeis_a393833.main := fun n hn => by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, _, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := n) (a := 1) isUnit_one 0
  have hc : p ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff p 1 n).mp (by simpa using hmod)
  refine ⟨p ^ (2 * n + 1), pow_pos hp.pos _, by simp [Nat.divisors_prime_pow hp], ?_⟩
  have hr : residues n (p ^ (2 * n + 1)) =
      ((p ^ (2 * n + 1)).properDivisors.sort).map (fun _ => 1 % n) :=
    List.map_congr_left fun d hd => by
      obtain ⟨j, _, rfl⟩ := (Nat.mem_properDivisors_prime_pow hp _).mp ((Finset.mem_sort _).mp hd)
      simpa [Nat.ModEq] using hc.pow j
  rw [hr, List.map_const', List.reverse_replicate]

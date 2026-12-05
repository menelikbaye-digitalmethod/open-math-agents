import OMAStatements.S_oeis_a192240
import Mathlib

open Polynomial OMA.S_oeis_a192240 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192240.main := by
  have m : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  have R (i : ℕ) : ∃ t, (1 - X : ℤ[X])^i = (X^2-X-1)*t +
      (C (Nat.fib (i+1) : ℤ) + C (-(Nat.fib i : ℤ)) * X) := by
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨(1-X)*t + C (Nat.fib i : ℤ), by rw [pow_succ, ht]; simp [Nat.fib_add_two]; ring⟩
  intro n
  have e : (X + 3 : ℤ[X])^n = ∑ i ∈ Finset.range (n+1),
      ((-1)^i * 4^(n-i) * (n.choose i : ℤ)) • (1 - X : ℤ[X])^i := by
    rw [show (X + 3 : ℤ[X]) = -(1-X) + 4 by ring, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow, smul_eq_C_mul]
    simp
    ring
  have L : ∀ f : ℤ[X], (f %ₘ (X^2-X-1)).coeff 0 =
      ((lcoeff ℤ 0).comp (modByMonicHom (X^2-X-1))) f := fun _ => rfl
  rw [a, e, L, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨t, ht⟩ := R i
  rw [map_smul, ← L, ht, add_modByMonic, self_mul_modByMonic m, (modByMonic_eq_self_iff m).2
    ((show degree _ ≤ 1 by compute_degree).trans_lt (by
      rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]
      norm_num))]
  simp
  ring

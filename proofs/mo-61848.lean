import OMAStatements.S_mo_61848
import Mathlib

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : type_of% @OMA.S_mo_61848.main := by
  have key : ∀ p ∈ Finset.range 60, ∀ q ∈ Finset.range 60, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 →
      ∀ n ∈ Finset.Icc 1 6, ∀ m ∈ Finset.Icc 1 6,
        ∑ k ∈ Finset.range (n + 1), p ^ k = ∑ k ∈ Finset.range (m + 1), q ^ k → p = q ∧ n = m := by
    decide +kernel
  intro p hp q hq hpp hqp hp2 hq2 n hn1 hn6 m hm1 hm6 h
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hpp,
    ArithmeticFunction.sigma_one_apply_prime_pow hqp] at h
  exact key p (Finset.mem_range.2 hp) q (Finset.mem_range.2 hq) hpp hqp hp2 hq2 n
    (Finset.mem_Icc.2 ⟨hn1, hn6⟩) m (Finset.mem_Icc.2 ⟨hm1, hm6⟩) h

import OMAReductions.R_OeisA87207_conjecture_R1
open OeisA87207 in
theorem OMA.solution : OMA.R_OeisA87207_conjecture_R1.H1 := by
  intro e c hc
  simp at hc
  have h : a (2^e*c) = a (2^min e 1*c) := by
    simp only [a, Nat.support_factorization]
    rcases e with _|e <;> simp [Nat.primeFactors_mul, Nat.primeFactors_pow, Nat.prime_two.primeFactors, show c ≠ 0 by omega]
  refine ⟨7, ?_⟩
  rw [Function.iterate_succ_apply, h]
  obtain g|g : min e 1 = 0 ∨ min e 1 = 1 := by omega
  all_goals rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [g] <;> decide +kernel

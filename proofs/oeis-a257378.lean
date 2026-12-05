import OMAStatements.S_oeis_a257378

-- Problem: A257378: Smallest odd number k such that k*n*2^n+1 is a prime number.
-- Upstream: formal-conjectures statements/oeis-a257378.lean:0 (declaration OMA.S_oeis_a257378.main)
-- Original Lean proof: @datdzrgb.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a257378.main := by
  intro n hn
  simp only [mul_assoc]
  have h : 0 < n * 2 ^ n := by positivity
  have e : 2 ∣ n * 2 ^ n := (dvd_pow_self 2 (by omega)).mul_left n
  generalize n * 2 ^ n = N at h e ⊢
  have c : (N + 1).Coprime (2 * N) := by
    simp [Nat.coprime_mul_iff_right, Nat.odd_iff, show (N + 1) % 2 = 1 by omega]
  obtain ⟨p, hp, pp, m⟩ := Nat.forall_exists_prime_gt_and_modEq (N + 1) (by omega) c
  obtain ⟨j, rfl⟩ := (Nat.modEq_iff_exists_eq_add hp.le).1 m.symm
  refine ⟨2 * j + 1, ⟨j, rfl⟩, ?_⟩
  convert pp using 1
  ring

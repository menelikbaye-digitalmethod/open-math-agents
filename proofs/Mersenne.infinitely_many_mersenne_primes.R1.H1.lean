import OMAReductions.R_Mersenne_infinitely_many_mersenne_primes_R1

-- Credit: @Oceanswave

/-!
Proves `Mersenne.infinitely_many_mersenne_primes.R1.H1`: identifies the iterated integer map
`(fun x : ℤ => x ^ 2 - 2)^[k] 4` with `LucasLehmer.s k`, transfers divisibility by `2 ^ p - 1`
to `LucasLehmer.LucasLehmerTest p` via `LucasLehmer.sZMod_eq_s` and
`ZMod.intCast_zmod_eq_zero_iff_dvd`, and invokes `lucas_lehmer_sufficiency`.
-/

private lemma iter_eq_lucasLehmer_s (k : ℕ) :
    (fun x : ℤ => x ^ 2 - 2)^[k] 4 = LucasLehmer.s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem OMA.solution : OMA.R_Mersenne_infinitely_many_mersenne_primes_R1.H1 := by
  intro h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hp, hdvd⟩ := h2 (N + 1)
  refine ⟨p, ?_, by omega⟩
  change (mersenne p).Prime
  apply lucas_lehmer_sufficiency p (by omega)
  obtain ⟨p', hp_eq⟩ : ∃ p' : ℕ, p = p' + 2 := ⟨p - 2, by omega⟩
  rw [hp_eq] at hdvd ⊢
  change LucasLehmer.sZMod (p' + 2) (p' + 2 - 2) = 0
  rw [LucasLehmer.sZMod_eq_s, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((2 ^ (p' + 2) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (p' + 2) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow (p' + 2) 2 (by decide))]
    push_cast
    rfl
  rw [hcast, ← iter_eq_lucasLehmer_s]
  exact hdvd

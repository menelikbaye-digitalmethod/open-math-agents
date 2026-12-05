import OMAStatements.S_oeis_a086566

namespace OMA.S_oeis_a086566

theorem root_iff (k m p : ℕ) :
    rootAt (k + 1) m < rootAt k p ↔ m ^ (k + 1) < p ^ (k + 2) := by
  let t : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2)
  have ht : 0 < t := by dsimp [t]; positivity
  have h (i a : ℕ) : 0 ≤ rootAt i a := Real.rpow_nonneg (by positivity) _
  rw [← Real.rpow_lt_rpow_iff (h _ _) (h _ _) ht]
  unfold rootAt
  rw [← Real.rpow_mul (Nat.cast_nonneg m), ← Real.rpow_mul (Nat.cast_nonneg p)]
  have e1 : 1 / (((k + 1 : ℕ) : ℝ) + 1) * t = ((k + 1 : ℕ) : ℝ) := by
    dsimp [t]
    push_cast
    ring_nf
    field_simp
    ring
  have e2 : 1 / ((k : ℝ) + 1) * t = ((k + 2 : ℕ) : ℝ) := by
    dsimp [t]
    push_cast
    field_simp
  rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem step_spec (k p : ℕ) (hp : Nat.Prime p) :
    Nat.Prime (nextTerm k p) ∧ (nextTerm k p) ^ (k + 1) < p ^ (k + 2) :=
  Nat.findGreatest_spec (P := fun m => Nat.Prime m ∧ m ^ (k + 1) < p ^ (k + 2))
    (Nat.le_self_pow (by omega : k + 2 ≠ 0) p)
    ⟨hp, Nat.pow_lt_pow_right hp.one_lt (by omega)⟩

theorem term_prime (k : ℕ) : Nat.Prime (term k) := by
  induction k with
  | zero => exact Nat.prime_two
  | succ k ih => exact (step_spec k (term k) ih).1

end OMA.S_oeis_a086566

open OMA.S_oeis_a086566

theorem OMA.solution : type_of% @OMA.S_oeis_a086566.main := by
  refine ⟨strictAnti_nat_of_succ_lt (fun k => (root_iff k _ _).2 (step_spec k _ (term_prime k)).2), ?_, ?_⟩
  · intro k m hm hroot
    have hpow := (root_iff k m _).1 hroot
    have hbound := (Nat.le_self_pow (by omega : k + 1 ≠ 0) m).trans hpow.le
    have hmax : m ≤ term (k + 1) :=
      Nat.le_findGreatest (P := fun t => Nat.Prime t ∧ t ^ (k + 1) < (term k) ^ (k + 2))
        hbound ⟨hm, hpow⟩
    omega
  · have h13 : Nat.nth Nat.Prime 5 = 13 := by
      have hc : Nat.count Nat.Prime 13 = 5 := by decide
      rw [← hc]
      exact Nat.nth_count (by decide)
    refine ⟨4, 17, by decide, (root_iff 4 17 _).2 ?_, ?_⟩
    · rw [Nat.nth_prime_four_eq_eleven]
      decide
    · change (Nat.nth Nat.Prime 5 : ℤ) - Nat.nth Nat.Prime 4 < (17 : ℤ) - Nat.nth Nat.Prime 4
      rw [h13, Nat.nth_prime_four_eq_eleven]
      decide

import OMAStatements.S_oeis_a225093

open OMA.S_oeis_a225093

private theorem origin {v : ℕ} (k : ℕ) (h : v ∈ sieve k) :
    v = 2 ∨ v = 3 ∨ ∃ i < k, v = candidate i := by
  induction k with
  | zero => simpa [sieve] using h
  | succ k ih =>
    rw [sieve] at h
    split at h
    · rcases List.mem_cons.mp h with he | hh
      · exact Or.inr (Or.inr ⟨k, by omega, he⟩)
      · rcases ih hh with h2 | h3 | ⟨i,hi,he⟩
        · exact Or.inl h2
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr ⟨i, by omega, he⟩)
    · rcases ih h with h2 | h3 | ⟨i,hi,he⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr ⟨i, by omega, he⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rawCertificate :
    candidate 735 = 2809 ∧ ∀ i : Fin 735, 1 < candidate i.val → 2809 % candidate i.val ≠ 0 := by
  decide +kernel

private theorem outputGtOne {v k : ℕ} (h : v ∈ sieve k) : 1 < v := by
  induction k with
  | zero => simp [sieve] at h; omega
  | succ k ih =>
    rw [sieve] at h
    split at h
    · rename_i accepted
      rcases List.mem_cons.mp h with he | he
      · exact he ▸ accepted.1
      · exact ih he
    · exact ih h

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225093.main) := by
  intro h
  have notPrime : ¬ Nat.Prime 2809 := by
    intro hp
    rcases (Nat.dvd_prime hp).mp (show 53 ∣ 2809 by decide) with hbad | hbad <;> omega
  apply notPrime
  apply (h 2809).mp
  refine ⟨736, ?_⟩
  rw [show 736 = 735 + 1 by rfl, sieve, rawCertificate.1, if_pos ?_]
  · simp
  · refine ⟨by decide, ?_⟩
    apply List.all_eq_true.mpr
    intro p hp
    rcases origin 735 hp with he | he | ⟨i,hi,he⟩
    · subst p
      decide
    · subst p
      decide
    · have hgt := outputGtOne hp
      subst p
      simpa using rawCertificate.2 ⟨i,hi⟩ hgt

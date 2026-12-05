import OMAStatements.S_oeis_a392534

open OMA.S_oeis_a392534

private theorem factorialRunAdmissible (n p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, ∀ i : Fin n, ¬ p ∣ ((k + (i : ℕ)) * n.factorial + 1) := by
  by_cases hroot : ∃ r : ℕ, p ∣ (r * n.factorial + 1)
  · obtain ⟨r, hr⟩ := hroot
    have hfactorial : ¬ p ∣ n.factorial := by
      intro h
      have hmul : p ∣ r * n.factorial := dvd_mul_of_dvd_right h r
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right hmul).mpr hr)
    have hlarge : n < p := by
      exact lt_of_not_ge (fun h => hfactorial (Nat.dvd_factorial hp.pos h))
    refine ⟨r + 1, fun i hi => ?_⟩
    have hsplit : (r + 1 + (i : ℕ)) * n.factorial + 1 =
        (r * n.factorial + 1) + ((i : ℕ) + 1) * n.factorial := by ring
    rw [hsplit] at hi
    have hdifference : p ∣ ((i : ℕ) + 1) * n.factorial :=
      (Nat.dvd_add_iff_right hr).mpr hi
    have hoffset : p ∣ (i : ℕ) + 1 := (hp.dvd_mul.mp hdifference).resolve_right hfactorial
    exact (not_le_of_gt (lt_of_le_of_lt (Nat.succ_le_of_lt i.isLt) hlarge))
      (Nat.le_of_dvd (Nat.succ_pos _) hoffset)
  · exact ⟨0, fun i hi => hroot ⟨0 + (i : ℕ), hi⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a392534.main := by
  classical
  intro hDickson n _
  let A : Fin n → ℤ := fun _ => (n.factorial : ℤ)
  let B : Fin n → ℤ := fun i => (i.val : ℤ) * (n.factorial : ℤ) + 1
  have hpositive (i : Fin n) : 0 < A i := by
    change 0 < (n.factorial : ℤ)
    exact_mod_cast Nat.factorial_pos n
  have hform (k : ℕ) (i : Fin n) :
      A i * (k : ℤ) + B i = (((k + i.val) * n.factorial + 1 : ℕ) : ℤ) := by
    push_cast
    dsimp [A, B]
    ring
  have hadmissible (p : ℕ) (hp : p.Prime) : ∃ x : ℤ, ∀ i, ¬ (p : ℤ) ∣ (A i * x + B i) := by
    obtain ⟨k, hk⟩ := factorialRunAdmissible n p hp
    refine ⟨(k : ℤ), fun i hi => hk i ?_⟩
    rw [hform] at hi
    exact_mod_cast hi
  have hexists : ∃ k, ValidStart n k := by
    obtain ⟨k, hk, hprime⟩ := (hDickson n A B hpositive hadmissible).nonempty
    refine ⟨k, hk, fun i => ?_⟩
    simpa only [hform, Int.toNat_natCast] using hprime i
  exact ⟨Nat.find hexists, Nat.find_spec hexists, fun _ hk => Nat.find_min' hexists hk⟩

import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R1.H2.R2
-- Credit: @azmiozgen
-- Proof: if d divides 2r but not r, then v2(d) = v2(r) + 1 (compare factorizations).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2.H1 := by
  intro d e hd h2e hne
  have he : e ≠ 0 := by rintro rfl; exact hne (dvd_zero d)
  have hle := (Nat.factorization_le_iff_dvd hd (by positivity : 2 * e ≠ 0)).2 h2e
  have hmul : (2 * e).factorization = (2 : ℕ).factorization + e.factorization :=
    Nat.factorization_mul (by norm_num) he
  have h2 : ∀ q, d.factorization q ≤ (if q = 2 then 1 else 0) + e.factorization q := by
    intro q
    have := hle q
    rw [hmul, Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply] at this
    simpa [eq_comm] using this
  have key : d.factorization 2 = e.factorization 2 + 1 := by
    by_contra hk
    have h22 := h2 2
    simp only [if_true] at h22
    apply hne
    rw [← Nat.factorization_le_iff_dvd hd he]
    intro q
    by_cases hq : q = 2
    · subst hq; omega
    · have := h2 q
      simpa [hq] using this
  refine ⟨Nat.dvd_of_factorization_pos (by omega), ?_⟩
  rw [← Nat.factorization_def d Nat.prime_two, ← Nat.factorization_def e Nat.prime_two]
  exact key

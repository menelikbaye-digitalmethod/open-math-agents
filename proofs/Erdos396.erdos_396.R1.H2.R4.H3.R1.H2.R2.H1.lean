import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R4.H3.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R4.H3.R1.H2.R2
-- Credit: @josusanmartin
-- By Kummer, multiplying n by p shifts its base-p digits up by one position and so does not change the number of carries in n + n.

lemma oma_step (p m : ℕ) (hp : p.Prime) :
    (p * m).centralBinom.factorization p = m.centralBinom.factorization p := by
  have hp1 := hp.one_lt
  have hp0 : 0 < p := hp.pos
  set B := 2 * p * m + 1 with hB
  have hl1 : Nat.log p (m + m) < B := by
    have := Nat.log_le_self p (m + m)
    have : m ≤ p * m := Nat.le_mul_of_pos_left m hp0
    have : 2 * p * m = 2 * (p * m) := by ring
    omega
  have hl2 : Nat.log p (p * m + p * m) < B + 1 := by
    have := Nat.log_le_self p (p * m + p * m)
    have : 2 * p * m = p * m + p * m := by ring
    omega
  have e1 := Nat.factorization_choose' (n := m) (k := m) hp hl1
  have e2 := Nat.factorization_choose' (n := p * m) (k := p * m) hp hl2
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, two_mul, two_mul, e1, e2]
  symm
  apply Finset.card_nbij (· + 1)
  · intro i hi
    try simp only [Finset.mem_coe] at hi ⊢
    rw [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [pow_succ', Nat.mul_mod_mul_left]
    have := Nat.mul_le_mul_left p h3
    rw [mul_add] at this
    exact this
  · intro a _ b _ hab
    simpa using hab
  · intro j hj
    simp only [Finset.mem_coe, Set.mem_image] at hj ⊢
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hi1 : 1 ≤ i := by
      by_contra hi
      have : i = 0 := by omega
      subst this
      simp [Nat.mul_mod_right] at h3
      omega
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hi1, by omega⟩, ?_⟩
    rw [pow_succ', Nat.mul_mod_mul_left, ← mul_add] at h3
    exact Nat.le_of_mul_le_mul_left h3 hp0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2.H1 := by
  intro p e m hp
  induction e with
  | zero => simp
  | succ e ih =>
    have h : p ^ (e + 1) * m = p * (p ^ e * m) := by ring
    rw [h, oma_step p _ hp, ih]

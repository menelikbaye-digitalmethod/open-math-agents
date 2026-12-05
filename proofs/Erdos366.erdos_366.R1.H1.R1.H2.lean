import OMAReductions.R_Erdos366_erdos_366_R1_H1_R1

/-
Copyright 2026 WZMStudio (GitHub: science-prince).
Released under the Apache License 2.0.

Independent proof of the powerful-product equivalence for Erdős problem 366.
This does not construct a consecutive 2-full/3-full pair.
-/

namespace Erdos366.PowerfulProduct

theorem full_iff_factorization {k n : ℕ} (hn : n ≠ 0) :
    k.Full n ↔ ∀ p : ℕ, p.Prime → n.factorization p = 0 ∨ k ≤ n.factorization p := by
  constructor
  · intro h p hp
    by_cases hd : p ∣ n
    · exact Or.inr ((hp.pow_dvd_iff_le_factorization hn).mp
        (h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)))
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
  · intro h p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpp.factorization_pos_of_dvd hn hpd
    exact (hpp.pow_dvd_iff_le_factorization hn).mpr (by
      rcases h p hpp with hz | hk
      · omega
      · exact hk)

theorem full_mul_iff_of_coprime {k a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hac : a.Coprime c) : k.Full (a * c) ↔ k.Full a ∧ k.Full c := by
  have disj (p : ℕ) (hp : p.Prime) : a.factorization p = 0 ∨ c.factorization p = 0 := by
    by_cases hpa : p ∣ a
    · right
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpc
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hac hpa hpc)
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hpa)
  simp only [full_iff_factorization ha, full_iff_factorization hc,
    full_iff_factorization (mul_ne_zero ha hc), Nat.factorization_mul ha hc,
    Finsupp.add_apply]
  constructor
  · intro h
    constructor
    · intro p hp
      have := h p hp
      have := disj p hp
      omega
    · intro p hp
      have := h p hp
      have := disj p hp
      omega
  · rintro ⟨h₁, h₂⟩ p hp
    have := h₁ p hp
    have := h₂ p hp
    omega

theorem squarefree_full_transfer (k b q : ℕ) (hb : Squarefree b) (hq : q ≠ 0) :
    k.Full (b * q) ↔ (2 * k - 1).Full (b * q ^ 2) := by
  rw [full_iff_factorization (mul_ne_zero hb.ne_zero hq),
    full_iff_factorization (mul_ne_zero hb.ne_zero (pow_ne_zero 2 hq))]
  simp only [Nat.factorization_mul hb.ne_zero hq,
    Nat.factorization_mul hb.ne_zero (pow_ne_zero 2 hq),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  have := hb.natFactorization_le_one p
  omega

theorem full_product_equivalence (k n b q : ℕ) (hn : 0 < n)
    (hb : Squarefree b) (hq : q ≠ 0) (heq : n + 1 = b * q ^ 2) :
    (k.Full n ∧ (2 * k - 1).Full (n + 1)) ↔ k.Full (n * (b * q)) := by
  have hd : b * q ∣ n + 1 := by
    rw [heq]
    exact ⟨q, by ring⟩
  have hcop : n.Coprime (b * q) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).of_dvd_right hd
  rw [full_mul_iff_of_coprime hn.ne' (mul_ne_zero hb.ne_zero hq) hcop,
    squarefree_full_transfer k b q hb hq, ← heq]

end Erdos366.PowerfulProduct

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R1_H1_R1.H2 := by
  intro n b q hn hb hq heq
  simpa using Erdos366.PowerfulProduct.full_product_equivalence 2 n b q hn hb hq heq

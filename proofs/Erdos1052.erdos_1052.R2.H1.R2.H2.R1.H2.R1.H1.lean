import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R1.H1: lifting the exponent lemma for 1 + q ^ e.
-- Write e = p ^ k * m with p not dividing m. Fermat gives q ^ e = q ^ m modulo p, so p divides
-- 1 + q ^ m, and the lifting the exponent lemma for the odd exponent p ^ k adds exactly k.

namespace OMA.Helpers

/-- If an odd prime divides 1 + q ^ e then it does not divide q, and e is nonzero. -/
theorem erdos1052_lte_base {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 1 + q ^ e) :
    e ≠ 0 ∧ ¬ p ∣ q := by
  have he : e ≠ 0 := by
    rintro rfl
    have h2 : p ∣ 2 := by simpa using h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  refine ⟨he, fun hq => ?_⟩
  have hqe : p ∣ q ^ e := dvd_pow hq he
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_iff_left hqe).mpr h))

/-- Fermat for an exponent of the form p ^ k * m: p divides 1 + q ^ m as well. -/
theorem erdos1052_lte_fermat {p q k m : ℕ} (hp : p.Prime) (h : p ∣ 1 + q ^ (p ^ k * m)) :
    p ∣ 1 + q ^ m := by
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  have hf : ((q : ZMod p) ^ m) ^ p ^ k = (q : ZMod p) ^ m := ZMod.pow_card_pow _
  rw [← hf, ← pow_mul, mul_comm m]
  exact h

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro p q e hp hp2 h
  haveI := Fact.mk hp
  obtain ⟨he, hpq⟩ := OMA.Helpers.erdos1052_lte_base hp hp2 h
  have hsplit : p ^ e.factorization p * (e / p ^ e.factorization p) = e :=
    Nat.ordProj_mul_ordCompl_eq_self e p
  set k := e.factorization p with hk
  set m := e / p ^ k with hm
  have hm1 : p ∣ 1 + q ^ m := by
    apply OMA.Helpers.erdos1052_lte_fermat (k := k) hp
    rw [hsplit]
    exact h
  have hxy : p ∣ q ^ m + 1 := by rwa [add_comm] at hm1
  have hx : ¬ p ∣ q ^ m := fun hd => hpq (hp.dvd_of_dvd_pow hd)
  have hodd : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
  have hlte := padicValNat.pow_add_pow (hp.odd_of_ne_two hp2) hxy hx hodd
  rw [one_pow, ← pow_mul, mul_comm m, hsplit, padicValNat.prime_pow] at hlte
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, add_comm 1 (q ^ e),
    add_comm 1 (q ^ m)]
  exact hlte
-- Re-run after the statement or reduction merged upstream.

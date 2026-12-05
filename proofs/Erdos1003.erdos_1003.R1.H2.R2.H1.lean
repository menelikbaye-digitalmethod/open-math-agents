import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R2

open Nat

lemma totient_mul_sub (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b.primeFactors ⊆ a.primeFactors) : φ (a * b) = φ a * b := by
  have hpf : (a * b).primeFactors = a.primeFactors := by
    rw [Nat.primeFactors_mul ha hb]
    exact Finset.union_eq_left.mpr h
  have h1 := Nat.totient_mul_prod_primeFactors (a * b)
  have h2 := Nat.totient_mul_prod_primeFactors a
  rw [hpf] at h1
  have hP : 0 < ∏ p ∈ a.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [h1, mul_assoc (φ a) b, mul_comm b, ← mul_assoc, h2]
  ring

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R2.H1 := by
  intro R S hR hS g u v hv hu hRS
  have R0 : R ≠ 0 := hR.ne_zero
  have S0 : S ≠ 0 := hS.ne_zero
  have pR : 0 < φ R := Nat.totient_pos.mpr (Nat.pos_of_ne_zero R0)
  have pS : 0 < φ S := Nat.totient_pos.mpr (Nat.pos_of_ne_zero S0)
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ pR
  have upos : 0 < u := Nat.div_pos (Nat.le_of_dvd pR (Nat.gcd_dvd_left _ _)) gpos
  have vpos : 0 < v := Nat.div_pos (Nat.le_of_dvd pS (Nat.gcd_dvd_right _ _)) gpos
  have hgu : φ R = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hgv : φ S = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero R0) vpos, ?_, ?_⟩
  · rw [hRS]
    have : 1 ≤ v * u := Nat.mul_pos vpos upos
    calc R * S = R * S * 1 := by ring
      _ ≤ R * S * (v * u) := Nat.mul_le_mul_left _ this
      _ = R * v * (S * u) := by ring
  · rw [hRS, totient_mul_sub R v R0 vpos.ne' hv, totient_mul_sub S u S0 upos.ne' hu, hgu, hgv]
    ring

import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2

/-! Reduce smooth cofactor values to integral points on cubic twists. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1

/-- Reduce prime multiplicities modulo three in a smooth number. -/
def H1 : Prop :=
  ∀ P : ℕ, ∃ D : ℕ, ∀ m : ℕ, 0 < m →
    (∀ r : ℕ, r.Prime → r ∣ m → r ≤ P) →
    ∃ d y : ℕ, 0 < d ∧ d ≤ D ∧ m = d * y ^ 3

/-- Integral points on a fixed cubic twist have bounded first coordinate.
The polynomial obtained by cancelling x + 1 is squarefree of degree e - 1.
The cubic cover has positive genus even in the quadratic case e = 3. -/
def H2 : Prop :=
  ∀ e d : ℕ, ∃ B : ℕ, ∀ x y : ℕ, 3 ≤ e → Odd e → 0 < d →
    x ^ e + 1 = (x + 1) * (d * y ^ 3) → x ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2.H3 := by
  intro hsplit hcurve P e
  obtain ⟨D, hD⟩ := hsplit P
  choose B hB using hcurve e
  refine ⟨(Finset.range (D + 1)).sup B, ?_⟩
  intro q he ho hq hs
  have hdvd : q + 1 ∣ q ^ e + 1 := by
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow q 1
  have heq := Nat.div_mul_cancel hdvd
  have hpos : 0 < (q ^ e + 1) / (q + 1) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at heq
    omega
  obtain ⟨d, y, hd, hdD, hy⟩ := hD _ hpos hs
  rw [hy, mul_comm] at heq
  exact (hB d q y he ho hd heq.symm).trans
    (Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1

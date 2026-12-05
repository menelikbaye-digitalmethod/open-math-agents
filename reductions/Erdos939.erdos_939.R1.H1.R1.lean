import OMAReductions.R_Erdos939_erdos_939_R1

/-!
Each prime exponent of a positive fourth-full number can be divided by four.
The quotient forms a fourth-power base `a`. The remainder forms `u ∣ a^3`.
The primitive triple problem then asks for a weighted fourth-power equation.
-/

namespace OMA.R_Erdos939_erdos_939_R1_H1_R1

/-- A positive number is fourth-full exactly when it is a fourth power times a divisor of
the cube of the same base. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  ((4 : ℕ).Full n ↔ ∃ a u : ℕ, 0 < a ∧ 0 < u ∧ u ∣ a^3 ∧ n = a^4 * u)

/-- A weighted fourth-power equation with weights ranging over divisors of the cubes. -/
def H2 : Prop :=
  ∃ a b c u v w : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    a.Coprime b ∧ u ∣ a^3 ∧ v ∣ b^3 ∧ w ∣ c^3 ∧ a^4 * u + b^4 * v = c^4 * w

theorem main : H1 → H2 → OMA.R_Erdos939_erdos_939_R1.H1 := by
  rintro hrepr ⟨a, b, c, u, v, w, ha, hb, hc, hu, hv, hw, hab, hdu, hdv, hdw, heq⟩
  have hpos_a := Nat.mul_pos (pow_pos ha 4) hu
  have hpos_b := Nat.mul_pos (pow_pos hb 4) hv
  have hpos_c := Nat.mul_pos (pow_pos hc 4) hw
  have hdvd {x s : ℕ} (h : s ∣ x^3) : x^4 * s ∣ x^7 := by
    rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add]
    exact Nat.mul_dvd_mul_left _ h
  have hcop := ((hab.pow 7 7).coprime_dvd_left (hdvd hdu)).coprime_dvd_right (hdvd hdv)
  refine ⟨a^4 * u, b^4 * v, hpos_a, hpos_b, hcop, ?_, ?_, ?_⟩
  · exact (hrepr _ hpos_a).2 ⟨a, u, ha, hu, hdu, rfl⟩
  · exact (hrepr _ hpos_b).2 ⟨b, v, hb, hv, hdv, rfl⟩
  · rw [heq]
    exact (hrepr _ hpos_c).2 ⟨c, w, hc, hw, hdw, rfl⟩

/-- The fourth-power formulation is equivalent to the primitive triple once the
factorization lemma is available. -/
lemma weighted_iff (hrepr : H1) : H2 ↔ OMA.R_Erdos939_erdos_939_R1.H1 := by
  refine ⟨main hrepr, ?_⟩
  rintro ⟨x, y, hx, hy, hcop, hfull_x, hfull_y, hfull_sum⟩
  obtain ⟨a, u, ha, hu, hdu, heq_x⟩ := (hrepr x hx).1 hfull_x
  obtain ⟨b, v, hb, hv, hdv, heq_y⟩ := (hrepr y hy).1 hfull_y
  obtain ⟨c, w, hc, hw, hdw, heq_sum⟩ := (hrepr (x + y) (by omega)).1 hfull_sum
  refine ⟨a, b, c, u, v, w, ha, hb, hc, hu, hv, hw, ?_, hdu, hdv, hdw,
    (congrArg₂ Nat.add heq_x heq_y).symm.trans heq_sum⟩
  have hdvd {z s : ℕ} : z ∣ z^4 * s :=
    (dvd_pow_self z (by decide : 4 ≠ 0)).trans (dvd_mul_right _ _)
  exact (hcop.coprime_dvd_left (heq_x.symm ▸ hdvd)).coprime_dvd_right (heq_y.symm ▸ hdvd)

end OMA.R_Erdos939_erdos_939_R1_H1_R1

import OMAReductions.R_Erdos686_erdos_686_variants_four_R1

-- Reduction Erdos686.erdos_686.variants.four.R1.H2.R1 of step Erdos686.erdos_686.variants.four.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1

/-- Divisibilidad entre binomiales en una ventana definida mediante potencias. -/
def H1 : Prop :=
  ∃ k ≥ 3, ∃ a b : ℕ, k ≤ a ∧ a + k ≤ b ∧
    3 * a ^ k < b ^ k ∧ (b + 1 - k) ^ k < 5 * (a + 1 - k) ^ k ∧
    a.choose k ∣ b.choose k

/-- Cotas del cociente de binomiales mediante las potencias de los extremos. -/
def H2 : Prop :=
  ∀ k a b : ℕ, k ≤ a → a ≤ b →
    b ^ k * a.choose k ≤ a ^ k * b.choose k ∧
    (a + 1 - k) ^ k * b.choose k ≤ (b + 1 - k) ^ k * a.choose k

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_four_R1.H2 := by
  rintro ⟨k, hk, a, b, hka, hab, hlower, hupper, ⟨q, hq⟩⟩ hbounds
  obtain ⟨hleft, hright⟩ := hbounds k a b hka (by omega)
  have hapos : 0 < a.choose k := Nat.choose_pos hka
  have hl : 3 * a.choose k < b.choose k := by
    apply lt_of_mul_lt_mul_left' (a := a ^ k)
    calc
      a ^ k * (3 * a.choose k) = (3 * a ^ k) * a.choose k := by ac_rfl
      _ < b ^ k * a.choose k := Nat.mul_lt_mul_of_pos_right hlower hapos
      _ ≤ a ^ k * b.choose k := hleft
  have hu : b.choose k < 5 * a.choose k := by
    apply lt_of_mul_lt_mul_left' (a := (a + 1 - k) ^ k)
    calc
      (a + 1 - k) ^ k * b.choose k ≤ (b + 1 - k) ^ k * a.choose k := hright
      _ < (5 * (a + 1 - k) ^ k) * a.choose k :=
        Nat.mul_lt_mul_of_pos_right hupper hapos
      _ = (a + 1 - k) ^ k * (5 * a.choose k) := by ac_rfl
  have hqlo : 3 < q := by
    rw [hq, mul_comm (a.choose k) q] at hl
    exact lt_of_mul_lt_mul_right' hl
  have hqhi : q < 5 := by
    rw [hq, mul_comm (a.choose k) q] at hu
    exact lt_of_mul_lt_mul_right' hu
  have hq4 : q = 4 := by omega
  exact ⟨k, hk, a, b, hka, hab, by simpa [hq4, mul_comm] using hq⟩

end OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1

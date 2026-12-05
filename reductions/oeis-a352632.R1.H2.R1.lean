import OMAReductions.R_oeis_a352632_R1

-- Reduction oeis-a352632.R1.H2.R1 of step oeis-a352632.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a352632_R1_H2_R1

private def HasBalancedDivisor (n : ℕ) : Prop :=
  ∃ c d u : ℕ, c ^ 4 + 2 * d ^ 4 < n ∧
    let m := n - (c ^ 4 + 2 * d ^ 4)
    u ∣ m ∧ u ^ 2 ≤ m ∧ m < 2 * u ^ 2

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n % 2 = 1 →
    (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) → HasBalancedDivisor n

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n % 2 = 0 →
    (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) → HasBalancedDivisor n

private theorem represent_of_residue {n : ℕ} (h : HasBalancedDivisor n) :
    ∃ a b c d : ℕ, 0 < a ∧ (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n := by
  obtain ⟨c, d, u, hs, hd, hlo, hhi⟩ := h
  let m := n - (c ^ 4 + 2 * d ^ 4)
  let v := m / u
  change u ∣ m at hd
  change u ^ 2 ≤ m at hlo
  change m < 2 * u ^ 2 at hhi
  have huv : u * v = m := Nat.mul_div_cancel' hd
  have hu : 0 < u := by
    by_contra h
    have hz : u = 0 := by omega
    simp [hz] at hhi
  have hle : u ≤ v := by
    apply (Nat.mul_le_mul_left_iff hu).mp
    simpa only [← pow_two, huv] using hlo
  have hlt : v < 2 * u := by
    apply (Nat.mul_lt_mul_left hu).mp
    calc
      u * v = m := huv
      _ < 2 * u ^ 2 := hhi
      _ = u * (2 * u) := by ring
  have ha : 2 * u - v + (v - u) = u := by omega
  have hb : 2 * u - v + 2 * (v - u) = v := by omega
  have hm : m + (c ^ 4 + 2 * d ^ 4) = n := Nat.sub_add_cancel hs.le
  refine ⟨2 * u - v, v - u, c, d, by omega, ?_⟩
  rw [ha, hb, huv, add_assoc, hm]

set_option maxRecDepth 4000 in
private theorem small_residue_bounded :
    ∀ n : Fin 201, 0 < n.val →
      ∃ (c d : Fin 4) (u : Fin 15),
        c.val ^ 4 + 2 * d.val ^ 4 < n.val ∧
          let m := n.val - (c.val ^ 4 + 2 * d.val ^ 4)
          u.val ∣ m ∧ u.val ^ 2 ≤ m ∧ m < 2 * u.val ^ 2 := by
  decide

private theorem small_residue {n : ℕ} (hn : 0 < n) (hbound : n ≤ 200) :
    HasBalancedDivisor n := by
  obtain ⟨c, d, u, h⟩ := small_residue_bounded ⟨n, by omega⟩ hn
  exact ⟨c.val, d.val, u.val, h⟩

theorem main : H1 → H2 → OMA.R_oeis_a352632_R1.H2 := by
  intro hOdd hEven
  suffices hall : ∀ n : ℕ, 0 < n →
      ∃ a b c d : ℕ, 0 < a ∧ (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n by
    exact fun n _ hn => hall n hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hbound : n ≤ 200
    · exact represent_of_residue (small_residue hn hbound)
    by_cases hfree : ∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n
    · apply represent_of_residue
      have hlarge : 200 < n := by omega
      by_cases heven : n % 2 = 0
      · exact hEven n hlarge heven hfree
      · exact hOdd n hlarge (by omega) hfree
    · obtain ⟨k, hbad⟩ := not_forall.mp hfree
      obtain ⟨hk, hnd⟩ := not_forall.mp hbad
      obtain ⟨m, rfl⟩ := not_not.mp hnd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hk4 : 1 < k ^ 4 := Nat.one_lt_pow (by decide) hk
      have hlt : m < k ^ 4 * m := by
        simpa using Nat.mul_lt_mul_of_pos_right hk4 hm
      obtain ⟨a, b, c, d, ha, hr⟩ := ih m hlt hm
      have hk2 : 0 < k ^ 2 := Nat.pow_pos (by omega)
      refine ⟨k ^ 2 * a, k ^ 2 * b, k * c, k * d, Nat.mul_pos hk2 ha, ?_⟩
      calc
        _ = k ^ 4 * ((a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4) := by ring
        _ = _ := by rw [hr]

end OMA.R_oeis_a352632_R1_H2_R1

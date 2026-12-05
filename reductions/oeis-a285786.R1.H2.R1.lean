import OMAReductions.R_oeis_a285786_R1

-- Reduction oeis-a285786.R1.H2.R1 of step oeis-a285786.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a285786_R1_H2_R1

/-- The Oppermann interval above `k * (k + 1)` when the preceding interval meets a doubled square. -/
def H1 : Prop :=
  ∀ k : ℕ,
    (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) →
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

/-- The Oppermann interval above `(k + 1) ^ 2` when the preceding interval meets a doubled square. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) →
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1.H2 := by
  intro h1 h2 n hn _
  let m := n - 1
  have hm : 150 ≤ m := by
    dsimp [m]
    omega
  have hn' : m + 1 = n := by
    dsimp [m]
    omega
  change ∃ p : ℕ, Nat.Prime p ∧ 2 * m ^ 2 < p ∧ p ≤ 2 * n ^ 2
  rw [← hn']
  let k := Nat.sqrt (2 * m ^ 2)
  have hlo : k ^ 2 ≤ 2 * m ^ 2 := Nat.sqrt_le' _
  have hhi : 2 * m ^ 2 < (k + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hk : k ≤ 2 * m :=
    Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by nlinarith))
  rcases le_or_gt (2 * m ^ 2) (k * (k + 1)) with hmid | hmid
  · obtain ⟨p, hp, hp₁, hp₂⟩ := h1 k ⟨m, hm, hlo, hmid⟩
    have hend : (k + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by
      nlinarith only [hlo, hk]
    exact ⟨p, hp, hmid.trans_lt hp₁, hp₂.le.trans hend⟩
  · obtain ⟨p, hp, hp₁, hp₂⟩ := h2 k ⟨m, hm, hmid, hhi⟩
    have hend : (k + 1) * (k + 2) ≤ 2 * (m + 1) ^ 2 := by
      nlinarith only [hmid, hk]
    exact ⟨p, hp, hhi.trans hp₁, hp₂.le.trans hend⟩

end OMA.R_oeis_a285786_R1_H2_R1

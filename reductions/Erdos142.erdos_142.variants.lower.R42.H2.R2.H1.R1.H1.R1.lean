import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1

/-- A cyclic supersaturation bound, counting all start and difference pairs,
including the constant progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∃ B : ℝ, ∀ (j : ℕ) (S : Finset ℕ),
    S ⊆ Finset.range (2 ^ (j + 2)) →
    B * (2 : ℝ) ^ j < (S.card : ℝ) * ((j : ℝ) + 1) ^ 2 →
    2 * S.card ≤ ((S ×ˢ Finset.range (2 ^ (j + 2))).filter
      (fun p => ∀ i ∈ Finset.range k, (p.1 + i * p.2) % (2 ^ (j + 2)) ∈ S)).card

/-- On an interval shorter than half the modulus, more representations than
constant progressions force a genuine integer progression in one orientation. -/
def H2 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → 0 < N → S ⊆ Finset.Ico N (2 * N) →
    S.card < ((S ×ˢ Finset.range (4 * N)).filter
      (fun p => ∀ i ∈ Finset.range k, (p.1 + i * p.2) % (4 * N) ∈ S)).card →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1.H1 := by
  intro hcount hlift k hk he
  obtain ⟨B, hB⟩ := hcount k hk he
  refine ⟨max B 0, ?_⟩
  intro j S hbox hlarge
  have hpow : (0 : ℝ) < 2 ^ j := by positivity
  have hnonneg := mul_nonneg (le_max_right B 0) hpow.le
  have hpos : 0 < S.card := by
    by_contra! h
    have hz : S.card = 0 := by omega
    simp [hz] at hlarge
    linarith
  have hmod : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  have hbox' : S ⊆ Finset.Ico (2 ^ j) (2 * 2 ^ j) := by
    simpa [pow_succ, Nat.mul_comm] using hbox
  have hrange : S ⊆ Finset.range (2 ^ (j + 2)) := by
    intro x hx
    have hu := (Finset.mem_Ico.mp (hbox' hx)).2
    rw [Finset.mem_range, hmod]
    omega
  have hc := hB j S hrange (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_max_left B 0) hpow.le) hlarge)
  rw [hmod] at hc
  apply hlift k (2 ^ j) S (by omega) (by positivity) hbox'
  exact lt_of_lt_of_le (by omega) hc

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1

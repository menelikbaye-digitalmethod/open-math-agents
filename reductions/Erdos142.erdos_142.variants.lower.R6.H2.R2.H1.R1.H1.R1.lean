import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1

/-! A reduction of cyclic progression counting to interval forcing and affine averaging. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1_H1_R1

/-- Inverse form of the quasipolynomial interval extremal bound at density
half of δ. Enlarging the interval threshold absorbs the fourth power cost. -/
def H1 : Prop :=
  ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ M : ℕ, 4 ≤ δ * M ∧ (M : ℝ) ^ 4 ≤ Real.exp (C * Real.log (2 / δ) ^ B) ∧
      ∀ S : Finset ℕ, S ⊆ Finset.range M → δ * M ≤ 2 * S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 4 → a + i * d ∈ S

/-- Average the occupancy of length M affine intervals over starts and
nonzero slopes. At least a δ/2 fraction reach half the mean. A fixed cyclic
progression has at most M squared choices of its two starting indices.
For p smaller than M, a single constant progression suffices. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ E : Finset (ZMod p), 0 < E.card →
    ∀ (M : ℕ) (δ : ℝ), δ = (E.card : ℝ) / p → 4 ≤ δ * M →
      (∀ S : Finset ℕ, S ⊆ Finset.range M → δ * M ≤ 2 * S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 4 → a + i * d ∈ S) →
      (p : ℝ) ^ 2 / (M : ℝ) ^ 4 ≤
        (((E ×ˢ E).filter (fun z =>
          2 * z.2 - z.1 ∈ E ∧ 3 * z.2 - 2 * z.1 ∈ E)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1.H1 := by
  rintro ⟨C, B, hC, hB, hlength⟩ haverage
  refine ⟨C, B, hC, hB, ?_⟩
  intro p hp hp5 E hE
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : E.card ≤ p := by simpa using E.card_le_univ
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hE' : (0 : ℝ) < E.card := by exact_mod_cast hE
  let δ := (E.card : ℝ) / p
  have hδ : 0 < δ := div_pos hE' hp'
  have hδle : δ ≤ 1 := (div_le_one hp').mpr (by exact_mod_cast hcard)
  obtain ⟨M, hM, hcost, hforce⟩ := hlength δ hδ hδle
  have hpos : 0 < M := by
    by_contra! h
    norm_num [show M = 0 by omega] at hM
  have harg : 2 / δ = 2 * (p : ℝ) / E.card := by
    dsimp [δ]
    field_simp
  rw [harg] at hcost
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hcost).trans
    (haverage p hp hp5 E hE M δ rfl hM hforce)

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1_H1_R1

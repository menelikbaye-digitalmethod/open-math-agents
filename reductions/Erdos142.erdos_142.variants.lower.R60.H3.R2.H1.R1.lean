import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1

open Filter Real

/-- Quantitative Szemerédi at reciprocal density at most r. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ N r : ℕ, 0 < r →
    C * (1 + log (r : ℝ)) ^ C ≤ log (N : ℝ) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → N ≤ r * A.card → 0 < N →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- A member of any finite cover captures at least the average share. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (q : ℕ) (U : Fin q → Set ℕ), s.Nonempty →
    (∀ x ∈ s, ∃ j, x ∈ U j) →
    ∃ (j : Fin q) (A : Finset ℕ), A ⊆ s ∧ (A : Set ℕ) ⊆ U j ∧ s.card ≤ q * A.card

/-- Fixed powers of the iterated logarithm fit below the interval logarithm. -/
def H3 : Prop :=
  ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r →
    (r : ℝ) ≤ 4 * log (N : ℝ) ^ 3 →
    C * (1 + log (r : ℝ)) ^ C ≤ log (N : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2.H1 := by
  intro hdensity hcover hgrowth k hk _
  obtain ⟨C, hC⟩ := hdensity k hk
  filter_upwards [hgrowth C, eventually_ge_atTop 1] with N hN hpos
  intro q hq U hU
  obtain ⟨j, A, hsub, hcolor, hsize⟩ :=
    hcover _ q U ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hpos⟩⟩ hU
  have hqpos : 0 < q := Nat.zero_lt_of_lt j.isLt
  simp [Nat.card_Icc] at hsize
  obtain ⟨a, d, hd, hterms⟩ := hC N q hqpos (hN q hqpos hq) A hsub hsize hpos
  exact ⟨j, a, d, hd, fun i hi => hcolor (hterms i hi)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1

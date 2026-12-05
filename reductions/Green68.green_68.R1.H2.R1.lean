import OMAReductions.R_Green68_green_68_R1

-- Reduction Green68.green_68.R1.H2.R1 of step Green68.green_68.R1.H2

/-!
# Splitting the sub-Voloch regime of Green 68 at `(1 / 2) p`

Reduces `OMA.R_Green68_green_68_R1.H2` (`green_68` for arcs of size at most `(44 / 45) p + 8 / 9`)
by unconditionally discharging the small-set (`|A| ≤ ε p`) and large-`ε` (`1 ≤ ε`) regimes via
`F = MvPolynomial.X 0`, and splitting the remaining regime `0 < ε < 1`, `ε p < |A|` at `(1 / 2) p`:
* `H1`: medium arcs with `ε p < |A| ≤ (1 / 2) p`.
* `H2`: large sub-Voloch arcs with `(1 / 2) p < |A| ≤ (44 / 45) p + 8 / 9`.
-/

namespace OMA.R_Green68_green_68_R1_H2_R1

open Green68

private lemma exists_cubic_of_card_le {p : ℕ} [Fact p.Prime] {ε : ℝ}
    (A : Finset (Fin 2 → ZMod p)) (hA : (A.card : ℝ) ≤ ε * p) :
    ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
      (numOffCurve F A : ℝ) ≤ ε * p := by
  refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    norm_num
  · have hle : numOffCurve (MvPolynomial.X 0) A ≤ A.card := Finset.card_filter_le _ _
    exact le_trans (Nat.cast_le.mpr hle) hA

private lemma card_le_of_le_voloch {p : ℕ} {A : Finset (Fin 2 → ZMod p)}
    (hc : (A.card : ℝ) ≤ (44 : ℝ) / 45 * p + 8 / 9) :
    (A.card : ℝ) ≤ p := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hlt : (A.card : ℝ) < ((p + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))

/-- Medium arcs: `0 < ε < 1` and `ε p < |A| ≤ (1 / 2) p`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      ε * p < (A.card : ℝ) ∧ (A.card : ℝ) ≤ (1 : ℝ) / 2 * p →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
          (numOffCurve F A : ℝ) ≤ ε * p

/-- Large sub-Voloch arcs: `0 < ε < 1` and `(1 / 2) p < |A| ≤ (44 / 45) p + 8 / 9`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      (1 : ℝ) / 2 * p < (A.card : ℝ) ∧ (A.card : ℝ) ≤ (44 : ℝ) / 45 * p + 8 / 9 →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
          (numOffCurve F A : ℝ) ≤ ε * p

theorem main : H1 → H2 → OMA.R_Green68_green_68_R1.H2 := by
  intro h1 h2 ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨10, fun p _ _ A _ hc => ?_⟩
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hcard : (A.card : ℝ) ≤ ε * p := by
      calc (A.card : ℝ) ≤ p := card_le_of_le_voloch hc
        _ = 1 * p := (one_mul _).symm
        _ ≤ ε * p := mul_le_mul_of_nonneg_right hε1 hp0
    exact exists_cubic_of_card_le A hcard
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    obtain ⟨p1, hp1⟩ := h1 ε hε hε_lt
    obtain ⟨p2, hp2⟩ := h2 ε hε hε_lt
    refine ⟨max (max p1 p2) 10, fun p _ hp A hA hc => ?_⟩
    by_cases hsmall : (A.card : ℝ) ≤ ε * p
    · exact exists_cubic_of_card_le A hsmall
    · have hgt : ε * p < (A.card : ℝ) := lt_of_not_ge hsmall
      by_cases hmid : (A.card : ℝ) ≤ (1 : ℝ) / 2 * p
      · exact hp1 p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp) A hA ⟨hgt, hmid⟩
      · exact hp2 p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp) A hA
          ⟨lt_of_not_ge hmid, hc⟩

end OMA.R_Green68_green_68_R1_H2_R1

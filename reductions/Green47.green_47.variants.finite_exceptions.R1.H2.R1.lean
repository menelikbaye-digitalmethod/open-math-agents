import OMAReductions.R_Green47_green_47_variants_finite_exceptions_R1

/-!
Reduces `OMA.R_Green47_green_47_variants_finite_exceptions_R1.H2` by discharging
finite sets `A` unconditionally, removing the nonnegativity guard `(m : ℤ) * a + b ≥ 0`
via enlarging the finite exception set `F`, and splitting infinite sets `A` into
those containing an even element (`H1`) and those consisting solely of odd elements (`H2`).
-/

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R1_H2_R1

open Filter

private lemma finite_case (A : Set ℕ) (hFin : A.Finite) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ F : Finset ℕ,
      (∀ a ∈ A, a ∉ F → 0 ≤ (m : ℤ) * a + b) ∧
      ∀ᶠ p : ℕ in atTop, p.Prime →
        ∀ a ∈ A, a ∉ F → IsSquare (((m : ℤ) * a + b : ℤ) : ZMod p) := by
  refine ⟨1, Nat.one_pos, 0, hFin.toFinset, ?_, Eventually.of_forall ?_⟩
  · intro a ha haF
    exact absurd (hFin.mem_toFinset.mpr ha) haF
  · intro p _ a ha haF
    exact absurd (hFin.mem_toFinset.mpr ha) haF

private lemma add_nonneg_guard (A : Set ℕ)
    (h : ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ F : Finset ℕ,
      ∀ᶠ p : ℕ in atTop, p.Prime →
        ∀ a ∈ A, a ∉ F → IsSquare (((m : ℤ) * a + b : ℤ) : ZMod p)) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ F : Finset ℕ,
      (∀ a ∈ A, a ∉ F → 0 ≤ (m : ℤ) * a + b) ∧
      ∀ᶠ p : ℕ in atTop, p.Prime →
        ∀ a ∈ A, a ∉ F → IsSquare (((m : ℤ) * a + b : ℤ) : ZMod p) := by
  rcases h with ⟨m, hm, b, F, hmod⟩
  refine ⟨m, hm, b, F ∪ Finset.range b.natAbs, ?_, ?_⟩
  · intro a _ haF'
    have hge : b.natAbs ≤ a := by
      by_contra hlt
      exact haF' (Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have hma : (a : ℤ) ≤ (m : ℤ) * a := by nlinarith
    have hba : (b.natAbs : ℤ) ≤ a := by exact_mod_cast hge
    have hneg : 0 ≤ (b.natAbs : ℤ) + b := by omega
    linarith
  · filter_upwards [hmod] with p hp hprime a ha haF'
    exact hp hprime a ha fun haF => haF' (Finset.mem_union_left _ haF)

def H1 : Prop :=
  ∀ A : Set ℕ,
    A.Infinite →
    (∃ a ∈ A, a % 2 = 0) →
    (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    ¬ ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100)) →
    ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ F : Finset ℕ,
      ∀ᶠ p : ℕ in atTop, p.Prime →
        ∀ a ∈ A, a ∉ F → IsSquare (((m : ℤ) * a + b : ℤ) : ZMod p)

def H2 : Prop :=
  ∀ A : Set ℕ,
    A.Infinite →
    (∀ a ∈ A, a % 2 = 1) →
    (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    ¬ ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100)) →
    ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ F : Finset ℕ,
      ∀ᶠ p : ℕ in atTop, p.Prime →
        ∀ a ∈ A, a ∉ F → IsSquare (((m : ℤ) * a + b : ℤ) : ZMod p)

section Proof

theorem main : H1 → H2 → OMA.R_Green47_green_47_variants_finite_exceptions_R1.H2 := by
  intro h1 h2 A hResidue hGrowth
  by_cases hFin : A.Finite
  · exact finite_case A hFin
  · have hInf : A.Infinite := hFin
    by_cases hEven : ∃ a ∈ A, a % 2 = 0
    · exact add_nonneg_guard A (h1 A hInf hEven hResidue hGrowth)
    · have hOdd : ∀ a ∈ A, a % 2 = 1 := by
        intro a ha
        have hne : a % 2 ≠ 0 := fun heq => hEven ⟨a, ha, heq⟩
        omega
      exact add_nonneg_guard A (h2 A hInf hOdd hResidue hGrowth)

end Proof

end OMA.R_Green47_green_47_variants_finite_exceptions_R1_H2_R1

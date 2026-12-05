import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R2.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R2.H1
-- Credit: @Salofe

/-!
# Gowers differencing for the U^(k-1) inverse step (k ≥ 5)

The step asks: a dense subset `S` of `ZMod p` whose balanced function `f = 1_S - α` has a large
Gowers `U^(k-1)` cube sum contains a nontrivial `k`-term progression. We split it into:
- `H1` (differencing and popularity): for any 1-bounded real `f` on `ZMod p` and any `s`, if the
  `U^(s+1)` cube sum of `f` is at least `p^(s+2) η`, then at least `p η / 2` shifts `t` have a
  multiplicative derivative `Δ_t f = f(·) f(· + t)` whose `U^s` cube sum is at least `p^(s+1) η / 2`.
  This is the cube-splitting identity (peel off the first cube coordinate) plus the trivial bound
  `p^(s+1)` on each derivative cube sum and a pigeonhole count.
- `H2` (inverse step in derivative form): for each `k ≥ 5`, a dense `S` for which many derivatives
  of `f` have a large `U^(k-2)` cube sum contains a nontrivial `k`-term progression.
With `s = k - 2`, `H1` turns the hypothesis of the step into the hypothesis of `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R2

open Finset Filter Real

/-- Gowers differencing plus popularity: a large `U^(s+1)` cube sum of a 1-bounded function forces
many shifts `t` whose derivative `x ↦ f x * f (x + t)` has a large `U^s` cube sum. -/
def H1 : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ), (∀ x : ZMod p, |f x| ≤ 1) →
    (p : ℝ) ^ (s + 2) * η ≤
      ∑ x : ZMod p, ∑ h : Fin (s + 1) → ZMod p,
        ∏ ω : Fin (s + 1) → Bool, f (x + ∑ j : Fin (s + 1), if ω j then h j else 0) →
    ∃ T : Finset (ZMod p), (p : ℝ) * η / 2 ≤ (T.card : ℝ) ∧
      ∀ t ∈ T, (p : ℝ) ^ (s + 1) * η / 2 ≤
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ τ : Fin s → Bool,
            (f (x + ∑ j : Fin s, if τ j then h j else 0) *
              f (x + t + ∑ j : Fin s, if τ j then h j else 0))

/-- Inverse step in derivative form: for each `k ≥ 5`, a sufficiently dense subset of `ZMod p`
for which at least `p η / 2` derivatives of the balanced function have a large Gowers `U^(k-2)`
cube sum contains a nontrivial `k`-term arithmetic progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ S : Finset (ZMod p),
      let α : ℝ := (S.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1))
      (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (S.card : ℝ) →
      (∃ T : Finset (ZMod p), (p : ℝ) * η / 2 ≤ (T.card : ℝ) ∧
        ∀ t ∈ T, (p : ℝ) ^ (k - 1) * η / 2 ≤
          ∑ x : ZMod p, ∑ h : Fin (k - 2) → ZMod p,
            ∏ τ : Fin (k - 2) → Bool,
              (f (x + ∑ j : Fin (k - 2), if τ j then h j else 0) *
                f (x + t + ∑ j : Fin (k - 2), if τ j then h j else 0))) →
      ∃ x d : ZMod p, d ≠ 0 ∧ ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ S

/-- `H1` with `s = k - 2` converts the large `U^(k-1)` cube sum into the hypothesis of `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hev⟩ := h2 k hk
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev] with p hp
  intro _ S α f hdens hcube
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp0.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one hp0]
    have hc' : S.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ S
    rw [ZMod.card] at hc'
    exact_mod_cast hc'
  have hbd : ∀ x : ZMod p, |f x| ≤ 1 := by
    intro x
    show |(if x ∈ S then (1 : ℝ) else 0) - α| ≤ 1
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  exact hp S hdens (h1 p m f _ hbd hcube)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R2

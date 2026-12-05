import OMAStatements.S_wp_erdos_conjecture_on_arithmetic_progressions

-- Reduction wp-erdos-conjecture-on-arithmetic-progressions.R1 of Erdős conjecture on arithmetic progressions
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős conjecture on arithmetic progressions: lengths `k ≤ 2` proved here, `k = 3`, `k ≥ 4`

The lengths `k ≤ 2` are proved in this file. A set whose reciprocal sum diverges is infinite
(a finite sum converges), so it has two elements `a < b`, and `a, a + (b - a)` is a nonconstant
progression of length two; its initial segments give lengths zero and one.

What is left is split by the length.

* `H1`: progressions of length three.
* `H2`: progressions of every length `k ≥ 4`.
-/

namespace OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R1

open OMA.S_wp_erdos_conjecture_on_arithmetic_progressions

/-- Divergence of the reciprocal sum forces a nonconstant progression of length three. -/
def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → ¬ Summable (fun a : A => (a.val : ℝ)⁻¹) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 3, a + i.val * d ∈ A

/-- Divergence of the reciprocal sum forces nonconstant progressions of every length `k ≥ 4`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → ¬ Summable (fun a : A => (a.val : ℝ)⁻¹) →
    ∀ k : ℕ, 4 ≤ k → ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A

/-- A set whose reciprocal sum diverges is infinite. -/
lemma infinite_of_not_summable (A : Set ℕ) (h : ¬ Summable (fun a : A => (a.val : ℝ)⁻¹)) :
    A.Infinite := by
  intro hfin
  haveI : Finite A := Set.finite_coe_iff.mpr hfin
  exact h Summable.of_finite

/-- An infinite set of naturals contains nonconstant progressions of every length `k ≤ 2`. -/
lemma small_case (A : Set ℕ) (hinf : A.Infinite) (k : ℕ) (hk : k < 3) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A := by
  obtain ⟨a, ha⟩ := hinf.nonempty
  obtain ⟨b, hb, hab⟩ := hinf.exists_gt a
  refine ⟨a, b - a, by omega, fun i => ?_⟩
  have hi : i.val = 0 ∨ i.val = 1 := by
    have := i.2
    omega
  rcases hi with h0 | h1
  · rw [h0]
    simpa using ha
  · rw [h1]
    have hsum : a + 1 * (b - a) = b := by omega
    rw [hsum]
    exact hb

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_erdos_conjecture_on_arithmetic_progressions.main := by
  intro h1 h2 A h0 hns k
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · exact small_case A (infinite_of_not_summable A hns) k h3
  · rcases Nat.lt_or_ge k 4 with h4 | h4
    · have hk : k = 3 := by omega
      subst hk
      exact h1 A h0 hns
    · exact h2 A h0 hns k h4

end OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R1

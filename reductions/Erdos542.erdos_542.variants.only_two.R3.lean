import FormalConjectures.ErdosProblems.«542»

/-!
# Range and denominator reduction of the two-exception conjecture

The resolved small case is adapted from the reductions by ivillar and mrnato255.
The four steps separate out a finite interval, the fixed-denominator estimates,
a bounded quotient range, and the remaining unbounded weighted packing problem.

The numerical bounds motivating H1 through H3 are supplied by rational
certificates. The finite cover charges each weighted clique at most once and
extends each anchor by the reciprocal mass of the newly admitted integers.
For fixed denominators, factor the remaining candidates into smooth classes.
Within the part supported on 2 and 3 their exponents form a divisibility
antichain. This improves the tail estimate for the fixed denominator 23.
-/

open scoped BigOperators

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R3

/-- The finite interval beyond the two exceptional thresholds. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 12 ≤ n → n ≤ 250000 → Erdos542.IsLcmFree n A →
    (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

/-- The remaining fixed small denominators can be screened uniformly in the threshold. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 250000 < n → Erdos542.IsLcmFree n A →
    (∃ a ∈ A, 2 ≤ a ∧ a ≤ 28) → (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

/-- The bounded quotient range, covered by periodic divisor weights. -/
def H3 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 250000 < n → Erdos542.IsLcmFree n A →
    (∀ a ∈ A, n < 1001 * a) → (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

/-- The remaining range after taking the largest selected denominator as the threshold. -/
def H4 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 250000 < n → n ∈ A → Erdos542.IsLcmFree n A →
    (∀ a ∈ A, 29 ≤ a) → (∃ a ∈ A, 1001 * a ≤ n) → (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

/-- Kernel computation over the `2 ^ 11` subsets of `{1, …, 11}`. -/
lemma small_dec : ∀ A ∈ (Finset.Icc 1 11).powerset, 27720 < ∑ a ∈ A, 27720 / a →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∈ A, c < Nat.lcm a b) →
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  decide +kernel

lemma dvd_27720 : ∀ a ∈ Finset.Icc 1 11, a ∣ 27720 := by
  decide

/-- The conjecture for `n ≤ 11`. -/
lemma small {n : ℕ} {A : Finset ℕ} (hn : n ≤ 11) (hA : Erdos542.IsLcmFree n A)
    (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) : A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  have hsub : A ⊆ Finset.Icc 1 11 := fun a ha => by
    have := Finset.mem_Icc.mp (hA.1 ha)
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  have hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∈ A, c < Nat.lcm a b := by
    intro a ha b hb hab c hc
    have h1 : n < Nat.lcm a b := hA.2 ha hb hab
    have h2 := (Finset.mem_Icc.mp (hA.1 hc)).2
    omega
  have hnat : 27720 < ∑ a ∈ A, 27720 / a := by
    have hterm : ∀ a ∈ A, ((27720 / a : ℕ) : ℝ) = 27720 * ((1 : ℝ) / a) := by
      intro a ha
      have hd := dvd_27720 a (hsub ha)
      have ha0 : (a : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.mp (hsub ha)).1
        exact_mod_cast (by omega : a ≠ 0)
      rw [Nat.cast_div hd ha0]
      push_cast
      ring
    have hcast : ((∑ a ∈ A, 27720 / a : ℕ) : ℝ) = 27720 * ∑ a ∈ A, (1 : ℝ) / a := by
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl hterm
    have hr : (27720 : ℝ) < ((∑ a ∈ A, 27720 / a : ℕ) : ℝ) := by
      rw [hcast]
      linarith
    exact_mod_cast hr
  exact small_dec A (Finset.mem_powerset.mpr hsub) hnat hpair

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos542.erdos_542.variants.only_two := by
  intro hfinite hsmall hband hcore n A hA hsum
  classical
  have hne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    norm_num at hsum
  let t := A.max' hne
  have ht : t ∈ A := Finset.max'_mem _ _
  have htn : t ≤ n := (Finset.mem_Icc.mp (hA.1 ht)).2
  have htA : Erdos542.IsLcmFree t A := by
    refine ⟨fun a ha => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA.1 ha)).1,
      Finset.le_max' A a ha⟩, ?_⟩
    intro a ha b hb hbne
    exact htn.trans_lt (hA.2 ha hb hbne)
  by_cases htSmall : t ≤ 11
  · exact small htSmall htA hsum
  exfalso
  apply not_le_of_gt hsum
  by_cases htFinite : t ≤ 250000
  · exact hfinite t A (by omega) htFinite htA
  by_cases hone : 1 ∈ A
  · have heq : A = {1} := by
      apply Finset.Subset.antisymm
      · intro a ha
        apply Finset.mem_singleton.mpr
        by_contra hne'
        have hp : t < Nat.lcm a 1 := htA.2 ha hone hne'
        rw [Nat.lcm_one_right] at hp
        exact (not_lt_of_ge (Finset.le_max' A a ha)) hp
      · simpa using hone
    simp [heq]
  by_cases hfixed : ∃ a ∈ A, 2 ≤ a ∧ a ≤ 28
  · exact hsmall t A (by omega) htA hfixed
  by_cases hbounded : ∀ a ∈ A, t < 1001 * a
  · exact hband t A (by omega) htA hbounded
  apply hcore t A (by omega) ht htA
  · intro a ha
    have hp := (Finset.mem_Icc.mp (htA.1 ha)).1
    have hna : a ≠ 1 := by
      intro eq
      exact hone (eq ▸ ha)
    by_contra! h
    exact hfixed ⟨a, ha, by omega, by omega⟩
  · push Not at hbounded
    exact hbounded

end OMA.R_Erdos542_erdos_542_variants_only_two_R3

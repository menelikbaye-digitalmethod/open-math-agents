import OMAStatements.S_oeis_a237837

-- Reduction oeis-a237837.R1 of A237837: Number of primes p < n such that the number of Sophie Germain primes among 1, ..., n-p is a cube.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a237837_R1

open OMA.S_oeis_a237837

/-- A quantitative bound on the distance back to an ordinary prime. -/
def H1 : Prop :=
  ∀ y : ℕ, 2 ≤ y → ∃ p : ℕ, p.Prime ∧ p ≤ y ∧
    y - p < 18 + 2 * (Nat.log 2 (y / 40)) ^ 2 / 3

/-- A chain of cube-count intervals. Its widths pay for the ordinary prime
search up to the next starting point. The chain may skip short intervals. -/
def H2 : Prop :=
  ∃ a b : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ a 0 + 2 ≤ 172 ∧
    ∀ i, ∃ k : ℕ, a i ≤ b i ∧ sophieGermainCount (a i) = k ^ 3 ∧
      sophieGermainCount (b i) = k ^ 3 ∧
      18 + 2 * (Nat.log 2 ((a (i + 1) + 1 - a i) / 40)) ^ 2 / 3 ≤ b i + 1 - a i

lemma sophie_monotone : Monotone sophieGermainCount := by
  intro a b h
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h)

set_option maxRecDepth 4096 in
lemma count_eight_of_window {m : ℕ} (h₁ : 53 ≤ m) (h₂ : m ≤ 82) :
    sophieGermainCount m = 2 ^ 3 := by
  have hlo : sophieGermainCount 53 = 8 := by decide
  have hhi : sophieGermainCount 82 = 8 := by decide
  exact le_antisymm (le_trans (sophie_monotone h₂) hhi.le) (le_trans hlo.ge (sophie_monotone h₁))

lemma sophie_finite_window {n : ℕ} (hn : 53 < n) (hmax : n ≤ 171) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ ∃ x : ℕ, sophieGermainCount (n - p) = x ^ 3 := by
  by_cases h : n = 54
  · subst n
    exact ⟨53, by decide, by decide, 0, by decide⟩
  obtain ⟨p, hp, hlo, hhi⟩ : ∃ p : ℕ, p.Prime ∧ p + 53 ≤ n ∧ n ≤ p + 82 := by
    by_cases h₂ : n ≤ 84
    · exact ⟨2, by decide, by omega, by omega⟩
    by_cases h₃ : n ≤ 113
    · exact ⟨31, by decide, by omega, by omega⟩
    by_cases h₄ : n ≤ 141
    · exact ⟨59, by decide, by omega, by omega⟩
    exact ⟨89, by decide, by omega, by omega⟩
  exact ⟨p, hp, by omega, 2, count_eight_of_window (by omega) (by omega)⟩


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237837.main := by
  rintro hprime ⟨a, b, ha, hpos, hstart, hcubes⟩ n hn
  by_cases hsmall : n ≤ 171
  · exact sophie_finite_window hn hsmall
  let i := Nat.findGreatest (fun j => a j + 2 ≤ n) n
  have hleft : a i + 2 ≤ n :=
    Nat.findGreatest_spec (P := fun j => a j + 2 ≤ n) (m := 0) (Nat.zero_le n) (by omega)
  have hright : n < a (i + 1) + 2 := by
    by_contra! h
    have hindex : i + 1 ≤ a (i + 1) := ha.id_le (i + 1)
    have hin : i + 1 ≤ n := hindex.trans (by omega)
    exact Nat.findGreatest_is_greatest (P := fun j => a j + 2 ≤ n) (n := n)
      (show i < i + 1 by omega) hin h
  obtain ⟨p, hp, hpUpper, hpShort⟩ := hprime (n - a i) (by omega)
  obtain ⟨k, hab, hac, hbc, hwidth⟩ := hcubes i
  have hlog : Nat.log 2 ((n - a i) / 40) ≤ Nat.log 2 ((a (i + 1) + 1 - a i) / 40) :=
    Nat.log_mono_right (Nat.div_le_div_right (by omega))
  have hcost : 18 + 2 * (Nat.log 2 ((n - a i) / 40)) ^ 2 / 3 ≤
      18 + 2 * (Nat.log 2 ((a (i + 1) + 1 - a i) / 40)) ^ 2 / 3 := by gcongr
  have haPos := ha.monotone (Nat.zero_le i)
  refine ⟨p, hp, by omega, k, ?_⟩
  apply le_antisymm
  · exact (sophie_monotone (show n - p ≤ b i by omega)).trans hbc.le
  · exact hac.ge.trans (sophie_monotone (show a i ≤ n - p by omega))

end OMA.R_oeis_a237837_R1

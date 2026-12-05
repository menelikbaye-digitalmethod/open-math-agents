import OMAReductions.R_oeis_a383131_R1

-- Reduction oeis-a383131.R1.H1.R1 of step oeis-a383131.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a383131_R1_H1_R1

open OMA.S_oeis_a383131 (f)

/-- The nonzero periodic points lie on the cycle `1 → 4 → -2 → 1`. -/
def H1 : Prop :=
  ∀ (x : ℤ) (p : ℕ), x ≠ 0 → 0 < p → f^[p] x = x →
    x = 1 ∨ x = 4 ∨ x = -2

/-- Every orbit starting at `3` modulo `16` visits a bounded interval at arbitrarily late times. -/
def H2 : Prop :=
  ∀ n : ℤ, n % 16 = 3 → ∃ B : ℕ, ∀ N : ℕ, ∃ k : ℕ,
    N ≤ k ∧ (f^[k] n).natAbs ≤ B

private lemma iterate_ne_zero {n : ℤ} (hn : n ≠ 0) (k : ℕ) : f^[k] n ≠ 0 := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      generalize f^[k] n = x at ih ⊢
      by_cases he : x % 2 = 0
      · rw [OMA.R_oeis_a383131_R1.f_even he]
        omega
      · rw [OMA.R_oeis_a383131_R1.f_odd (x := x) (by omega)]
        omega

theorem main : H1 → H2 → OMA.R_oeis_a383131_R1.H1 := by
  intro hcycles hreturns n hn
  obtain ⟨B, hB⟩ := hreturns n hn
  let times : Set ℕ := {k | (f^[k] n).natAbs ≤ B}
  have hinf : times.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨k, hk, hkB⟩ := hB (N + 1)
    exact ⟨k, hkB, Nat.lt_of_succ_le hk⟩
  have hmaps : Set.MapsTo (fun k : ℕ => f^[k] n) times (Set.Icc (-(B : ℤ)) (B : ℤ)) := by
    intro k hk
    change (f^[k] n).natAbs ≤ B at hk
    change -(B : ℤ) ≤ f^[k] n ∧ f^[k] n ≤ (B : ℤ)
    omega
  obtain ⟨i, -, j, -, hij, heq⟩ :=
    hinf.exists_lt_map_eq_of_mapsTo hmaps (Set.finite_Icc _ _)
  have hperiod : f^[j - i] (f^[i] n) = f^[i] n := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  have hnonzero : f^[i] n ≠ 0 := iterate_ne_zero (by omega) i
  rcases hcycles (f^[i] n) (j - i) hnonzero (by omega) hperiod with h | h | h
  · exact ⟨i, h⟩
  · refine ⟨2 + i, ?_⟩
    rw [Function.iterate_add_apply, h]
    decide
  · refine ⟨1 + i, ?_⟩
    rw [Function.iterate_add_apply, h]
    decide

end OMA.R_oeis_a383131_R1_H1_R1

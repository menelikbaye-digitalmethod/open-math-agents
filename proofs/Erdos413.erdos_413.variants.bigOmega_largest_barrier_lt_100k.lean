import FormalConjectures.ErdosProblems.«413»

/-! Selfridge's barrier bound. Search backward from each candidate directly to check
that a smaller integer crosses it, rather than storing a table of witnesses. -/

open ArithmeticFunction
open scoped Omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k := by
  have near : ∀ d : Fin 16, 99824 + d.1 + Ω (99824 + d.1) ≤ 99840 := by decide +kernel
  have crosses : ∀ d : Fin 159, ∃ i : Fin 15,
      d.1 + 1 < (d.1 - i.1) + Ω (99840 + (d.1 - i.1)) := by decide +kernel
  refine ⟨⟨by decide, fun m hm => ?_⟩, fun n ⟨hsmall, hbar⟩ => ?_⟩
  · change (m : ℝ) + (Ω m : ℝ) ≤ 99840
    suffices m + Ω m ≤ 99840 by exact_mod_cast this
    by_cases h : m < 99824
    · rcases eq_or_ne m 0 with rfl | hne
      · simp
      · by_contra! hbig
        have hle : 2 ^ Ω m ≤ m := by
          rw [cardFactors_apply]
          exact (List.pow_card_le_prod _ _ fun p hp =>
            (Nat.prime_of_mem_primeFactorsList hp).two_le).trans_eq (Nat.prod_primeFactorsList hne)
        have : 2 ^ 17 ≤ 2 ^ Ω m := pow_le_pow_right₀ (by decide) (by omega)
        omega
    · simpa [show 99824 + (m - 99824) = m by omega] using near ⟨m - 99824, by omega⟩
  · by_contra! hbig
    obtain ⟨i, hi⟩ := crosses ⟨n - 99841, by omega⟩
    dsimp only at hi
    let m := 99840 + (n - 99841 - i.1)
    have hreal : (m : ℝ) + (Ω m : ℝ) ≤ n := hbar m (by dsimp [m]; omega)
    have hbound : m + Ω m ≤ n := by exact_mod_cast hreal
    dsimp [m] at hbound
    omega

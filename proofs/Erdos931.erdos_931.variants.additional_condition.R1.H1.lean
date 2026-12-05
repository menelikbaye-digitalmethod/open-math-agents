import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R1
import Mathlib

/-!
A pair in the set with n₁ > N would have a prime dividing exactly one of the two products,
contradicting equality of the prime factor sets; so n₁ ≤ N and n₂ ≤ 2 (N + k₁): finitely many.
-/

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_additional_condition_R1.H1 := by
  intro h k₁ k₂ hk₂ hk
  obtain ⟨N, hN⟩ := h k₁ k₂ hk₂ hk
  refine Set.Finite.subset ((Set.finite_Iic N).prod (Set.finite_Iic (2 * (N + k₁)))) ?_
  rintro ⟨n₁, n₂⟩ ⟨h1, h2, h3⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  by_contra hcon
  have hn₁ : N < n₁ := by
    by_contra hle
    apply hcon
    constructor <;> omega
  obtain ⟨p, hp, hne⟩ := hN n₁ n₂ hn₁ h1 h2
  apply hne
  have key : ∀ n k : ℕ, (∃ i ∈ Finset.Icc 1 k, p ∣ n + i) ↔
      p ∈ (∏ i ∈ Finset.Icc 1 k, (n + i)).primeFactors := by
    intro n k
    rw [Nat.mem_primeFactors, hp.prime.dvd_finsetProd_iff]
    constructor
    · intro hx
      refine ⟨hp, hx, Finset.prod_ne_zero_iff.mpr fun i hi => ?_⟩
      have := Finset.mem_Icc.mp hi
      omega
    · rintro ⟨-, hx, -⟩
      exact hx
  rw [key, key, h3]

import OMAReductions.R_Erdos386_erdos_386_variants_two_R2
import Mathlib

/-!
A squarefree number is the product of its prime factors; if these are exactly the primes in
[a, b], they are nth Prime i for count a ≤ i < count (b + 1), a run of consecutive primes.
-/

namespace Erdos386Bridge

/-- A squarefree number whose prime divisors are exactly the primes of an interval is a product
of consecutive primes. -/
theorem consecutive (m a b : ℕ) (hsq : Squarefree m)
    (h : ∀ r : ℕ, r.Prime → (r ∣ m ↔ a ≤ r ∧ r ≤ b)) :
    ∃ p q : ℕ, m = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i := by
  have hm0 : m ≠ 0 := hsq.ne_zero
  have hinf := Nat.infinite_setOfPred_prime
  refine ⟨Nat.count Nat.Prime a, Nat.count Nat.Prime (b + 1), ?_⟩
  have himg : (Finset.Ico (Nat.count Nat.Prime a) (Nat.count Nat.Prime (b + 1))).image
      (Nat.nth Nat.Prime) = m.primeFactors := by
    ext r
    simp only [Finset.mem_image, Finset.mem_Ico, Nat.mem_primeFactors]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      have hpr : (Nat.nth Nat.Prime i).Prime := Nat.nth_mem_of_infinite hinf i
      have hci : Nat.count Nat.Prime (Nat.nth Nat.Prime i) = i :=
        Nat.count_nth_of_infinite hinf i
      have ha : a ≤ Nat.nth Nat.Prime i := by
        by_contra hlt
        have := Nat.count_strict_mono hpr (Nat.lt_of_not_le hlt)
        omega
      have hb : Nat.nth Nat.Prime i ≤ b := by
        by_contra hlt
        have := Nat.count_monotone Nat.Prime (show b + 1 ≤ Nat.nth Nat.Prime i by omega)
        omega
      exact ⟨hpr, (h _ hpr).mpr ⟨ha, hb⟩, hm0⟩
    · rintro ⟨hpr, hdvd, -⟩
      obtain ⟨ha, hb⟩ := (h r hpr).mp hdvd
      refine ⟨Nat.count Nat.Prime r, ⟨Nat.count_monotone Nat.Prime ha, ?_⟩, Nat.nth_count hpr⟩
      exact Nat.count_strict_mono hpr (by omega)
  rw [← Finset.prod_image (f := fun r => r)
    (fun i _ j _ hij => Nat.nth_injective hinf hij), himg]
  exact (Nat.prod_primeFactors_of_squarefree hsq).symm

end Erdos386Bridge

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R2.H1 := by
  intro h
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hsq, a, b, hab⟩ := h N
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨n, le_trans (le_max_left _ _) hn, by omega, ?_⟩
  rw [Nat.choose_two_right]
  exact Erdos386Bridge.consecutive _ a b hsq hab

import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1

-- Credit: @futurum-dev for the original proof and its k = 4 witness, which works for k = 2, 3 as well.
-- Only primes occurring in a window factor can have a positive valuation.
-- Checking their higher carries gives a finite certificate for each window.
namespace OMA.Helpers

private def higherCarries (p n : ℕ) : ℕ :=
  ((Finset.Icc 2 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

private theorem finite_higher_window (k n : ℕ) (S : Finset ℕ) (hkn : k < n)
    (hP : ∀ q ∈ S, q.Prime)
    (hf : ∀ i ∈ Finset.range (k+1), n-i ∣ (∏ q ∈ S, q)^2)
    (hs : ∀ p ∈ Finset.range (k+2), p.Prime → p ^ (k+1) ∣ n+1)
    (hm : ∀ p ∈ Finset.Ioc (k+1) (2*k), p.Prime → p ∣ n+1)
    (hc : ∀ i ∈ Finset.range (k+1), ∀ p ∈ S,
        2*k < p → ¬ p ^ (higherCarries p n + 1) ∣ n-i) :
    k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k+1 → p ^ (k+1) ∣ n+1) ∧
      (∀ p : ℕ, p.Prime → k+1 < p → p ≤ 2*k → p ∣ n+1) ∧
      (∀ p : ℕ, p.Prime → 2*k < p → ∀ i : ℕ, i ≤ k →
        (n-i).factorization p ≤ higherCarries p n) := by
  refine ⟨hkn, fun p hp h => hs p (Finset.mem_range.mpr (by omega)) hp,
    fun p hp h₁ h₂ => hm p (Finset.mem_Ioc.mpr ⟨h₁, h₂⟩) hp, ?_⟩
  intro p hp hpk i hi
  by_cases hd : p ∣ n-i
  · have hi' := Finset.mem_range.mpr (by omega : i < k+1)
    have hprod := hp.dvd_of_dvd_pow (hd.trans (hf i hi'))
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hp (hP q hq)).mp hdq
    have hcap := hc i hi' p (heq ▸ hq) hpk
    rw [hp.pow_dvd_iff_le_factorization (by omega)] at hcap
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.Helpers

private def windowSupport : Finset ℕ :=
  {2, 3, 5, 17, 19, 23, 37, 47, 61, 71, 79, 137, 397, 877, 2273, 10037, 19181, 21737, 31069, 51131, 611069, 3644743, 6057937}

private theorem windowSupport_prime : ∀ p ∈ windowSupport, p.Prime := by
  intro p hp
  fin_cases hp <;> norm_num

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1.H1 := by
  intro k h₂ h₄
  interval_cases k <;> refine ⟨22003965899999, OMA.Helpers.finite_higher_window _ _
      windowSupport ?_ windowSupport_prime ?_ ?_ ?_ ?_⟩
  all_goals decide +kernel

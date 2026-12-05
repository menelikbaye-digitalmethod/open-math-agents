import OMAStatements.S_oeis_a092967
import Mathlib

/-!
# OEIS A092967: the conjecture "a(n)-1 has prime(n)-1 divisors" fails at n = 4

Credit: @Squee451. The counterexample was found with Codex (gpt-6-astra) and checked by Claude; the
Lean text was written by Claude (claude-fable-5-2).

Outline. For n = 4 the candidates are the primes p with p - 1 squarefree and all prime divisors of
p - 1 at most 4, that is, in {2, 3}. Such a p - 1 divides 6, so p ≤ 7, and 7 = 6 + 1 is a candidate:
a(4) = 7. But 6 has 4 divisors, while prime(4) - 1 = 7 - 1 = 6.
-/

open OMA.S_oeis_a092967

namespace OMA.A092967Proof

lemma cand_seven : IsCandidate 4 7 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have h6 : (7 - 1 : ℕ) = 2 * 3 := by norm_num
    rw [h6, Nat.squarefree_mul (by norm_num)]
    exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  · intro q hq hdvd
    have : q ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases q <;>
      first
        | omega
        | exact absurd hq (by norm_num)

lemma cand_le (p : ℕ) (h : IsCandidate 4 p) : p ≤ 7 := by
  obtain ⟨hp, hsq, hq⟩ := h
  have hpos : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hsub : (p - 1).primeFactors ⊆ {2, 3} := by
    intro q hqm
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hle : q ≤ 4 := hq q hqp (Nat.dvd_of_mem_primeFactors hqm)
    have h2 := hqp.two_le
    interval_cases q
    · simp
    · simp
    · exact absurd hqp (by norm_num)
  have hprod : ∏ q ∈ (p - 1).primeFactors, q = p - 1 := Nat.prod_primeFactors_of_squarefree hsq
  have hdvd : p - 1 ∣ ∏ q ∈ ({2, 3} : Finset ℕ), q := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h6 : ∏ q ∈ ({2, 3} : Finset ℕ), q = 6 := by decide
  rw [h6] at hdvd
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

end OMA.A092967Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092967.main) := by
  intro h
  have h4 := h 4 7 (by norm_num) OMA.A092967Proof.cand_seven OMA.A092967Proof.cand_le
  have hd : (7 - 1 : ℕ).divisors.card = 4 := by decide
  have hn : Nat.nth Nat.Prime (4 - 1) = 7 := Nat.nth_prime_three_eq_seven
  rw [hd, hn] at h4
  omega

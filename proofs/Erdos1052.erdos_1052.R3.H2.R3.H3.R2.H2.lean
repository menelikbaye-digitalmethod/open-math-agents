import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H2

* Ledger: with `a = v₂(n) ≥ 1`, `1 + 2 ^ a` is odd, so `v₂` of `∏ (1 + p ^ e) = 2 n` gives
  `a + 1 = ∑_{p odd} v₂(1 + p ^ e)`. Every odd `p` contributes at least `1` (as `1 + p ^ e` is
  even), and the primes of the second filter contribute at least `2` by hypothesis. The two
  filters partition `n.primeFactors.erase 2`.
* `2 ^ a + 1` is the factor of `∏ (1 + p ^ e) = 2 n` at `p = 2`, and it is odd, so its prime
  factors divide `n` and differ from `2`.

An earlier PR for this step, #48918 (by DPS0340), was turned away by the static gate before the
reduction was merged, so its Lean was never compiled.
-/

-- Credit: @596050

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H2 := by
  intro n hpos hprod ha hbad
  have hn0 : n ≠ 0 := hpos.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
    exact hprod
  have hodd2 : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]
    omega
  refine ⟨?_, ?_⟩
  · set G := n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
      with hG
    set B := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))
      with hB
    have h2a : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [add_comm]
      exact hodd2
    have hne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 :=
      fun _ _ => by omega
    have hprod_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hne
    have hf := congrArg (fun x => x.factorization 2) hsplit
    rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply, h2a,
      Nat.factorization_prod hne, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by omega) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hf
    have hEq : n.primeFactors.erase 2 = G ∪ B := by
      ext p
      rw [hG, hB]
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint G B := by
      rw [hG, hB, Finset.disjoint_filter]
      intro p _ h1 h2
      exact h2.2 h1.2
    have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpmem
      obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two hp2).pow (n := n.factorization p)
      have hdvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
    have hsumGB : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ G, (1 + p ^ n.factorization p).factorization 2 +
          ∑ p ∈ B, (1 + p ^ n.factorization p).factorization 2 := by
      rw [hEq, Finset.sum_union hdisj]
    have hGsub : G ⊆ n.primeFactors.erase 2 := by
      rw [hEq]
      first
        | exact Finset.subset_union_left
        | exact Finset.subset_union_left _ _
        | (intro x hx; exact Finset.mem_union_left _ hx)
    have hG1 : G.card ≤ ∑ p ∈ G, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun p hp => hge1 p (hGsub hp)
    have hB2 : 2 * B.card ≤ ∑ p ∈ B, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Finset.card_eq_sum_ones, Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => by
        have := hbad p hp
        omega
    omega
  · intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 2 ^ n.factorization 2 + 1 := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd2 hqd
    have h1 : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
      rw [← hsplit]
      exact dvd_mul_right _ _
    have h2 : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
      rw [add_comm]
      exact h1
    have hqn : q ∣ 2 * n := hqd.trans h2
    have hqn' : q ∣ n := by
      rcases (Nat.Prime.dvd_mul hqp).mp hqn with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h) hq2
      · exact h
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqn', hn0⟩⟩

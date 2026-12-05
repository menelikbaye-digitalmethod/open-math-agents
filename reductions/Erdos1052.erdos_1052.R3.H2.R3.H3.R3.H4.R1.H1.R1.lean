import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1

/-!
# Eliminate odd `n`, split simple vs. repeated small components, and prove the square-root bound `p ≤ a + 1` for repeated primes

In `Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H4.R1.H1`, we want a uniform bound `B` on the cardinality of
`((n.primeFactors.erase 2).filter (fun p => p ^ n.factorization p ≤ (n.factorization 2 + 1) ^ 2))`
for every unitary perfect number `n` (`0 < n` and
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`).

We prove in `theorem main`:
1. If `n.factorization 2 = 0`, then `(n.factorization 2 + 1)^2 = 1`, whereas every `p ∈ n.primeFactors.erase 2`
   satisfies `2 ≤ p` and `1 ≤ n.factorization p`, so `2 ≤ p ^ n.factorization p`; hence the filtered set is empty
   and its cardinality is `0`.
2. If `1 ≤ n.factorization 2`, every `p ∈ n.primeFactors.erase 2` has `1 ≤ n.factorization p`, so the filtered set
   partitions into:
   - **Simple components** (`n.factorization p = 1` with `p ≤ (n.factorization 2 + 1)^2`, bounded in `H1`), and
   - **Repeated components** (`2 ≤ n.factorization p` with `p ^ n.factorization p ≤ (n.factorization 2 + 1)^2`,
     bounded in `H2`), for which we prove `p^2 ≤ p ^ n.factorization p ≤ (n.factorization 2 + 1)^2` and hence
     the strictly sharper linear prime bound `p ≤ n.factorization 2 + 1`.
-/

-- Credit: @dotneet

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1_H1_R1

open Finset

/-- Uniform bound on the number of simple odd prime factors `p ≤ (n.factorization 2 + 1)^2` of an even unitary perfect number. -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ((n.primeFactors.erase 2).filter
      (fun p => n.factorization p = 1 ∧ p ≤ (n.factorization 2 + 1) ^ 2)).card ≤ B₁

/-- Uniform bound on the number of repeated odd prime factors `p` with `p ^ n.factorization p ≤ (n.factorization 2 + 1)^2` (which all satisfy `p ≤ n.factorization 2 + 1`). -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ((n.primeFactors.erase 2).filter
      (fun p => 2 ≤ n.factorization p ∧ p ≤ n.factorization 2 + 1 ∧
        p ^ n.factorization p ≤ (n.factorization 2 + 1) ^ 2)).card ≤ B₂

theorem repeated_prime_le_linear {n p : ℕ} (hp_pos : 0 < p)
    (hfac2 : 2 ≤ n.factorization p)
    (hpow : p ^ n.factorization p ≤ (n.factorization 2 + 1) ^ 2) :
    p ≤ n.factorization 2 + 1 := by
  have hsq : p ^ 2 ≤ (n.factorization 2 + 1) ^ 2 :=
    (Nat.pow_le_pow_right hp_pos hfac2).trans hpow
  by_contra! hgt
  have hlt_sq : (n.factorization 2 + 1) ^ 2 < p ^ 2 := by nlinarith
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩
  refine ⟨B1 + B2, fun n hn hprod => ?_⟩
  let S := (n.primeFactors.erase 2).filter
    (fun p => p ^ n.factorization p ≤ (n.factorization 2 + 1) ^ 2)
  by_cases ha0 : n.factorization 2 = 0
  · have hempty : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem (fun p hp => ?_)
      obtain ⟨hpE, hle⟩ := Finset.mem_filter.mp hp
      have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hpE).2
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hfac_pos : 1 ≤ n.factorization p :=
        hp_pr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
      have hge2 : 2 ≤ p ^ n.factorization p :=
        le_trans hp_pr.two_le (Nat.le_self_pow (by omega) p)
      rw [ha0] at hle
      norm_num at hle
      omega
    change S.card ≤ B1 + B2
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have ha1 : 1 ≤ n.factorization 2 := by omega
    let S1 := (n.primeFactors.erase 2).filter
      (fun p => n.factorization p = 1 ∧ p ≤ (n.factorization 2 + 1) ^ 2)
    let S2 := (n.primeFactors.erase 2).filter
      (fun p => 2 ≤ n.factorization p ∧ p ≤ n.factorization 2 + 1 ∧
        p ^ n.factorization p ≤ (n.factorization 2 + 1) ^ 2)
    have hsub : S ⊆ S1 ∪ S2 := by
      intro p hp
      obtain ⟨hpE, hle⟩ := Finset.mem_filter.mp hp
      have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hpE).2
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hfac_pos : 1 ≤ n.factorization p :=
        hp_pr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
      by_cases h1 : n.factorization p = 1
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hpE, h1, ?_⟩
        simpa [h1] using hle
      · apply Finset.mem_union_right
        have hfac2 : 2 ≤ n.factorization p := by omega
        have hlin : p ≤ n.factorization 2 + 1 :=
          repeated_prime_le_linear hp_pr.pos hfac2 hle
        exact Finset.mem_filter.mpr ⟨hpE, hfac2, hlin, hle⟩
    calc S.card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
      _ ≤ B1 + B2 := Nat.add_le_add (hB1 n hn ha1 hprod) (hB2 n hn ha1 hprod)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1_H1_R1

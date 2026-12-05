import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

/-!
# Factorization of sink supply at repeated odd primes via supplier count and per-shift exponent

Reduction of `Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H2` (per-prime complementary deficit
bound in `R2.H1.R1.H2.R1.H1.R1`).

1. If `q` does not lie in the repeated odd core `R` (so `n.factorization q <= 1`), the bound
   holds unconditionally with `E >= 1`.
2. When `q in R`, `sink_balance` expresses `n.factorization q` minus the complementary block sum
   as `sum_{p in T} (ordCompl[2] (p + 1)).factorization q = sum_{p in T, q | p + 1} (p + 1).factorization q`.
3. This sum is at most `C * M`, splitting cleanly into:
   - `H1`: uniform bound `C` on the number of pure sink primes `p in T` with `q | p + 1`
   - `H2`: uniform bound `M` on `(p + 1).factorization q` for each `p in T` with `q | p + 1`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

/-- Uniform count bound on pure sink suppliers `p in T` divisible by `q` at `q in R`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → q ∈ R → 4 ≤ n.factorization 2 →
      (T.filter (fun p => q ∣ p + 1)).card ≤ C

/-- Uniform per-supplier valuation cap `(p + 1).factorization q` for `p in T` at `q in R`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → q ∈ R → 4 ≤ n.factorization 2 →
      ∀ p ∈ T, q ∣ p + 1 → (p + 1).factorization q ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 q
  by_cases hqp : q.Prime ∧ q ≠ 2
  · obtain ⟨C, hC⟩ := h1 q hqp.1 hqp.2
    obtain ⟨M, hM⟩ := h2 q hqp.1 hqp.2
    refine ⟨max 1 (C * M), ?_⟩
    intro n hn
    dsimp only
    intro hS hR ha hqP hq2
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    by_cases hqR : q ∈ R
    · have hsimple : T ⊆ S := Finset.filter_subset _ _
      have hbal := sink_balance hn hsimple hq2
      have hC' := hC n hn hS hqR ha
      have hM' := hM n hn hS hqR ha
      change (∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) +
        (∏ p ∈ T, ordCompl[2] (p + 1)).factorization q = n.factorization q at hbal
      have hprod_le : (∏ p ∈ T, ordCompl[2] (p + 1)).factorization q ≤ C * M := by
        rw [Nat.factorization_prod (fun p _ => (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne'),
          Finsupp.finsetSum_apply]
        have hterm : ∑ p ∈ T, (ordCompl[2] (p + 1)).factorization q ≤
            ∑ p ∈ T, if q ∣ p + 1 then M else 0 := by
          apply Finset.sum_le_sum
          intro p hp
          have hord : (ordCompl[2] (p + 1)).factorization q = (p + 1).factorization q := by
            simp [Nat.factorization_ordCompl, Finsupp.erase_ne hq2]
          rw [hord]
          split_ifs with hdiv
          · exact hM' p hp hdiv
          · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
        have hsum_ite : (∑ p ∈ T, if q ∣ p + 1 then M else 0) =
            (T.filter (fun p => q ∣ p + 1)).card * M := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        exact hterm.trans (hsum_ite ▸ Nat.mul_le_mul_right M hC')
      have hle_max : (∏ p ∈ T, ordCompl[2] (p + 1)).factorization q ≤ max 1 (C * M) :=
        hprod_le.trans (le_max_right _ _)
      calc n.factorization q
        _ = (∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) +
              (∏ p ∈ T, ordCompl[2] (p + 1)).factorization q := hbal.symm
        _ ≤ (∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) +
              max 1 (C * M) := Nat.add_le_add_left hle_max _
    · have hnq1 : n.factorization q ≤ 1 := by
        by_cases hqpf : q ∈ n.primeFactors
        · by_contra hgt
          exact hqR (Finset.mem_filter.mpr ⟨hqpf, hq2, by omega⟩)
        · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hqpf
          omega
      omega
  · refine ⟨0, fun n hn hS hR ha hqP hq2 => ?_⟩
    exact False.elim (hqp ⟨hqP, hq2⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R1

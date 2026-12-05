import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H3

Split `∑_{p odd} v₂(1 + p ^ e_p) = a + 1` over repeated primes `R` and exponent-one primes `S`. Each
term is at least `1`, and for `p ∈ S` with `p ≡ 3 (mod 4)` the term `v₂(1 + p)` is at least `2`, so
`|R| + |S| + |S₃| ≤ a + 1`. A non-squarefree odd part has an odd prime `r` with `r ^ 2 ∣ n`, so
`r ∈ R` and `|R| ≥ 1`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R2
-- Credit: @SulkBash

namespace Erdos1052OddSplit

open Finset

/-- The odd prime factors split into exponent-one primes `S` and repeated primes `R`. -/
lemma split (n : ℕ) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma disj (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma sum_split (n : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors.erase 2, f p =
      (∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) +
        ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [split n, sum_union (disj n), add_comm]

end Erdos1052OddSplit

open Finset Erdos1052OddSplit in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H3 := by
  intro n hn hsq
  dsimp only
  intro hsum hge
  have hn0 : n ≠ 0 := hn.2.ne'
  constructor
  · rw [sum_split] at hsum
    have hR : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
        ∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          (1 + q ^ n.factorization q).factorization 2 := by
      rw [card_eq_sum_ones]
      exact sum_le_sum (fun q hq =>
        hge q (mem_erase.mpr ⟨(mem_filter.mp hq).2.1, (mem_filter.mp hq).1⟩))
    have hS : ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
          (fun p => p % 4 = 3)).card +
        (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
        ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
          (1 + p ^ n.factorization p).factorization 2 := by
      rw [card_filter, card_eq_sum_ones, ← sum_add_distrib]
      refine sum_le_sum (fun p hp => ?_)
      obtain ⟨hpf, hp2, hp1⟩ := mem_filter.mp hp
      have h1 := hge p (mem_erase.mpr ⟨hp2, hpf⟩)
      split_ifs with h3
      · have h4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
          rw [hp1, pow_one]
          omega
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4
        omega
      · omega
    omega
  · have hv : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
    rw [hv] at hsq
    obtain ⟨r, hrp, hrr⟩ : ∃ r, r.Prime ∧ r * r ∣ ordCompl[2] n := by
      by_contra hcon
      push_neg at hcon
      exact hsq (Nat.squarefree_iff_prime_squarefree.mpr hcon)
    have hmn : ordCompl[2] n ∣ n := Nat.ordCompl_dvd n 2
    have hcop := Nat.coprime_ordCompl Nat.prime_two hn0
    have hr2 : r ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ ordCompl[2] n := (dvd_mul_right 2 2).trans hrr
      have := Nat.Coprime.eq_one_of_dvd hcop h2
      omega
    have hrn : r ^ 2 ∣ n := by
      rw [sq]
      exact hrr.trans hmn
    have he : 2 ≤ n.factorization r := (hrp.pow_dvd_iff_le_factorization hn0).mp hrn
    have hmem : r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, (dvd_pow_self r (by norm_num)).trans hrn, hn0⟩,
        hr2, by omega⟩
    exact card_pos.mpr ⟨r, hmem⟩

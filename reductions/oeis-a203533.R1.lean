import OMAStatements.S_oeis_a203533

-- Reduction oeis-a203533.R1 of A203533
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a203533_R1

open Finset
open OMA.S_oeis_a203533

/-- The dyadic multiplicity comparison. This can use the fact that all deleted
integers except 2 are odd, together with the binary digit-sum formula for factorials. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (sf (n - 1)).factorization 2 ≤ (v n).factorization 2

/-- For every power of an odd prime, the number of composite pairs with opposite
residues is at least the number of equal-residue pairs among the indices. -/
def H2 : Prop :=
  ∀ p n k : ℕ, p.Prime → p ≠ 2 → 1 ≤ k →
    (∑ j ∈ range n, j / p ^ k) ≤
      ∑ j ∈ Icc 1 n, #((Ico 1 j).filter fun i ↦ p ^ k ∣ c i + c j)

lemma superfactorial_ne_zero (m : ℕ) : sf m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ j.factorial_ne_zero

lemma superfactorial_valuation {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    (sf (n - 1)).factorization p =
      ∑ k ∈ Ico 1 (n + 1), ∑ j ∈ range n, j / p ^ k := by
  rw [sf, Nat.sub_add_cancel hn,
    Nat.factorization_prod_apply (fun j _ ↦ Nat.factorial_ne_zero j)]
  calc
    (∑ j ∈ range n, j.factorial.factorization p) =
        ∑ j ∈ range n, ∑ k ∈ Ico 1 (n + 1), j / p ^ k := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Nat.factorization_factorial hp
        ((Nat.log_le_self p j).trans_lt ((Finset.mem_range.mp hj).trans_le (Nat.le_succ n)))
    _ = _ := Finset.sum_comm

lemma truncated_power_count_le_valuation {b p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    (∑ k ∈ Ico 1 b, if p ^ k ∣ x then 1 else 0) ≤ x.factorization p := by
  rw [← Finset.card_filter, Nat.factorization_eq_card_pow_dvd x hp]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hmem).1,
      Nat.lt_of_pow_dvd_right hx hp.one_lt hdvd⟩, hdvd⟩

lemma pair_counts_le_valuation {n p : ℕ} (hp : p.Prime) (hv : v n ≠ 0) :
    (∑ k ∈ Ico 1 (n + 1), ∑ j ∈ Icc 1 n,
      #((Ico 1 j).filter fun i ↦ p ^ k ∣ c i + c j)) ≤ (v n).factorization p := by
  have hrow (j : ℕ) (hj : j ∈ Icc 1 n) :
      (∏ i ∈ Ico 1 j, (c i + c j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hv j hj
  rw [v, Nat.factorization_prod_apply hrow]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.sum_comm, Nat.factorization_prod_apply (Finset.prod_ne_zero_iff.mp (hrow j hj))]
  exact Finset.sum_le_sum fun i hi ↦
    truncated_power_count_le_valuation hp (Finset.prod_ne_zero_iff.mp (hrow j hj) i hi)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a203533.main := by
  intro h₂ hOdd n hn
  by_cases hv : v n = 0
  · simp [hv]
  rw [← Nat.factorization_le_iff_dvd (superfactorial_ne_zero (n - 1)) hv]
  intro p
  by_cases hp : p.Prime
  · rcases eq_or_ne p 2 with rfl | hp₂
    · exact h₂ n hn
    rw [superfactorial_valuation hn hp]
    refine le_trans (Finset.sum_le_sum ?_) (pair_counts_le_valuation hp hv)
    intro k hk
    exact hOdd p n k hp hp₂ (Finset.mem_Ico.mp hk).1
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_oeis_a203533_R1

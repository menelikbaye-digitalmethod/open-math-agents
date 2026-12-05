import OMAReductions.R_mo_232574_R1

-- Credit: @n1stal
open Finset

theorem OMA.solution : OMA.R_mo_232574_R1.H1 := by
  intro n b hn hb
  let S := n.primeFactors
  have each (p : ℕ) (hp : p ∈ S) : (n.factorization p + 1)^b ≤
      (if p < 2^b then b^b else 1) * p ^ n.factorization p := by
    let e := n.factorization p
    have prime := Nat.prime_of_mem_primeFactors hp
    change (e+1)^b ≤ _ * p^e
    by_cases small : p < 2^b
    · rw [if_pos small]
      have part : e+1 ≤ b*(e/b+1) := by
        have h := Nat.mod_add_div e b
        have h' := Nat.mod_lt e hb
        rw [Nat.mul_add, Nat.mul_one]
        omega
      calc (e+1)^b ≤ (b*(e/b+1))^b := Nat.pow_le_pow_left part _
        _ = b^b * (e/b+1)^b := mul_pow ..
        _ ≤ b^b * (2^(e/b))^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self : e/b < 2^(e/b)) _)
        _ = b^b * 2^(e/b*b) := by rw [pow_mul]
        _ ≤ b^b * p^e := by
          apply Nat.mul_le_mul_left
          exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self e b)).trans (Nat.pow_le_pow_left prime.two_le _)
    · rw [if_neg small, one_mul]
      calc (e+1)^b ≤ (2^e)^b := Nat.pow_le_pow_left (Nat.lt_two_pow_self : e < 2^e) _
        _ = (2^b)^e := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  have mult := Finset.prod_le_prod' each
  have cnt : (S.filter (fun p => p < 2^b)).card ≤ 2^b := by
    simpa using card_le_card (show S.filter (fun p => p < 2^b) ⊆ range (2^b) from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have constants : (∏ p ∈ S, if p < 2^b then b^b else 1) ≤ (b^b)^(2^b) := by
    rw [← Finset.prod_filter, Finset.prod_const]
    exact Nat.pow_le_pow_right (by positivity) cnt
  rw [Finset.prod_pow, ← Nat.card_divisors hn, Finset.prod_mul_distrib,
    ← Nat.prod_primeFactors_pow_factorization hn] at mult
  exact mult.trans (Nat.mul_le_mul_right _ constants)

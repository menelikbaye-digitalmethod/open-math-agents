import OMAStatements.S_mo_471486

open OMA.S_mo_471486

theorem OMA.solution : type_of% @OMA.S_mo_471486.main := by
  intro p q hq hqp _hpo hqo hcop
  have hp : 0 < p := by omega
  have hpQ : (p : ℚ) ≠ 0 := by positivity
  have hodd : q % 2 = 1 := Nat.odd_iff.mp hqo
  have pair (n : ℕ) (hn : 0 < n) (hnp : n < p) :
      (-1 : ℚ) ^ (n*q/p) = 8 * (term q (p*2) n + term q (p*2) (n+p)) -
        4 * term q p n := by
    have hr : n*q % p ≠ 0 := by
      intro he
      exact (Nat.not_dvd_of_pos_of_lt hn hnp)
        (hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero he))
    have hrem : (n+p)*q % (p*2) =
        n*q % p + p * ((n*q/p + q) % 2) := by
      rw [Nat.mod_mul, Nat.add_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp]
    have hrem' : n*q % (p*2) = n*q % p + p * (n*q/p % 2) := Nat.mod_mul
    rw [neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (n*q/p) with he | he <;>
      have hs : (n*q/p + q) % 2 = 1 - (n*q/p % 2) := by omega
    all_goals
      simp only [term, hrem, hrem', hs, he]
      simp [hr, show n*q % p + p ≠ 0 by omega]
      push_cast
      field_simp
      <;> ring
  have mid : term q (p*2) p = 0 := by
    unfold term
    have : (p : ℚ) / ((p*2 : ℕ) : ℚ) - 1 / 2 = 0 := by push_cast; field_simp; ring
    rw [this, zero_mul]
  have splitSum : dedekind q (2*p) =
      ∑ i ∈ Finset.range (p-1), (term q (p*2) (i+1) + term q (p*2) (i+1+p)) := by
    unfold dedekind
    rw [Nat.mul_comm 2 p]
    have hlen : p*2-1 = (p-1+1)+(p-1) := by omega
    rw [hlen, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_add_distrib]
    simp only [show p-1+1 = p by omega, mid, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1 <;> omega
  rw [splitSum, dedekind, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact pair (i+1) (by omega) (by have := Finset.mem_range.mp hi; omega)

import OMAStatements.S_arxiv_2202_08116

open OMA.S_arxiv_2202_08116 ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08116.main := by
  rintro q k n ⟨hodd, hperf, hq, hq4, hk4, hcop⟩
  let S := σ 1 (q ^ k)
  have hqk : Nat.Coprime (q ^ k) (n ^ 2) := hcop.pow k 2
  have hSq : Nat.Coprime S q := by
    obtain ⟨m, hm⟩ : q ∣ ∑ i ∈ Finset.range k, q ^ (i + 1) :=
      Finset.dvd_sum fun i _ => dvd_pow_self q (Nat.succ_ne_zero i)
    have hSd : S = q * m + 1 := by dsimp [S]; rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ', hm, pow_zero]
    rw [hSd, Nat.coprime_comm, hq.coprime_iff_not_dvd]
    exact fun h => hq.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q m)).1 h))
  have hS4 : S % 4 = 2 := by
    dsimp [S]
    rw [sigma_one_apply_prime_pow hq, Finset.sum_nat_mod,
      Finset.sum_congr rfl (g := fun _ => 1) fun i _ => by rw [Nat.pow_mod, hq4, one_pow]; rfl]
    simp; omega
  have hST : S * σ 1 (n ^ 2) = q ^ k * (2 * n ^ 2) := by
    dsimp [S]; rw [← isMultiplicative_sigma.map_mul_of_coprime hqk, hperf]; ring
  have hqkS : Nat.Coprime (q ^ k) S := hSq.symm.pow_left k
  obtain ⟨t, ht⟩ : q ^ k ∣ σ 1 (n ^ 2) := hqkS.dvd_of_dvd_mul_left ⟨2 * n ^ 2, hST⟩
  obtain ⟨s, hs⟩ : ∃ s, S = 2 * s := ⟨S / 2, by omega⟩
  have hst : s * t = n ^ 2 := by
    have h1 : q ^ k * (2 * (s * t)) = q ^ k * (2 * n ^ 2) := by rw [← hST, ht, hs]; ring
    have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos k) h1
    omega
  have ht_odd : Odd t := (Nat.odd_mul.1 (hst ▸ (Nat.odd_mul.1 hodd).2)).2
  rw [G, show σ 1 (q ^ k) = S from rfl, ht, hqkS.gcd_mul_left_cancel_right, hs,
    (Nat.coprime_two_left.2 ht_odd).gcd_mul_left_cancel,
    H, ht, hqk.gcd_mul_left_cancel_right, ← hst, Nat.gcd_mul_left_left,
    I, ht, (hcop.pow_left k).gcd_mul_left_cancel_right, ← Nat.pow_gcd_pow, ← hst, sq t, Nat.gcd_mul_right]

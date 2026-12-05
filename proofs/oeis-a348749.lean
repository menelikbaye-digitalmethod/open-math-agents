import OMAStatements.S_oeis_a348749

namespace OMA.P_oeis_a348749

open OMA.S_oeis_a348749

private lemma shift_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    shift (m * n) = shift m * shift n := by
  unfold shift
  have hperm := (Nat.perm_primeFactorsList_mul hm hn).map
    (fun q => if q = 2 then 1 else prevPrime q)
  rw [hperm.prod_eq, List.map_append, List.prod_append]

private lemma shift_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    shift p = prevPrime p := by
  simp [shift, Nat.primeFactorsList_prime hp, hp2]

private lemma sigma_one_pos {n : ℕ} (hn : n ≠ 0) :
    0 < ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.one_mem_divisors.mpr hn, by norm_num⟩

private lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private lemma part1 :
    ∀ a b : ℕ, IsTerm a → IsTerm b → Nat.Coprime a b → IsTerm (a * b) := by
  rintro a b ⟨ha_odd, ha_lt⟩ ⟨hb_odd, hb_lt⟩ hcop
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hsa0 : ArithmeticFunction.sigma 1 a ≠ 0 := (sigma_one_pos ha0).ne'
  have hsb0 : ArithmeticFunction.sigma 1 b ≠ 0 := (sigma_one_pos hb0).ne'
  refine ⟨by rw [Nat.mul_mod, ha_odd, hb_odd], ?_⟩
  rw [shift_mul ha0 hb0, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    shift_mul hsa0 hsb0]
  nlinarith

private lemma part2 :
    Legendre → ∀ p : ℕ, p.Prime → 2 < p → (p ^ 2 + p + 1).Prime → IsTerm (p ^ 2) := by
  intro hleg p hp hp2 hq
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hsq_odd : p ^ 2 % 2 = 1 := by
    rw [sq, Nat.mul_mod, hp_odd]
  refine ⟨hsq_odd, ?_⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hshift_sq : shift (p ^ 2) = prevPrime p * prevPrime p := by
    rw [sq, shift_mul hp0 hp0, shift_prime hp (by omega)]
  have hprev_le : prevPrime p ≤ p - 1 := Nat.findGreatest_le (p - 1)
  have hshift_le : shift (p ^ 2) ≤ (p - 1) ^ 2 := by
    rw [hshift_sq, sq]
    exact Nat.mul_le_mul hprev_le hprev_le
  obtain ⟨r, hr_prime, hr_gt, hr_lt⟩ := hleg (p - 1) (by omega)
  have hp_sub : p - 1 + 1 = p := by omega
  rw [hp_sub] at hr_lt
  have hq2 : p ^ 2 + p + 1 ≠ 2 := by nlinarith
  have hr_le : r ≤ prevPrime (p ^ 2 + p + 1) :=
    Nat.le_findGreatest (by omega) hr_prime
  rw [sigma_one_prime_sq hp, shift_prime hq hq2]
  exact lt_of_le_of_lt hshift_le (lt_of_lt_of_le hr_gt hr_le)

lemma main_proof :
    (∀ a b : ℕ, IsTerm a → IsTerm b → Nat.Coprime a b → IsTerm (a * b)) ∧
    (Legendre → ∀ p : ℕ, p.Prime → 2 < p → (p ^ 2 + p + 1).Prime → IsTerm (p ^ 2)) :=
  ⟨part1, part2⟩

end OMA.P_oeis_a348749

theorem OMA.solution : type_of% @OMA.S_oeis_a348749.main :=
  OMA.P_oeis_a348749.main_proof

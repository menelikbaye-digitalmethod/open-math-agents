import OMAStatements.S_oeis_a295185
import Mathlib

namespace OMA.S_oeis_a295185

theorem witness (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ m : ℕ, 1 < m ∧ ¬ m.Prime ∧ sopfr m = p := by
  let e := (p-3)/2
  have hodd := hp.eq_two_or_odd
  have he : 1 ≤ e := by dsimp [e]; omega
  have hsum : 2*e+3 = p := by dsimp [e]; omega
  have hpow : 1 < 2^e := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ e) (by norm_num : 1 ≤ 2)
    have h : 2 ≤ 2^e := by
      calc 2 = 2^1 := by norm_num
           _ ≤ 2^e := Nat.pow_le_pow_right (by norm_num) he
    omega
  refine ⟨2^e * 3, by nlinarith, Nat.not_prime_mul (by omega) (by omega), ?_⟩
  unfold sopfr
  have hs := (Nat.perm_primeFactorsList_mul (by positivity : 2^e ≠ 0) (by decide : 3 ≠ 0)).sum_eq
  rw [Nat.Prime.primeFactorsList_pow (by decide : Nat.Prime 2), Nat.primeFactorsList_prime (by decide : Nat.Prime 3)] at hs
  simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, List.sum_cons, List.sum_nil, add_zero] at hs
  norm_num at hs
  omega

theorem solution : ∀ n : ℕ, 3 ≤ n → A288189 n ≤ a n := by
  intro n hn
  have hp : (prime n).Prime := Nat.prime_nth_prime (n-1)
  have hb := Nat.add_two_le_nth_prime (n-1)
  have hodd := hp.eq_two_or_odd
  have hp5 : 5 ≤ prime n := by unfold prime at *; omega
  obtain ⟨m,hm,hmnp,hms⟩ := witness (prime n) hp hp5
  have hne : {m : ℕ | 1 < m ∧ ¬ m.Prime ∧ sopfr m = prime n}.Nonempty := ⟨m,hm,hmnp,hms⟩
  have ha := Nat.sInf_mem hne
  apply Nat.sInf_le
  exact ⟨ha.1, ha.2.1, ha.2.2 ▸ dvd_refl _⟩

end OMA.S_oeis_a295185

theorem OMA.solution : type_of% @OMA.S_oeis_a295185.main :=
  OMA.S_oeis_a295185.solution
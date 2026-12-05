import OMAStatements.S_oeis_a370905

open OMA.S_oeis_a370905 ArithmeticFunction Finset

def S : ArithmeticFunction ℤ := ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

def P : ArithmeticFunction ℤ := ⟨(·.totient), by simp⟩

theorem sf {a b : ℕ} (h : a.Coprime b) : IsSquare (a*b) → IsSquare a := fun ⟨c, hc⟩ =>
  (isSquare_iff_exists_sq a).2 (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 h) (hc.trans (sq c).symm))

theorem lz : liouville * zeta = S := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast) S ⟨by simp [S], fun {a b} hab => ?_⟩).2 fun p k hp => ?_
  · by_cases a = 0 <;> by_cases b = 0 <;> simp_all [S, ite_and, show IsSquare (a*b) ↔ IsSquare b ∧ IsSquare a from ⟨fun hs => ⟨sf hab.symm (mul_comm a b ▸ hs), sf hab hs⟩, fun ⟨x,y⟩ => y.mul x⟩]
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp [liouville_apply, cardFactors_apply_prime_pow hp, sum_range, Fin.sum_neg_one_pow, S, hp.ne_zero, Nat.even_add_one, -Nat.not_even_iff_odd,
    show IsSquare (p^k) ↔ Even k from ⟨fun ⟨r, hr⟩ => ⟨r.factorization p, by simpa [hp, ← sq, two_mul] using congrArg (·.factorization p) hr⟩, (·.isSquare_pow p)⟩]

theorem T (n) (hn : n ≠ 0) : A206369 n = ((range n).filter (n.gcd · ∈ n.divisors.filter IsSquare)).card := by
  rw [show A206369 n = (S * P) n by
    rw [← lz, mul_assoc, show (zeta : ArithmeticFunction ℤ) * P = (pow 1 : ArithmeticFunction ℕ) by ext; rw [coe_zeta_mul_apply]; simp [P]; exact_mod_cast Nat.sum_totient _,
      IsMultiplicative.multiplicative_factorization _ (isMultiplicative_liouville.mul isMultiplicative_pow.natCast) hn]
    unfold A206369
    refine prod_congr rfl fun p hp => ?_
    have hp := Nat.prime_of_mem_primeFactors hp
    dsimp only
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (liouville · * (pow 1 : ArithmeticFunction ℤ) ·), Nat.sum_divisors_prime_pow hp]
    exact sum_congr rfl fun i hi => by simp [liouville_apply, hp.ne_zero, cardFactors_apply_prime_pow hp, Nat.pow_div (by simpa using hi : i ≤ _) hp.pos],
    mul_apply, Nat.sum_divisorsAntidiagonal (S · * P ·), ← sum_card_fiberwise_eq_card_filter, sum_filter]
  push_cast
  exact sum_congr rfl fun d hd => by simp [S, P, (Nat.pos_of_mem_divisors hd).ne', ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]

theorem OMA.solution : type_of% @OMA.S_oeis_a370905.main := by
  intro n hn
  rw [card_filter, sum_product_right, a, Nat.cast_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← card_filter, T y (by simp at hy; omega)]
  congr 1
  refine card_nbij' (y - ·) (y - ·) ?_ ?_ ?_ ?_ <;> intro x hx <;> simp_all [Nat.gcd_comm, le_of_lt, Nat.gcd_dvd_left] <;> omega

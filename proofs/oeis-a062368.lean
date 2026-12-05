import OMAStatements.S_oeis_a062368

/-! Proof of R. J. Mathar's conjecture for OEIS A062368. As arithmetic functions, the third inverse Mobius
transform of F = 4^omega is zeta * (zeta * (zeta * F)), a product of multiplicative functions, hence multiplicative and
determined by its values at prime powers. There F(p^l) is 1 for l = 0 and 4 otherwise, so the three summations over
the divisors p^i of p^k give 1 + 4k, then (k+1)(2k+1), then (k+1)(k+2)(4k+3)/6. -/

namespace OMA.P_oeis_a062368

open OMA.S_oeis_a062368 ArithmeticFunction

/-- 4^omega as an arithmetic function (value 0 at 0). -/
def F : ArithmeticFunction ℕ := ⟨fun n => if n = 0 then 0 else fourPowOmega n, by simp⟩

lemma F_apply (n : ℕ) : F n = if n = 0 then 0 else fourPowOmega n := rfl

lemma F_mult : F.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [F_apply, fourPowOmega], ?_⟩
  intro m n hm hn hmn
  rw [F_apply, F_apply, F_apply, if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn]
  unfold fourPowOmega
  rw [Nat.Coprime.primeFactors_mul hmn, Finset.card_union_of_disjoint hmn.disjoint_primeFactors, pow_add]

lemma T_mult : (zeta * (zeta * (zeta * F))).IsMultiplicative :=
  isMultiplicative_zeta.mul (isMultiplicative_zeta.mul (isMultiplicative_zeta.mul F_mult))

lemma c1 (n : ℕ) : invMobius fourPowOmega n = (zeta * F) n := by
  rw [zeta_mul_apply]
  unfold invMobius
  apply Finset.sum_congr rfl
  intro d hd
  rw [F_apply, if_neg (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]

lemma c2 (n : ℕ) : invMobius (invMobius fourPowOmega) n = (zeta * (zeta * F)) n := by
  rw [zeta_mul_apply]
  unfold invMobius
  apply Finset.sum_congr rfl
  intro d _
  exact c1 d

lemma c3 (n : ℕ) : invMobius (invMobius (invMobius fourPowOmega)) n = (zeta * (zeta * (zeta * F))) n := by
  rw [zeta_mul_apply]
  unfold invMobius
  apply Finset.sum_congr rfl
  intro d _
  exact c2 d

lemma F_pp (p l : ℕ) (hp : p.Prime) : F (p ^ l) = if l = 0 then 1 else 4 := by
  rw [F_apply, if_neg (pow_ne_zero _ hp.ne_zero)]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [fourPowOmega]
  · rw [if_neg (by omega)]
    unfold fourPowOmega
    rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.card_singleton, pow_one]

lemma S1 (p k : ℕ) (hp : p.Prime) : (zeta * F) (p ^ k) = 1 + 4 * k := by
  rw [zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simp [F_pp _ _ hp]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, F_pp _ _ hp, if_neg (by omega)]
    ring

lemma S2 (p k : ℕ) (hp : p.Prime) : (zeta * (zeta * F)) (p ^ k) = (k + 1) * (2 * k + 1) := by
  rw [zeta_mul_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_congr rfl (fun x _ => S1 p x hp)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma S3 (p k : ℕ) (hp : p.Prime) :
    (zeta * (zeta * (zeta * F))) (p ^ k) * 6 = (k + 1) * (k + 2) * (4 * k + 3) := by
  rw [zeta_mul_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_congr rfl (fun x _ => S2 p x hp)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

theorem main_proof : ∀ n : ℕ, 0 < n → a n = invMobius (invMobius (invMobius fourPowOmega)) n := by
  intro n hn
  rw [c3, IsMultiplicative.multiplicative_factorization _ T_mult (by omega)]
  unfold a
  apply Finsupp.prod_congr
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
  exact Nat.div_eq_of_eq_mul_left (by norm_num) (S3 p _ hpp).symm

end OMA.P_oeis_a062368

theorem OMA.solution : type_of% @OMA.S_oeis_a062368.main :=
  OMA.P_oeis_a062368.main_proof

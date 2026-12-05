import OMAStatements.S_oeis_a138217

open OMA.S_oeis_a138217

namespace A138217Proof

private theorem ord_one : ordTwo 1 = 1 := by
  apply orderOf_eq_one_iff.2
  exact Subsingleton.elim _ _

private theorem ord_three_pow (k : ℕ) :
    ordTwo (3 ^ k) = (3 ^ k : ℕ).totient := by
  cases k with
  | zero =>
    simpa using ord_one
  | succ k =>
    let x : ZMod (3 ^ (k + 1)) := 2
    have hx2 : orderOf (x ^ 2) = 3 ^ k := by
      have h := ZMod.orderOf_one_add_prime (p := 3) (by decide) (by decide) k
      convert h using 2
      dsimp [x]
      ring
    have hfin : IsOfFinOrder x := by
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨2 * 3 ^ k, mul_pos (by decide) (pow_pos (by decide) _), ?_⟩
      rw [pow_mul, ← hx2, pow_orderOf_eq_one]
    let reduction : ZMod (3 ^ (k + 1)) →+* ZMod 3 :=
      ZMod.castHom (dvd_pow_self _ (by omega)) _
    have hred : (2 : ZMod 3) ^ orderOf x = 1 := by
      have h := congrArg reduction (pow_orderOf_eq_one x)
      simpa only [x, map_pow, map_one, map_ofNat] using h
    have hbase : orderOf (2 : ZMod 3) = 2 := by
      let : Fact (Nat.Prime 2) := ⟨by decide⟩
      exact orderOf_eq_prime (by decide) (by decide)
    have heven : 2 ∣ orderOf x := hbase ▸ orderOf_dvd_of_pow_eq_one hred
    rw [hfin.orderOf_pow x 2, Nat.gcd_eq_right heven] at hx2
    change orderOf x = (3 ^ (k + 1) : ℕ).totient
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
    exact (Nat.div_mul_cancel heven).symm.trans (congrArg (· * 2) hx2)

private theorem excess_three_pow (k : ℕ) :
    excess (3 ^ k) = k * (3 ^ k : ℕ).totient := by
  have hterm (i : ℕ) : (3 ^ i : ℕ).totient / ordTwo (3 ^ i) = 1 := by
    rw [ord_three_pow, Nat.div_self]
    exact Nat.totient_pos.2 (pow_pos (by decide) _)
  rw [excess, ord_three_pow, Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact mul_comm _ _

private theorem infinite_composite : {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ IsMember n}.Infinite := by
  let f : ℕ → ℕ := fun k => 3 ^ (k + 2)
  have hinj : Function.Injective f := by
    intro a b hab
    have h := Nat.pow_right_injective (by decide : 2 ≤ 3) hab
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨k, rfl⟩
  change 1 < 3 ^ (k + 2) ∧ ¬ Nat.Prime (3 ^ (k + 2)) ∧ IsMember (3 ^ (k + 2))
  have hlarge : 3 < (3 : ℕ) ^ (k + 2) := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) (show 1 < k + 2 by omega)
  refine ⟨by omega, ?_, ?_⟩
  · intro hp
    rcases (Nat.dvd_prime hp).1 (dvd_pow_self _ (by omega) : 3 ∣ 3 ^ (k + 2)) with h | h
    · omega
    · omega
  · refine ⟨Odd.pow (by decide), ?_⟩
    rw [excess_three_pow, mul_comm]
    exact dvd_mul_right _ _

private theorem two_pow_eq_one_iff (d k : ℕ) :
    (2 : ZMod d) ^ k = 1 ↔ (2 : ℕ) ^ k % d = 1 % d := by
  rw [← Nat.cast_ofNat (R := ZMod d), ← Nat.cast_pow, ← Nat.cast_one (R := ZMod d),
    ZMod.natCast_eq_natCast_iff']

private theorem order_364 {d : ℕ}
    (h : (2 : ℕ) ^ 364 % d = 1 % d)
    (h2 : (2 : ℕ) ^ 182 % d ≠ 1 % d)
    (h7 : (2 : ℕ) ^ 52 % d ≠ 1 % d)
    (h13 : (2 : ℕ) ^ 28 % d ≠ 1 % d) :
    ordTwo d = 364 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 364)
    ((two_pow_eq_one_iff d 364).2 h)
  intro p hp hd
  have hp12 := hp.dvd_mul.1 (show p ∣ 2 ^ 2 * (7 * 13) from hd)
  rcases hp12 with he | he
  · have he2 : p ∣ (2 : ℕ) := hp.dvd_of_dvd_pow he
    have hm : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 he2
    subst p
    exact fun hz => h2 ((two_pow_eq_one_iff d 182).1 hz)
  · rcases hp.dvd_mul.1 he with he7 | he13
    · have hm : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 he7
      subst p
      exact fun hz => h7 ((two_pow_eq_one_iff d 52).1 hz)
    · have hm : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 he13
      subst p
      exact fun hz => h13 ((two_pow_eq_one_iff d 28).1 hz)

private theorem counterexample : ¬ IsMember (1093 ^ 2) := by
  have hp : Nat.Prime 1093 := by norm_num
  have h1 : ordTwo 1093 = 364 := order_364 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 : ordTwo (1093 ^ 2) = 364 := order_364 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hφ1 : Nat.totient 1093 = 1092 := Nat.totient_prime hp
  have hφ2 : Nat.totient (1093 ^ 2) = 1193556 :=
    Nat.totient_prime_pow_succ hp 1
  rintro ⟨_, hd⟩
  rw [excess, h2, Nat.sum_divisors_prime_pow hp, hφ2] at hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    Nat.totient_one, ord_one, hφ1, hφ2, h1, h2] at hd
  exact (by decide : ¬1193556 ∣ 364 * (0 + 1 / 1 + 1092 / 364 + 1193556 / 364 - 1)) hd

end A138217Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a138217.main :=
  ⟨A138217Proof.infinite_composite, A138217Proof.excess_three_pow, A138217Proof.counterexample⟩

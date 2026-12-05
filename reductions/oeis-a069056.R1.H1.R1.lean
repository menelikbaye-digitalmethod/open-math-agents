import OMAReductions.R_oeis_a069056_R1

-- Reduction oeis-a069056.R1.H1.R1 of step oeis-a069056.R1.H1
-- Credit: @kasugan0-haruka

open ArithmeticFunction

namespace OMA.R_oeis_a069056_R1_H1_R1

private theorem primePower_sum (c p e : ℕ) (hp : p.Prime) (he : e ≠ 0) :
    OMA.S_oeis_a069056.S c (p ^ e) = 1 - (p : ℤ) ^ c := by
  unfold OMA.S_oeis_a069056.S
  rw [Nat.sum_divisors_prime_pow hp]
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i ∈ Finset.range j,
      (((p ^ (i + 1 + 1) : ℕ) : ℤ)) ^ c * moebius (p ^ (i + 1 + 1)) = 0 := by
    intro i _
    rw [moebius_apply_prime_pow hp (by omega)]
    simp
  rw [Finset.sum_eq_zero hz, moebius_apply_prime_pow hp (by omega)]
  simp
  ring

private theorem mobiusProduct (c n : ℕ) (hc : 0 < c) (hn : n ≠ 0) :
    OMA.S_oeis_a069056.S c n = ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ c) := by
  let f := ((ArithmeticFunction.pow c : ArithmeticFunction ℤ).pmul moebius) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have hf : f.IsMultiplicative :=
    (isMultiplicative_pow.natCast.pmul isMultiplicative_moebius).mul isMultiplicative_zeta.natCast
  have hs (m : ℕ) : f m = OMA.S_oeis_a069056.S c m := by
    dsimp only [f]
    rw [coe_mul_zeta_apply]
    simp [pmul_apply, OMA.S_oeis_a069056.S, hc.ne']
  rw [← hs, hf.multiplicative_factorization _ hn]
  apply Finset.prod_congr n.support_factorization
  intro p hp
  change f (p ^ n.factorization p) = _
  rw [hs]
  exact primePower_sum c p _ (Nat.prime_of_mem_primeFactors hp)
    (Finsupp.mem_support_iff.mp hp)


private theorem supportProduct_dvd (c n : ℕ) (hc : 0 < c) (hn : n ≠ 0)
    (h : OMA.S_oeis_a069056.S c n ∣ (n : ℤ) ^ c) :
    (∏ p ∈ n.primeFactors, (p ^ c - 1)) ∣ n ^ c := by
  rw [mobiusProduct c n hc hn] at h
  have hnabs := Int.natAbs_dvd_natAbs.mpr h
  change Int.natAbsHom (∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ c)) ∣ _ at hnabs
  rw [map_prod] at hnabs
  have heq (p : ℕ) (hp : p ∈ n.primeFactors) :
      Int.natAbsHom (1 - (p : ℤ) ^ c) = p ^ c - 1 := by
    change (1 - (p : ℤ) ^ c).natAbs = _
    rw [← Int.natAbs_neg, neg_sub]
    have hpos : 1 ≤ p ^ c := Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hcast : (p : ℤ) ^ c - 1 = ((p ^ c - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpos]; simp
    rw [hcast]; rfl
  simpa only [Finset.prod_congr rfl heq, Int.natAbs_pow, Int.natAbs_natCast] using hnabs

private theorem noExtraTwo (n c : ℕ) (hn : n % 4 = 2) : ¬ 2 ^ (c + 1) ∣ n ^ c := by
  have he : n = 2 * (2 * (n / 4) + 1) := by omega
  intro h
  conv at h => rhs; rw [he, mul_pow]
  rw [pow_succ] at h
  have hdiv : 2 ∣ (2 * (n / 4) + 1) ^ c := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h
  have := Nat.prime_two.dvd_of_dvd_pow hdiv
  omega

private theorem closes {c n : ℕ} (hn : n ≠ 0)
    (hprod : (∏ p ∈ n.primeFactors, (p ^ c - 1)) ∣ n ^ c)
    {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q.Prime) (hd : q ∣ p ^ c - 1) :
    q ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hq, hq.dvd_of_dvd_pow
    (hd.trans ((Finset.dvd_prod_of_mem (fun a : ℕ => a ^ c - 1) hp).trans hprod)), hn⟩

private theorem forced_subset {c n : ℕ} (hn : n ≠ 0) (h2 : 2 ∈ n.primeFactors)
    (hprod : (∏ p ∈ n.primeFactors, (p ^ c - 1)) ∣ n ^ c) (k : ℕ) :
    ((fun P : Finset ℕ => P ∪ P.biUnion (fun p => (p ^ c - 1).primeFactors))^[k]) {2} ⊆ n.primeFactors := by
  induction k with
  | zero => simpa using h2
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact ih hq
    · obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hq
      exact closes hn hprod (ih hp) (Nat.prime_of_mem_primeFactors hq)
        (Nat.dvd_of_mem_primeFactors hq)

private theorem budget {c n : ℕ} (hn : n % 4 = 2)
    (hprod : (∏ p ∈ n.primeFactors, (p ^ c - 1)) ∣ n ^ c)
    (Q : Finset ℕ) (hQ : Q ⊆ n.primeFactors) (w : ℕ → ℕ)
    (hw : ∀ p ∈ Q, 2 ^ w p ∣ p ^ c - 1) : ∑ p ∈ Q, w p ≤ c := by
  by_contra! h
  apply noExtraTwo n c hn
  apply (pow_dvd_pow 2 (show c + 1 ≤ ∑ p ∈ Q, w p by omega)).trans
  rw [← Finset.prod_pow_eq_pow_sum]
  exact (Finset.prod_dvd_prod_of_dvd _ _ hw).trans
    ((Finset.prod_dvd_prod_of_subset Q n.primeFactors (fun p => p ^ c - 1) hQ).trans hprod)

private theorem smallThree {n : ℕ} (hn : n ≠ 0) (h4 : n % 4 = 2) (h2 : 2 ∈ n.primeFactors)
    (hp : (∏ p ∈ n.primeFactors, (p ^ 3 - 1)) ∣ n ^ 3) : False := by
  have h7 : 7 ∈ n.primeFactors := closes hn hp h2 (by decide) (by decide)
  have h3 : 3 ∈ n.primeFactors := closes hn hp h7 (by decide) (by decide)
  have h13 : 13 ∈ n.primeFactors := closes hn hp h3 (by decide) (by decide)
  have hS : ({3, 7, 13} : Finset ℕ) ⊆ n.primeFactors := by
    intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  exact noExtraTwo n 3 h4 ((show 2 ^ (3 + 1) ∣ ∏ p ∈ ({3,7,13} : Finset ℕ), (p ^ 3 - 1)
    by decide).trans ((Finset.prod_dvd_prod_of_subset _ _ _ hS).trans hp))

private theorem smallFour {n : ℕ} (hn : n ≠ 0) (h4 : n % 4 = 2) (h2 : 2 ∈ n.primeFactors)
    (hp : (∏ p ∈ n.primeFactors, (p ^ 4 - 1)) ∣ n ^ 4) : False := by
  have h3 : 3 ∈ n.primeFactors := closes hn hp h2 (by decide) (by decide)
  have h5 : 5 ∈ n.primeFactors := closes hn hp h2 (by decide) (by decide)
  have hS : ({3, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  exact noExtraTwo n 4 h4 ((show 2 ^ (4 + 1) ∣ ∏ p ∈ ({3,5} : Finset ℕ), (p ^ 4 - 1)
    by decide).trans ((Finset.prod_dvd_prod_of_subset _ _ _ hS).trans hp))

/-- For odd exponents, enough powers of two are forced by the factors p - 1. -/
def H1 : Prop :=
  ∀ c : ℕ, 5 ≤ c → Odd c →
    let expand := fun P : Finset ℕ => P ∪ P.biUnion (fun p => (p ^ c - 1).primeFactors)
    ∃ k : ℕ, c < ∑ p ∈ (expand^[k] {2}).erase 2, padicValNat 2 (p - 1)

/-- For even exponents, use the exact lifting-the-exponent contribution of each odd prime. -/
def H2 : Prop :=
  ∀ c : ℕ, 6 ≤ c → Even c →
    let expand := fun P : Finset ℕ => P ∪ P.biUnion (fun p => (p ^ c - 1).primeFactors)
    ∃ k : ℕ, c < ∑ p ∈ (expand^[k] {2}).erase 2,
      (padicValNat 2 (p - 1) + padicValNat 2 (p + 1) + padicValNat 2 c - 1)

theorem main : H1 → H2 → OMA.R_oeis_a069056_R1.H1 := by
  intro hOdd hEven c n hc hn h4 _ hd
  have hn0 : n ≠ 0 := by omega
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hn0⟩
  have hprod := supportProduct_dvd c n (by omega) hn0 hd
  by_cases h3 : c = 3
  · subst c
    exact smallThree hn0 h4 h2 hprod
  by_cases h4c : c = 4
  · subst c
    exact smallFour hn0 h4 h2 hprod
  let expand := fun P : Finset ℕ => P ∪ P.biUnion (fun p => (p ^ c - 1).primeFactors)
  have hsub (k : ℕ) : (expand^[k] {2}).erase 2 ⊆ n.primeFactors :=
    (Finset.erase_subset _ _).trans (forced_subset hn0 h2 hprod k)
  rcases Nat.even_or_odd c with he | ho
  · obtain ⟨k, hk⟩ := hEven c (by obtain ⟨t, ht⟩ := he; omega) he
    apply (not_lt_of_ge (budget h4 hprod _ (hsub k) _ ?_)) hk
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors (hsub k hp)
    have hodd := pp.odd_of_ne_two (Finset.mem_erase.mp hp).1
    have hnp : ¬ 2 ∣ p := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
    have heq := padicValNat.pow_two_sub_one pp.one_lt hnp (by omega : c ≠ 0) he
    apply (padicValNat_dvd_iff_le (by
      have := Nat.one_lt_pow (by omega : c ≠ 0) pp.one_lt
      omega : p ^ c - 1 ≠ 0)).mpr
    omega
  · obtain ⟨k, hk⟩ := hOdd c (by omega) ho
    exact (not_lt_of_ge (budget h4 hprod _ (hsub k) _ (fun p _ =>
      pow_padicValNat_dvd.trans (Nat.sub_one_dvd_pow_sub_one p c)))) hk

end OMA.R_oeis_a069056_R1_H1_R1

import OMAStatements.S_oeis_a152763

/-!
For k ≥ 3 write M = 2^(k+1) − 3. The preceding Catalan number is
2^(k−1) D and the next one is M D with D odd. Thus the comparison holds
whenever M has fewer than k divisors. With exactly k divisors, a common
prime with D makes divisor-count submultiplicativity strict. With more,
only the valuations of D at primes dividing M need to be compared.

The ratio and parity observations appear in Jianing Song's 2022 comment
on OEIS A152763. The recurrence and valuation induction below adapt the
project's previously checked proof of OEIS A120069.
-/

namespace OMA.R_oeis_a152763_R1

lemma catalan_ratio (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n + 1), ← succ_mul_catalan_eq_centralBinom n] at h
  apply (mul_left_cancel₀ (a := n + 1) (by positivity))
  nlinarith only [h]

lemma catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := by
  have h := succ_mul_catalan_eq_centralBinom n
  have hp := Nat.centralBinom_pos n
  intro hz
  simp [hz] at h
  omega

lemma catalan_valuation (n : ℕ) :
    padicValNat 2 (catalan n) + padicValNat 2 (n + 1).factorial = n := by
  induction n with
  | zero => simp [catalan_zero]
  | succ n ih =>
    have hr := congrArg (padicValNat 2) (catalan_ratio n)
    have hodd : ¬ 2 ∣ 2 * n + 1 := by omega
    rw [padicValNat.mul (by omega) (catalan_ne_zero _),
      padicValNat.mul (by positivity) (catalan_ne_zero _),
      padicValNat.mul (by decide) (by omega),
      padicValNat.eq_zero_of_not_dvd hodd, padicValNat.self (by decide)] at hr
    rw [Nat.factorial_succ (n + 1), padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    change padicValNat 2 (catalan (n + 1)) +
      (padicValNat 2 (n + 2) + padicValNat 2 (n + 1).factorial) = n + 1
    omega

lemma catalan_odd_at_mersenne (k : ℕ) : Odd (catalan (2^k-1)) := by
  have h := catalan_valuation (2^k-1)
  have H := sub_one_mul_padicValNat_factorial (p := 2) (2^k)
  have eig := Nat.digits_base_pow_mul (k := k) (by decide : 1 < 2) (by decide : 0 < 1)
  simp only [mul_one] at eig
  rw [eig] at H
  simp at H
  have p : 0 < 2^k := by positivity
  rw [Nat.sub_add_cancel (by omega)] at h
  have z : padicValNat 2 (catalan (2^k-1)) = 0 := by omega
  have nd := (padicValNat.eq_zero_iff.mp z).resolve_left (by decide)
  have := catalan_ne_zero (2^k-1)
  rw [Nat.odd_iff]
  omega

lemma normalized (k : ℕ) (hk : 3 ≤ k) :
    ∃ D : ℕ, Odd D ∧ catalan (2^k-2) = 2^(k-1)*D ∧
      catalan (2^k-1) = (2^(k+1)-3)*D := by
  have pk : 2 ≤ 2^k := le_trans (by decide : 2 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hk)
  have pk' : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
  have hr := catalan_ratio (2^k-2)
  rw [show 2^k-2+2 = 2^k by omega, show 2^k-2+1 = 2^k-1 by omega,
      show 2*(2^k-2)+1 = 2^(k+1)-3 by rw [pow_succ]; omega] at hr
  have e : 2^(k-1) * catalan (2^k-1) = (2^(k+1)-3) * catalan (2^k-2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = 2^k * catalan (2^k-1) := by rw [← mul_assoc, ← pk']
      _ = _ := hr.trans (by ring)
  have co : Nat.Coprime (2^(k-1)) (2^(k+1)-3) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left, Nat.odd_iff, pow_succ]
    omega
  have hd := co.dvd_of_dvd_mul_left (e ▸ dvd_mul_right _ _)
  obtain ⟨D, hD⟩ := hd
  have two : 0 < 2^(k-1) := by positivity
  have eD : catalan (2^k-1) = (2^(k+1)-3)*D := by
    apply Nat.eq_of_mul_eq_mul_left two
    rw [e, hD]
    ring
  obtain ⟨_, od⟩ := catalan_odd_at_mersenne k
  refine ⟨D, ?_, hD, eD⟩
  rw [eD] at od
  exact ((Nat.odd_mul.mp ⟨_, od⟩).2)



open Finset

lemma cardinal_on (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : n.primeFactors ⊆ S) :
    n.divisors.card = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      ArithmeticFunction.isMultiplicative_sigma hn, Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_subset_one_on_sdiff hS
  · intro p hp
    have h : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
    simp [h]
  · intro p hp
    rw [ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]

lemma compare_on_support (m d k : ℕ) (hm : m ≠ 0) (hd : d ≠ 0)
    (h : (∏ p ∈ m.primeFactors, (m.factorization p + d.factorization p + 1)) <
      k * ∏ p ∈ m.primeFactors, (d.factorization p + 1)) :
    (m*d).divisors.card < k * d.divisors.card := by
  let S := m.primeFactors ∪ d.primeFactors
  have hs : m.primeFactors ⊆ S := Finset.subset_union_left
  have hs' : d.primeFactors ⊆ S := Finset.subset_union_right
  rw [cardinal_on (m*d) (mul_ne_zero hm hd) S (by simp [S, Nat.primeFactors_mul hm hd]),
    cardinal_on d hd S hs', Nat.factorization_mul hm hd]
  simp only [Finsupp.add_apply]
  rw [← Finset.prod_sdiff hs, ← Finset.prod_sdiff hs]
  have e : (∏ p ∈ S \ m.primeFactors, (m.factorization p + d.factorization p + 1)) =
      ∏ p ∈ S \ m.primeFactors, (d.factorization p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have z : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
    simp [z]
  rw [e, mul_left_comm k]
  exact Nat.mul_lt_mul_of_pos_left h (Finset.prod_pos fun p _ => Nat.succ_pos _)

lemma from_divisor_bound (k : ℕ) (hk : 3 ≤ k) (hl : (2^(k+1)-3).divisors.card < k) :
    (catalan (2^k-1)).divisors.card < (catalan (2^k-2)).divisors.card := by
  obtain ⟨D, oddD, e, f⟩ := normalized k hk
  rw [e, f, ((Nat.coprime_two_left.mpr oddD).pow_left (k-1)).card_divisors_mul]
  rw [← ArithmeticFunction.sigma_zero_apply (2^(k-1)),
    ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two, Nat.sub_add_cancel (by omega)]
  have hD : D ≠ 0 := by rintro rfl; simp at oddD
  calc
    _ ≤ (2^(k+1)-3).divisors.card * D.divisors.card := by
      rw [Nat.divisors_mul]; exact Finset.card_mul_le
    _ < _ := Nat.mul_lt_mul_of_pos_right hl (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hD⟩)


lemma shared_prime (m d : ℕ) (hm : m ≠ 0) (hd : d ≠ 0) (hg : Nat.gcd m d ≠ 1) :
    (m*d).divisors.card < m.divisors.card * d.divisors.card := by
  apply compare_on_support m d _ hm hd
  rw [cardinal_on m hm m.primeFactors (by rfl), ← Finset.prod_mul_distrib]
  apply Finset.prod_lt_prod (fun p _ => Nat.succ_pos _)
  · intro p hp
    nlinarith
  · obtain ⟨p, hp, h⟩ := Nat.exists_prime_and_dvd hg
    have hpm := h.trans (Nat.gcd_dvd_left m d)
    have hpd := h.trans (Nat.gcd_dvd_right m d)
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩, ?_⟩
    have hpos := Nat.mul_pos (hp.factorization_pos_of_dvd hm hpm) (hp.factorization_pos_of_dvd hd hpd)
    nlinarith

-- When the multiplier's divisor count equals k, a shared prime is enough.
def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
  let m := 2^(k+1)-3
  let d := catalan (2^k-2) / 2^(k-1)
  m.divisors.card = k → m.gcd d ≠ 1

-- Above the threshold only the prime factors of the multiplier are relevant.
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
  let m := 2^(k+1)-3
  let d := catalan (2^k-2) / 2^(k-1)
  k < m.divisors.card →
    (∏ p ∈ m.primeFactors, (m.factorization p + d.factorization p + 1)) <
      k * ∏ p ∈ m.primeFactors, (d.factorization p + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152763.main := by
  intro hg hv k hk
  unfold OMA.S_oeis_a152763.a
  let m := 2^(k+1)-3
  obtain ⟨d, od, ha, hb⟩ := normalized k hk
  have hq : catalan (2^k-2) / 2^(k-1) = d := by rw [ha, Nat.mul_div_cancel_left _ (by positivity)]
  have hp : 2^4 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hd : d ≠ 0 := by rintro rfl; simp at od
  rcases lt_trichotomy m.divisors.card k with h | e | h
  · exact from_divisor_bound k hk h
  · have g := hg k hk e
    rw [hq] at g
    rw [ha, hb, ((Nat.coprime_two_left.mpr od).pow_left (k-1)).card_divisors_mul,
      ← ArithmeticFunction.sigma_zero_apply (2^(k-1)),
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two, Nat.sub_add_cancel (by omega)]
    simpa only [e] using shared_prime m d hm hd g
  · have v := hv k hk h
    rw [hq] at v
    rw [ha, hb, ((Nat.coprime_two_left.mpr od).pow_left (k-1)).card_divisors_mul,
      ← ArithmeticFunction.sigma_zero_apply (2^(k-1)),
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two, Nat.sub_add_cancel (by omega)]
    exact compare_on_support m d k hm hd v

end OMA.R_oeis_a152763_R1


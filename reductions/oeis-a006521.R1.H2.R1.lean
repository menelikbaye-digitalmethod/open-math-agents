import OMAReductions.R_oeis_a006521_R1
import Mathlib

/-!
# Finite modulus test for a prescribed largest prime

Credit: @wesleyfei1.

For a solution m to m | k^m + k - 1 and a prime power p^a | m, Euler's
theorem implies p^a | ((k-1)^(p-1)-1). Thus fixing a possible largest prime p
puts every such modulus in the divisors of an explicit finite product.
Its least prime divisor must also give the same multiplicative order to k
and 1-k. The remaining tasks concern unbounded successful prime tests.
The base three is separated as the first case beyond the known base two.
-/

namespace OMA.R_oeis_a006521_R1_H2_R1

lemma congruence {k m d : ℕ} (hm : (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k))) (hd : d ∣ m) :
    (k : ZMod d) ^ m = 1 - k := by
  have hdiv : (d : ℤ) ∣ (m : ℤ) := by exact_mod_cast hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2 (hdiv.trans hm.2)
  push_cast at hz
  exact sub_eq_zero.mp hz

lemma odd_modulus {k m : ℕ} (hm : (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k))) : Odd m := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hz := congruence hm (even_iff_two_dvd.mp he)
  have hc : (k : ZMod 2) = 0 ∨ (k : ZMod 2) = 1 := by
    generalize (k : ZMod 2) = u
    revert u
    decide
  rcases hc with hc | hc
  · rw [hc, zero_pow hm.1.ne', sub_zero] at hz
    exact zero_ne_one hz
  · rw [hc, one_pow, sub_self] at hz
    exact one_ne_zero hz

lemma base_coprime {k m p : ℕ} (hm : (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k))) (hp : p.Prime) (hd : p ∣ m) :
    k.Coprime p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hk
  have : Fact p.Prime := ⟨hp⟩
  have hz := congruence hm hd
  have hkz : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).2 hk
  rw [hkz, zero_pow hm.1.ne', sub_zero] at hz
  exact zero_ne_one hz

lemma prime_power_bound {k m p a : ℕ} (hk : 3 ≤ k) (hm : (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k)))
    (hp : p.Prime) (ha : 0 < a) (hd : p ^ a ∣ m) :
    p ^ a ∣ (k - 1) ^ (p - 1) - 1 := by
  have hpm := (dvd_pow_self p ha.ne').trans hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr (odd_modulus hm)) (even_iff_two_dvd.mpr hpm)
  have hcp : k.Coprime (p ^ a) := (base_coprime hm hp hpm).pow_right a
  have hsub : p ^ (a - 1) ∣ m :=
    (pow_dvd_pow p (by omega : a - 1 ≤ a)).trans hd
  obtain ⟨t, ht⟩ := hsub
  have hmultip : m * (p - 1) = (p ^ a).totient * t := by
    rw [Nat.totient_prime_pow hp ha, ht]
    ring
  have heuler : (k : ZMod (p ^ a)) ^ (p ^ a).totient = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 <|
      Nat.ModEq.pow_totient hcp
  have hpower : ((k : ZMod (p ^ a)) ^ m) ^ (p - 1) = 1 := by
    rw [← pow_mul, hmultip, pow_mul, heuler, one_pow]
  rw [congruence hm hd] at hpower
  have hneg : (1 : ZMod (p ^ a)) - k = -((k - 1 : ℕ) : ZMod (p ^ a)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  have heven : Even (p - 1) := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨t, by omega⟩
  rw [hneg, heven.neg_pow] at hpower
  have hlarge : 1 ≤ (k - 1) ^ (p - 1) := Nat.succ_le_of_lt (pow_pos (by omega) _)
  apply (ZMod.natCast_eq_zero_iff _ _).1
  rw [Nat.cast_sub hlarge, Nat.cast_pow, Nat.cast_one, hpower, sub_self]

lemma boundProduct_pos (k B : ℕ) : 0 < (∏ q ∈ (Finset.Icc 2 B).filter Nat.Prime,
        q ^ (((k - 1) ^ (q - 1) - 1).factorization q)) := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.pos _

lemma modulus_dvd_boundProduct {k m B : ℕ} (hk : 3 ≤ k) (hm : (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k)))
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B) : m ∣ (∏ q ∈ (Finset.Icc 2 B).filter Nat.Prime,
        q ^ (((k - 1) ^ (q - 1) - 1).factorization q)) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p a hp hd
  by_cases ha : a = 0
  · simp [ha]
  have hpm := (dvd_pow_self p ha).trans hd
  have hin : p ∈ (Finset.Icc 2 B).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hsmall p hp hpm⟩, hp⟩
  have hp2 := hp.two_le
  have ht := Nat.one_lt_pow (by omega : p - 1 ≠ 0) (by omega : 1 < k - 1)
  have hval := (hp.pow_dvd_iff_le_factorization (by omega)).mp
    (prime_power_bound hk hm hp (Nat.pos_of_ne_zero ha) hd)
  exact (pow_dvd_pow p hval).trans
    (Finset.dvd_prod_of_mem (fun p : ℕ => p ^ (((k - 1) ^ (p - 1) - 1).factorization p)) hin)

lemma finite_bounded_prime_support (k B : ℕ) (hk : 3 ≤ k) :
    {m : ℕ | (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k)) ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B}.Finite := by
  refine (Set.finite_Iic ((∏ q ∈ (Finset.Icc 2 B).filter Nat.Prime,
        q ^ (((k - 1) ^ (q - 1) - 1).factorization q)))).subset ?_
  intro m hm
  exact Nat.le_of_dvd (boundProduct_pos k B) (modulus_dvd_boundProduct hk hm.1 hm.2)

theorem infinitude_iff_unbounded_primes (k : ℕ) (hk : 3 ≤ k) :
    {m : ℕ | (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k))}.Infinite ↔
      ∀ B : ℕ, ∃ m p : ℕ, (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k)) ∧ p.Prime ∧ p ∣ m ∧ B < p := by
  classical
  constructor
  · intro hinf B
    by_contra! h
    exact hinf ((finite_bounded_prime_support k B hk).subset (fun m hm => ⟨hm, fun p hp hd => h m p hm hp hd⟩))
  · intro h hfin
    let B := hfin.toFinset.sup id
    obtain ⟨m, p, hm, _, hd, hB⟩ := h B
    have hmem : m ∈ hfin.toFinset := hfin.mem_toFinset.mpr hm
    have hle : m ≤ B := Finset.le_sup (f := id) hmem
    exact (Nat.le_of_dvd hm.1 hd).trans hle |>.not_gt hB

lemma least_prime_same_order {k m p : ℕ} (hm : (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k))) (hp : p.Prime) (hd : p ∣ m)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) :
    orderOf ((k : ZMod p)) = orderOf ((1 : ZMod p) - k) := by
  have : Fact p.Prime := ⟨hp⟩
  have hkn : (k : ZMod p) ≠ 0 := fun hz =>
    (hp.coprime_iff_not_dvd.mp (base_coprime hm hp hd).symm)
      ((ZMod.natCast_eq_zero_iff k p).mp hz)
  let u : (ZMod p)ˣ := Units.mk0 _ hkn
  have horder : orderOf u ∣ p - 1 := ZMod.orderOf_units_dvd_card_sub_one u
  have hcop : (orderOf u).Coprime m := by
    apply Nat.coprime_of_dvd
    intro q hq hqord hqm
    have hpt := hp.two_le
    have hqbound := Nat.le_of_dvd (by omega : 0 < p - 1) (hqord.trans horder)
    have hge := hmin q hq hqm
    omega
  rw [← congruence hm hd]
  change orderOf (u : ZMod p) = orderOf ((u : ZMod p) ^ m)
  rw [← Units.val_pow_eq_pow_val, orderOf_units, orderOf_units, orderOf_pow, hcop.gcd_eq_one, Nat.div_one]

/-- For a given largest prime p, all eligible moduli lie among the divisors
of an explicit integer whose factors are at most p. -/
theorem infinitude_iff_finite_tests (k : ℕ) (hk : 3 ≤ k) :
    {m : ℕ | (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k))}.Infinite ↔
      ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
        ∃ m ∈ ((∏ q ∈ (Finset.Icc 2 p).filter Nat.Prime,
        q ^ (((k - 1) ^ (q - 1) - 1).factorization q))).divisors, (0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k)) ∧ p ∣ m ∧
          orderOf (k : ZMod m.minFac) = orderOf ((1 : ZMod m.minFac) - k) := by
  rw [infinitude_iff_unbounded_primes k hk]
  constructor
  · intro h B
    obtain ⟨m, q, hm, hq, hqm, hB⟩ := h B
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm.1.ne'⟩
    have hne : m.primeFactors.Nonempty := ⟨q, hqmem⟩
    let p := m.primeFactors.max' hne
    have hmem : p ∈ m.primeFactors := Finset.max'_mem _ hne
    obtain ⟨hp, hpm, _⟩ := Nat.mem_primeFactors.mp hmem
    have hqle : q ≤ p := Finset.le_max' _ _ hqmem
    have hsmall (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) : r ≤ p :=
      Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hr, hrm, hm.1.ne'⟩)
    have hm1 : m ≠ 1 := fun h => hp.not_dvd_one (h ▸ hpm)
    have hleast := least_prime_same_order hm (Nat.minFac_prime hm1) (Nat.minFac_dvd m)
      (fun _ hq hd => Nat.minFac_le_of_dvd hq.two_le hd)
    exact ⟨p, hB.trans_le hqle, hp, m,
      Nat.mem_divisors.mpr ⟨modulus_dvd_boundProduct hk hm hsmall, (boundProduct_pos k p).ne'⟩,
      hm, hpm, hleast⟩
  · intro h B
    obtain ⟨p, hB, hp, m, _, hm, hpm, _⟩ := h B
    exact ⟨m, p, hm, hp, hpm, hB⟩

/-- Unbounded successful prime tests in the smallest unresolved base. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
    ∃ m ∈ (∏ q ∈ (Finset.Icc 2 p).filter Nat.Prime,
        q ^ ((2 ^ (q - 1) - 1).factorization q)).divisors,
      0 < m ∧ (m : ℤ) ∣ 3 ^ m + 2 ∧ p ∣ m ∧
        orderOf (3 : ZMod m.minFac) = orderOf (-2 : ZMod m.minFac)

/-- Unbounded successful prime tests in each higher base. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
    ∃ m ∈ (∏ q ∈ (Finset.Icc 2 p).filter Nat.Prime,
        q ^ (((k - 1) ^ (q - 1) - 1).factorization q)).divisors,
      0 < m ∧ (m : ℤ) ∣ (k : ℤ) ^ m - (1 - k) ∧ p ∣ m ∧
        orderOf (k : ZMod m.minFac) = orderOf ((1 : ZMod m.minFac) - k)

theorem main : H1 → H2 → OMA.R_oeis_a006521_R1.H2 := by
  intro h1 h2 k hk
  apply (infinitude_iff_finite_tests k hk).2
  rcases eq_or_lt_of_le hk with rfl | hlt
  · intro B
    obtain ⟨p, hpB, hp, m, hmem, hm, hcong, hpm, horder⟩ := h1 B
    have hd : (m : ℤ) ∣ (3 : ℤ) ^ m - (1 - (3 : ℕ)) := by
      norm_num at hcong ⊢
      simpa only [sub_neg_eq_add] using hcong
    have he : (1 : ZMod m.minFac) - (3 : ℕ) = -2 := by push_cast; ring
    exact ⟨p, hpB, hp, m, hmem, ⟨hm, hd⟩, hpm, he.symm ▸ horder⟩
  · intro B
    obtain ⟨p, hpB, hp, m, hmem, hm, hcong, hpm, horder⟩ := h2 k (by omega) B
    exact ⟨p, hpB, hp, m, hmem, ⟨hm, hcong⟩, hpm, horder⟩

end OMA.R_oeis_a006521_R1_H2_R1

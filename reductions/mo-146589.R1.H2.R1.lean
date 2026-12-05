import OMAReductions.R_mo_146589_R1

/-!
# Arithmetic constraints on a high-exponent counterexample

For the factorization n = m p^(k+1), the factor congruence from the parent gives
a gap of at least one entire geometric sum. Parity splits the remaining cases.
When p = 2 and k is even, Euler's product formula modulo three restricts both
the prime factors of the cofactor and their number. With an odd base and even k,
the paired geometric sum forces p = 1 mod 4, k = 0 mod 4, and odd sigma(m).

The original congruence was posed by Alexey Ustinov on MathOverflow. Dujella
and Luca study its fixed-prime-support cases (doi:10.1017/S1446788712000614).
-/

open ArithmeticFunction Finset
open scoped BigOperators

namespace OMA.R_mo_146589_R1_H2_R1

private lemma sum_pow_one_mod {p q : ℕ} (hp : p ≡ 1 [MOD q]) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) ≡ n [MOD q] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ]
    exact ih.add (by simpa only [one_pow] using hp.pow n)

private lemma sigma_mod_one {p q k : ℕ} (hp : Nat.Prime p) (h : p ≡ 1 [MOD q]) :
    (sigma 1 (p ^ (k + 1))) ≡ k + 2 [MOD q] := by
  rw [sigma_one_apply_prime_pow hp]
  exact sum_pow_one_mod h (k + 2)

private lemma test_four {m p k : ℕ} (hm : 2 < m) (hp : Nat.Prime p)
    (hc : m.Coprime p) (hk : 3 ≤ k) (ht : (m * p ^ (k + 1) * Nat.totient (m * p ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * p ^ (k + 1))])) :
    ¬ 4 ∣ sigma 1 (m * p ^ (k + 1)) := by
  intro hfour
  have hnum : 4 ∣ m * p ^ (k + 1) * (m * p ^ (k + 1)).totient := by
    rcases hp.eq_two_or_odd with he | ho
    · subst p
      have hh : 4 ∣ 2 ^ (k + 1) := by
        rw [show 4 = 2 ^ 2 by decide]
        exact pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _
    · rw [Nat.totient_mul (hc.pow_right _), Nat.totient_prime_pow_succ hp]
      obtain ⟨u, hu⟩ := even_iff_two_dvd.mp (Nat.totient_even hm)
      have hf : 2 ∣ p - 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      obtain ⟨v, hv⟩ := hf
      refine ⟨m * p ^ (k + 1) * (u * (p ^ k * v)), ?_⟩
      rw [hu, hv]
      ring
  have hh := (Nat.ModEq.of_dvd hfour ht).symm.trans (Nat.modEq_zero_iff_dvd.mpr hnum)
  exact (by decide : ¬ 4 ∣ 2) (Nat.modEq_zero_iff_dvd.mp hh)

private lemma geom_even (p t : ℕ) :
    (∑ i ∈ range (2 * t), p ^ i) = (p + 1) * (∑ i ∈ range t, p ^ (2 * i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, pow_succ]
    ring

private lemma sigma_even_length {p k : ℕ} (hp : Nat.Prime p) (hk : Even k) :
    p + 1 ∣ (sigma 1 (p ^ (k + 1))) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨t, ht⟩ := hk
  rw [show k + 1 + 1 = 2 * (t + 1) by omega, geom_even]
  exact dvd_mul_right ..

private lemma test_gcd {m p k : ℕ} (hp : Nat.Prime p) (hc : m.Coprime p)
    (ht : (m * p ^ (k + 1) * Nat.totient (m * p ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * p ^ (k + 1))])) : (p - 1).gcd (k + 2) ∣ 2 := by
  let d := (p - 1).gcd (k + 2)
  have hpm : d ∣ p - 1 := Nat.gcd_dvd_left _ _
  have hkm : d ∣ k + 2 := Nat.gcd_dvd_right _ _
  have hp1 : p ≡ 1 [MOD d] := by
    rw [← Nat.sub_add_cancel hp.one_le]
    exact Nat.add_modEq_right_iff.mpr hpm
  have hs : d ∣ (sigma 1 (p ^ (k + 1))) := Nat.modEq_zero_iff_dvd.mp
    ((sigma_mod_one hp hp1).trans (Nat.modEq_zero_iff_dvd.mpr hkm))
  have hc' := (OMA.R_mo_146589_R1.factor_congruence hp hc ht).of_dvd hs
  have hl : d ∣ (m * Nat.totient m) * (p - 1) := dvd_mul_of_dvd_right hpm _
  have hr : 2 * p ^ 3 ≡ 2 [MOD d] := by
    simpa only [one_pow, mul_one] using (hp1.pow 3).mul_left 2
  exact Nat.modEq_zero_iff_dvd.mp
    (hr.symm.trans (hc'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hl)))

private lemma a_pos {m : ℕ} (hm : 2 < m) : 0 < (m * Nat.totient m) := by
  exact Nat.mul_pos (by omega) (Nat.totient_pos.mpr (by omega))

private lemma test_gap {m p k : ℕ} (hm : 2 < m) (hp : Nat.Prime p)
    (hc : m.Coprime p) (hk : 3 ≤ k) (ht : (m * p ^ (k + 1) * Nat.totient (m * p ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * p ^ (k + 1))])) :
    (sigma 1 (p ^ (k + 1))) + 2 * p ^ 3 ≤ (m * Nat.totient m) * (p - 1) := by
  have big : p ^ (k + 1) < (sigma 1 (p ^ (k + 1))) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    have positive : 0 < ∑ i ∈ range (k + 1), p ^ i :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr (by omega), by simp⟩
    omega
  have small : 2 * p ^ 3 < (sigma 1 (p ^ (k + 1))) := calc
    _ ≤ p * p ^ k := Nat.mul_le_mul hp.two_le (Nat.pow_le_pow_right hp.pos hk)
    _ = p ^ (k + 1) := by rw [pow_succ, mul_comm]
    _ < _ := big
  have ne : (m * Nat.totient m) * (p - 1) ≠ 2 * p ^ 3 := by
    intro eqn
    have hdiv : m ∣ 2 * p ^ 3 := by
      rw [← eqn]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    have htwo := (hc.pow_right 3).dvd_of_dvd_mul_right hdiv
    exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) htwo)
  have hmod : (m * Nat.totient m) * (p - 1) ≡ 2 * p ^ 3 [MOD (sigma 1 (p ^ (k + 1)))] :=
    OMA.R_mo_146589_R1.factor_congruence hp hc ht
  have gt : 2 * p ^ 3 < (m * Nat.totient m) * (p - 1) := by
    by_contra! le
    exact ne (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (le.trans_lt small), Nat.mod_eq_of_lt small]
        using hmod)
  exact Nat.add_comm _ _ ▸ hmod.symm.add_le_of_lt gt

private lemma test_even_exp {m p k : ℕ} (hm : 2 < m) (hp : Nat.Prime p)
    (hc : m.Coprime p) (hk : Even k) (ht : (m * p ^ (k + 1) * Nat.totient (m * p ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * p ^ (k + 1))])) :
    p + 1 ∣ 2 * ((m * Nat.totient m) - 1) := by
  have h : (m * Nat.totient m) * (p - 1) ≡ 2 * p ^ 3 [MOD p + 1] :=
    (OMA.R_mo_146589_R1.factor_congruence hp hc ht).of_dvd (sigma_even_length hp hk)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  push_cast [Nat.cast_sub hp.one_le] at h
  have hpneg : (p : ZMod (p + 1)) = -1 := by
    have e : (p : ZMod (p + 1)) + 1 = 0 :=
      by exact_mod_cast (ZMod.natCast_self (p + 1))
    linear_combination e
  rw [hpneg] at h
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast [Nat.cast_sub (a_pos hm)]
  linear_combination -h

private lemma test_p_sigma_m {m p k : ℕ} (hp2 : 2 < p) (hc : m.Coprime p)
    (ht : (m * p ^ (k + 1) * Nat.totient (m * p ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * p ^ (k + 1))])) : ¬ p ∣ sigma 1 m := by
  intro hd
  have hs : p ∣ sigma 1 (m * p ^ (k + 1)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right _)]
    exact dvd_mul_of_dvd_left hd _
  have hn : p ∣ m * p ^ (k + 1) * (m * p ^ (k + 1)).totient :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _
  have hh := (Nat.ModEq.of_dvd hs ht).symm.trans (Nat.modEq_zero_iff_dvd.mpr hn)
  exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) (Nat.modEq_zero_iff_dvd.mp hh))

private lemma test_odd_even {m p k : ℕ} (hm : 2 < m) (hp : Nat.Prime p)
    (ho : Odd p) (hc : m.Coprime p) (hk : 3 ≤ k) (he : Even k) (ht : (m * p ^ (k + 1) * Nat.totient (m * p ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * p ^ (k + 1))])) :
    p % 4 = 1 ∧ k % 4 = 0 ∧ Odd (sigma 1 m) ∧ (p + 1) / 2 ∣ (m * Nat.totient m) - 1 := by
  have hfour : ¬ 4 ∣ sigma 1 m * (sigma 1 (p ^ (k + 1))) := by
    have eq : sigma 1 (m * p ^ (k + 1)) = sigma 1 m * (sigma 1 (p ^ (k + 1))) :=
      isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right _)
    exact eq ▸ test_four hm hp hc hk ht
  have hfactor := sigma_even_length hp he
  have hfourp : ¬ 4 ∣ p + 1 := by
    intro hd
    exact hfour (dvd_mul_of_dvd_right (hd.trans hfactor) _)
  have hpmod : p % 4 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hfourp
    have := Nat.odd_iff.mp ho
    omega
  have hfourk : ¬ 4 ∣ k + 2 := by
    intro hd
    have hd' : 4 ∣ (p - 1).gcd (k + 2) := Nat.dvd_gcd (by
      rw [Nat.dvd_iff_mod_eq_zero]
      have := hp.two_le
      omega) hd
    exact (by decide : ¬ 4 ∣ 2) (hd'.trans (test_gcd hp hc ht))
  have hkmod : k % 4 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hfourk
    have := Nat.even_iff.mp he
    omega
  have hmod2 : 2 ∣ p + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hco : Odd (sigma 1 m) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    exact hfour (mul_dvd_mul hd (hmod2.trans hfactor))
  refine ⟨hpmod, hkmod, hco, ?_⟩
  have hd := test_even_exp hm hp hc he ht
  have eq : p + 1 = 2 * ((p + 1) / 2) := by omega
  rw [eq] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide) hd

private lemma a_mod_three {m : ℕ} (h : (m * Nat.totient m) ≡ 1 [MOD 3]) :
    (∀ q ∈ m.primeFactors, q % 3 = 2) ∧ Even m.primeFactors.card := by
  have n3 : ¬ 3 ∣ (m * Nat.totient m) := by
    intro hd
    exact (by decide : ¬ 3 ∣ 1) ((h.dvd_iff dvd_rfl).mp hd)
  have hm3 : ¬ 3 ∣ m := fun hd => n3 (dvd_mul_of_dvd_left hd _)
  have ht3 : ¬ 3 ∣ m.totient := fun hd => n3 (dvd_mul_of_dvd_right hd _)
  have residues : ∀ q ∈ m.primeFactors, q % 3 = 2 := by
    intro q hq
    have qdiv := Nat.dvd_of_mem_primeFactors hq
    have hq0 : ¬ 3 ∣ q := fun hd => hm3 (hd.trans qdiv)
    have hq1 : ¬ 3 ∣ q - 1 := by
      intro hd
      have qp := Nat.prime_of_mem_primeFactors hq
      rw [← Nat.totient_prime qp] at hd
      exact ht3 (hd.trans (Nat.totient_dvd_of_dvd qdiv))
    rw [Nat.dvd_iff_mod_eq_zero] at hq0 hq1
    have := (Nat.prime_of_mem_primeFactors hq).one_le
    omega
  refine ⟨residues, ?_⟩
  have qmod (q : ℕ) (hq : q ∈ m.primeFactors) : (q : ZMod 3) = -1 := by
    have he : q ≡ 2 [MOD 3] := by
      simpa [Nat.ModEq] using residues q hq
    calc
      (q : ZMod 3) = ((2 : ℕ) : ZMod 3) := (ZMod.natCast_eq_natCast_iff ..).mpr he
      _ = -1 := by decide
  have mulq : (∏ q ∈ m.primeFactors, (q : ZMod 3)) = (-1) ^ m.primeFactors.card := by
    rw [← prod_const]
    exact prod_congr rfl qmod
  have mulqm : (∏ q ∈ m.primeFactors, ((q - 1 : ℕ) : ZMod 3)) = 1 := by
    calc
      _ = ∏ q ∈ m.primeFactors, (1 : ZMod 3) := by
        apply prod_congr rfl
        intro q hq
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).one_le, qmod q hq, Nat.cast_one]
        decide
      _ = 1 := prod_const_one
  have phi : (m.totient : ZMod 3) * (-1) ^ m.primeFactors.card = m := by
    have hh := congrArg (fun n : ℕ => (n : ZMod 3)) (Nat.totient_mul_prod_primeFactors m)
    push_cast at hh
    rwa [mulq, mulqm, mul_one] at hh
  have nzero : (m : ZMod 3) ≠ 0 := fun hz =>
    hm3 ((ZMod.natCast_eq_zero_iff ..).mp hz)
  have hsq : (m : ZMod 3) ^ 2 = 1 := by
    exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1) _ nzero
  have ha : (m : ZMod 3) * m.totient = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr h
  apply (neg_one_pow_eq_one_iff_even (by decide : (-1 : ZMod 3) ≠ 1)).mp
  calc
    (-1 : ZMod 3) ^ m.primeFactors.card =
        ((m : ZMod 3) * m.totient) * (-1) ^ m.primeFactors.card := by rw [ha, one_mul]
    _ = (m : ZMod 3) ^ 2 := by rw [mul_assoc, phi, sq]
    _ = 1 := hsq


private lemma test_gap_two {m k : ℕ} (hm : 2 < m) (hc : m.Coprime 2)
    (hk : 3 ≤ k) (ht : (m * 2 ^ (k + 1) * Nat.totient (m * 2 ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * 2 ^ (k + 1))])) :
    2 ^ (k + 2) + 15 ≤ (m * Nat.totient m) := by
  have geo : (sigma 1 (2 ^ (k + 1))) + 1 = 2 ^ (k + 2) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa only [Nat.mul_one, show (1 : ℕ) + 1 = 2 by decide] using
      geom_sum_mul_add (1 : ℕ) (k + 2)
  have gap := test_gap hm Nat.prime_two hc hk ht
  norm_num at gap
  omega

/-- Base two and an odd exponent parameter. -/
def H1 : Prop := ∀ m k : ℕ, 2 < m → m.Coprime 2 → 3 ≤ k → Odd k →
  2 ^ (k + 2) + 15 ≤ (m * Nat.totient m) → ¬ (m * 2 ^ (k + 1) * Nat.totient (m * 2 ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * 2 ^ (k + 1))])

/-- Base two and an even exponent parameter force the cofactor to have an even
number of prime divisors, all of residue two modulo three. -/
def H2 : Prop := ∀ m k : ℕ, 2 < m → m.Coprime 2 → 3 ≤ k → Even k →
  2 ^ (k + 2) + 15 ≤ (m * Nat.totient m) →
  (∀ q ∈ m.primeFactors, q % 3 = 2) → Even m.primeFactors.card → ¬ (m * 2 ^ (k + 1) * Nat.totient (m * 2 ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * 2 ^ (k + 1))])

/-- For an odd base and odd exponent parameter, the length of the geometric
sum is coprime to the base minus one. -/
def H3 : Prop := ∀ m p k : ℕ, 2 < m → p.Prime → Odd p → m.Coprime p → 3 ≤ k → Odd k →
  (sigma 1 (p ^ (k + 1))) + 2 * p ^ 3 ≤ (m * Nat.totient m) * (p - 1) →
  (p - 1).gcd (k + 2) = 1 → ¬ p ∣ sigma 1 m → ¬ (m * p ^ (k + 1) * Nat.totient (m * p ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * p ^ (k + 1))])

/-- For an odd base and even exponent parameter, the geometric sum has exactly
one factor of two and the complementary divisor sum is odd. -/
def H4 : Prop := ∀ m p k : ℕ, 2 < m → p.Prime → Odd p → m.Coprime p → 3 ≤ k → Even k →
  (sigma 1 (p ^ (k + 1))) + 2 * p ^ 3 ≤ (m * Nat.totient m) * (p - 1) →
  p % 4 = 1 → k % 4 = 0 → Odd (sigma 1 m) → (p + 1) / 2 ∣ (m * Nat.totient m) - 1 →
  (p - 1).gcd (k + 2) = 2 → ¬ p ∣ sigma 1 m → ¬ (m * p ^ (k + 1) * Nat.totient (m * p ^ (k + 1))
      ≡ 2 [MOD sigma 1 (m * p ^ (k + 1))])

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_146589_R1.H2 := by
  intro h1 h2 h3 h4 m p k hm hp hc hk _ ht
  rcases hp.eq_two_or_odd with rfl | residue
  · have gap := test_gap_two hm hc hk ht
    by_cases even : Even k
    · have divides : 3 ∣ 2 * ((m * Nat.totient m) - 1) :=
        test_even_exp hm Nat.prime_two hc even ht
      have hdiv : 3 ∣ (m * Nat.totient m) - 1 :=
        (Nat.prime_three.dvd_mul.mp divides).resolve_left (by decide)
      have ha : (m * Nat.totient m) ≡ 1 [MOD 3] := ((Nat.modEq_iff_dvd' (a_pos hm)).mpr hdiv).symm
      obtain ⟨residues, count⟩ := a_mod_three ha
      exact h2 m k hm hc hk even gap residues count ht
    · exact h1 m k hm hc hk (Nat.not_even_iff_odd.mp even) gap ht
  · have ho : Odd p := Nat.odd_iff.mpr residue
    have hlarge := test_gap hm hp hc hk ht
    have hno : ¬ p ∣ sigma 1 m := test_p_sigma_m (by have := hp.two_le; omega) hc ht
    have hg := test_gcd hp hc ht
    by_cases even : Even k
    · obtain ⟨hp4, hk4, hs, ha⟩ := test_odd_even hm hp ho hc hk even ht
      have htwo : 2 ∣ (p - 1).gcd (k + 2) := Nat.dvd_gcd
        (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
        (by rw [Nat.dvd_iff_mod_eq_zero]; have := Nat.even_iff.mp even; omega)
      exact h4 m p k hm hp ho hc hk even hlarge hp4 hk4 hs ha (Nat.dvd_antisymm hg htwo) hno ht
    · have odd := Nat.not_even_iff_odd.mp even
      have hone : (p - 1).gcd (k + 2) = 1 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp hg with h | h
        · exact h
        · have hd := Nat.gcd_dvd_right (p - 1) (k + 2)
          rw [h, Nat.dvd_iff_mod_eq_zero] at hd
          have := Nat.odd_iff.mp odd
          omega
      exact h3 m p k hm hp ho hc hk odd hlarge hone hno ht

end OMA.R_mo_146589_R1_H2_R1

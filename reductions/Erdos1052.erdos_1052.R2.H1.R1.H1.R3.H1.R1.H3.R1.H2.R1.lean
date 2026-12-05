import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R1_H3_R1
import Mathlib

/-!
# The repeated part of `2 ^ a + 1`: the `gcd(z, a)` part and the Wieferich part
(`Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R1.H3.R1.H2.R1`)

Write `a = n.factorization 2` and `z = 2 ^ a + 1`. For an odd prime `p ∣ z`, lifting the exponent
gives the exact identity

  `v_p(2 ^ a + 1) = v_p(2 ^ (p - 1) - 1) + v_p(a)`

(`v_p(2 ^ a + 1) = v_p(4 ^ a - 1)`, and `(4 ^ a) ^ (p - 1) = (2 ^ (p - 1)) ^ (2 a)`, with
`padicValNat.pow_sub_pow` applied to both sides). Hence a prime `p` with `p ^ 2 ∣ z` either divides
`a`, or does not divide `a` and is a base-2 Wieferich prime (`p ^ 2 ∣ 2 ^ (p - 1) - 1`) with
`v_p(z) = v_p(2 ^ (p - 1) - 1)`.

* `H1`: the part of `z` at primes dividing `a` (the `gcd(z, a)` part, where `v_p(z) = v_p(2^(p-1)-1) + v_p(a)`)
  is uniformly bounded. This is where the known near-miss constructions with `a = 3 ^ k` live.
* `H2`: the Wieferich part of `z` (primes `p ∣ z` with `p ∤ a` and `p ^ 2 ∣ 2 ^ (p - 1) - 1`, each with
  exponent `v_p(2 ^ (p - 1) - 1)`) is uniformly bounded.

`main` proves the lifting-the-exponent identity and splits the repeated part of `z` into these two
products, so the bound is `B1 * B2`.
-/

-- Credit: @muhuuh

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R1_H3_R1_H2_R1

/-- The part of `z = 2 ^ a + 1` at primes dividing `a = v_2(n)` is uniformly bounded. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (∏ p ∈ z.primeFactors.filter (fun p => p ∣ n.factorization 2), p ^ z.factorization p) ≤ A

/-- The base-2 Wieferich part of `z = 2 ^ a + 1` (primes not dividing `a`) is uniformly bounded. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (∏ p ∈ z.primeFactors.filter (fun p => ¬ p ∣ n.factorization 2 ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1),
      p ^ padicValNat p (2 ^ (p - 1) - 1)) ≤ A

/-- Lifting the exponent for `2 ^ a + 1`: for an odd prime `p ∣ 2 ^ a + 1`,
`v_p(2 ^ a + 1) = v_p(2 ^ (p - 1) - 1) + v_p(a)`. -/
theorem padicValNat_two_pow_add_one {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ 2 ^ a + 1) :
    padicValNat p (2 ^ a + 1) = padicValNat p (2 ^ (p - 1) - 1) + padicValNat p a := by
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hn2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hn2pow : ∀ k, ¬ p ∣ 2 ^ k := fun k h => hn2 (hp.dvd_of_dvd_pow h)
  have ha : a ≠ 0 := by
    rintro rfl
    exact hn2 (by simpa using hdvd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr ha)
  -- `4 ^ a - 1 = (2 ^ a + 1) * (2 ^ a - 1)`
  have h4 : (4 : ℕ) ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
  have hfac : 4 ^ a - 1 = (2 ^ a + 1) * (2 ^ a - 1) := by
    rw [h4, ← Nat.mul_self_sub_mul_self_eq (2 ^ a) 1]
  have hnm : ¬ p ∣ 2 ^ a - 1 := by
    intro h
    have h' := Nat.dvd_sub hdvd h
    have he : 2 ^ a + 1 - (2 ^ a - 1) = 2 := by omega
    rw [he] at h'
    exact hn2 h'
  have hv4 : padicValNat p (4 ^ a - 1) = padicValNat p (2 ^ a + 1) := by
    rw [hfac, padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd hnm, add_zero]
  -- first lift: `(4 ^ a) ^ (p - 1) - 1`
  have h41 : 1 < 4 ^ a := by
    calc 1 < 4 ^ 1 := by norm_num
      _ ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr ha)
  have hdvd4 : p ∣ 4 ^ a - 1 := by
    rw [hfac]; exact Dvd.dvd.mul_right hdvd _
  have hn4 : ¬ p ∣ 4 ^ a := by
    rw [h4, ← pow_add]; exact hn2pow _
  have hL1 := padicValNat.pow_sub_pow (x := 4 ^ a) (y := 1) hodd h41 hdvd4 hn4
    (n := p - 1) (by omega)
  have hpm1 : padicValNat p (p - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [hpm1, add_zero, one_pow] at hL1
  -- second lift: `(2 ^ (p - 1)) ^ (2 * a) - 1`
  have h21 : 1 < 2 ^ (p - 1) := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hferm : p ∣ 2 ^ (p - 1) - 1 := by
    have hcop : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two hp).mpr (fun h => hp2 h.symm)
    have hmod := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at hmod
    exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp hmod.symm
  have hL2 := padicValNat.pow_sub_pow (x := 2 ^ (p - 1)) (y := 1) hodd h21 hferm (hn2pow _)
    (n := 2 * a) (by omega)
  rw [one_pow, padicValNat.mul (by norm_num) ha, padicValNat.eq_zero_of_not_dvd hn2,
    zero_add] at hL2
  have hpow : (4 ^ a) ^ (p - 1) = (2 ^ (p - 1)) ^ (2 * a) := by
    rw [← pow_mul, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  rw [← hv4, ← hL1, hpow, hL2]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R1_H3_R1.H2 := by
  intro h1 h2
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨B1 * B2, ?_⟩
  intro n hn hpos hdiv S R z hS ha3 hcard hz hR
  have e1 := hB1 n hn hpos hdiv hS ha3 hcard hz hR
  have e2 := hB2 n hn hpos hdiv hS ha3 hcard hz hR
  -- name the pieces
  set a := n.factorization 2 with ha_def
  have hz0 : z ≠ 0 := by simp [z]
  have hz_odd : ∀ p ∈ z.primeFactors, p ≠ 2 := by
    intro p hp hp2
    subst hp2
    have h2z : 2 ∣ z := Nat.dvd_of_mem_primeFactors hp
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2a).mp h2z
    omega
  set F := z.primeFactors.filter (fun p => z.factorization p ≠ 1) with hF
  show (∏ p ∈ F, p ^ z.factorization p) ≤ B1 * B2
  rw [← Finset.prod_filter_mul_prod_filter_not F (fun p => p ∣ a)]
  apply Nat.mul_le_mul
  · refine le_trans (Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_) e1
    · intro p hp
      simp only [F, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1.1, hp.2⟩
    · intro p hp _
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  · have key : ∀ p ∈ F.filter (fun p => ¬ p ∣ a),
        z.factorization p = padicValNat p (2 ^ (p - 1) - 1) ∧
          p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
      intro p hp
      simp only [F, Finset.mem_filter] at hp
      obtain ⟨⟨hpz, hne1⟩, hna⟩ := hp
      have hpp := Nat.prime_of_mem_primeFactors hpz
      have hp2 := hz_odd p hpz
      have hpdz := Nat.dvd_of_mem_primeFactors hpz
      have hval : z.factorization p = padicValNat p (2 ^ (p - 1) - 1) := by
        rw [Nat.factorization_def z hpp]
        show padicValNat p (2 ^ a + 1) = _
        rw [padicValNat_two_pow_add_one hpp hp2 hpdz, padicValNat.eq_zero_of_not_dvd hna,
          add_zero]
      refine ⟨hval, ?_⟩
      have hpos1 : 1 ≤ z.factorization p := by
        rw [Nat.factorization_def z hpp]
        have := Fact.mk hpp
        exact one_le_padicValNat_of_dvd hz0 hpdz
      have hge : 2 ≤ padicValNat p (2 ^ (p - 1) - 1) := by omega
      have := Fact.mk hpp
      have hne0 : 2 ^ (p - 1) - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ (p - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num)
              (by have := hpp.two_le; omega)
        omega
      exact (padicValNat_dvd_iff_le hne0).mpr hge
    rw [Finset.prod_congr rfl (fun p hp => by rw [(key p hp).1])]
    refine le_trans (Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_) e2
    · intro p hp
      have hk := key p hp
      simp only [F, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1.1, hp.2, hk.2⟩
    · intro p hp _
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R1_H3_R1_H2_R1

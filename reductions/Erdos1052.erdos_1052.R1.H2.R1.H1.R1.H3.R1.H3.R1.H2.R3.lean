import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- Credit: @CodeWhale44 (Jared Whalen, research direction). AI-assisted proof by Codex.
-- The prime-power argument extends the parent div_src by @adammcarter and the distinct
-- prime layers in @physbuzz's team note 200515 to higher powers of a single prime.
-- H1 leaves the two-prime case with only the other repeated prime available to realize
-- each exact order. H2 leaves the larger-support case with a witness for every power.
-- Neither of the remaining uniform bounds is claimed here.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 2 →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∀ r ∈ S, r ≠ q → ∀ d j : ℕ, d.Prime → d % 3 = 2 →
        d ^ (j+1) ∣ n.factorization q →
        (r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j+1) ∧ d ^ (j+1) ∣ r-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∀ d j : ℕ, d.Prime → d % 3 = 2 → d ^ (j+1) ∣ n.factorization q →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧
          (r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j+1) ∧ d ^ (j+1) ∣ r-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- The prime detected in a layer has the exact prime-power order unless it is d itself.
theorem layer_order {q d j r Q : ℕ} (hd : d.Prime) (hr : r.Prime) (od : Odd d)
    (balance : 1 + (q ^ (d ^ j)) ^ d = (q ^ (d ^ j) + 1) * Q)
    (residue : Nat.ModEq (q ^ (d ^ j) + 1) Q d) (hdiv : r ∣ Q) :
    r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j+1) ∧ d ^ (j+1) ∣ r-1) := by
  let : Fact d.Prime := ⟨hd⟩
  let : Fact r.Prime := ⟨hr⟩
  let x : ZMod r := -(q : ZMod r)
  have oj : Odd (d ^ j) := od.pow
  have oj' : Odd (d ^ (j+1)) := od.pow
  have hzero : ((1 + (q ^ (d ^ j)) ^ d : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (balance ▸ dvd_mul_of_dvd_right hdiv _)
  push_cast at hzero
  have htop : x ^ (d ^ (j+1)) = 1 := by
    change (-(q : ZMod r)) ^ (d ^ (j+1)) = 1
    rw [oj'.neg_pow, pow_succ d j, pow_mul]
    linear_combination -hzero
  by_cases hlow : x ^ (d ^ j) = 1
  · left
    change (-(q : ZMod r)) ^ (d ^ j) = 1 at hlow
    rw [oj.neg_pow] at hlow
    have hbase : r ∣ q ^ (d ^ j) + 1 := (ZMod.natCast_eq_zero_iff ..).mp (by
      push_cast
      linear_combination -hlow)
    have hrd : r ∣ d := Nat.dvd_of_mod_eq_zero (by
      rw [← residue.of_dvd hbase, Nat.mod_eq_zero_of_dvd hdiv])
    exact (Nat.prime_dvd_prime_iff_eq hr hd).mp hrd
  · right
    have ho : orderOf x = d ^ (j+1) := orderOf_eq_prime_pow hlow htop
    have hx : x ≠ 0 := by
      intro hz
      rw [hz, zero_pow (pow_ne_zero _ hd.ne_zero)] at htop
      exact zero_ne_one htop
    exact ⟨ho, ho ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (q_ne_two mem_S_of)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

-- Every prime-power layer of the exponent produces an exceptional or an exact-order witness.
theorem prime_power_source {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha : padicValNat 2 n % 2 = 0) (hq : q ∈ n.primeFactors)
    (hq3 : q % 3 = 2) (he : n.factorization q % 2 = 1)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    {d j : ℕ} (hd : d.Prime) (hd3 : d % 3 = 2)
    (hpow : d ^ (j+1) ∣ n.factorization q) :
    ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧
      (r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j+1) ∧ d ^ (j+1) ∣ r-1)) := by
  obtain ⟨t, ht⟩ := hpow
  have heodd : Odd (d ^ (j+1) * t) := ht ▸ Nat.odd_iff.mpr he
  obtain ⟨olevel, ot⟩ := Nat.odd_mul.mp heodd
  have od : Odd d := (Nat.odd_mul.mp (pow_succ d j ▸ olevel)).2
  have oj : Odd (d ^ j) := od.pow
  have hqp := Nat.prime_of_mem_primeFactors hq
  have oq : Odd q := hqp.eq_two_or_odd'.resolve_left (q_ne_two ha he)
  have hj3 : 3 ∣ q ^ (d ^ j) + 1 := (by omega : 3 ∣ q + 1).trans
    (by simpa using oj.nat_add_dvd_pow_add_pow q 1)
  have hj2 : 2 ∣ q ^ (d ^ j) + 1 := (by
    have := Nat.odd_iff.mp (oq.pow (n := d ^ j))
    omega)
  obtain ⟨Q, eqQ, modQ⟩ := exists_quot_mod (z := q ^ (d ^ j)) od
  change Nat.ModEq (q ^ (d ^ j) + 1) Q d at modQ
  have hQ3 := modQ.of_dvd hj3
  change Q % 3 = d % 3 at hQ3
  obtain ⟨r, hr, hrQ, hr3⟩ := exists_prime_mod3 Q (hQ3.trans hd3)
  have hQ2 := modQ.of_dvd hj2
  change Q % 2 = d % 2 at hQ2
  have hodd := Nat.odd_iff.mp od
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hdiv : r ∣ 1 + q ^ (d ^ (j+1)) := by
    rw [pow_succ d j, pow_mul, eqQ]
    exact dvd_mul_of_dvd_right hrQ _
  have hne : r ≠ q := by
    rintro rfl
    have hp : r ∣ r ^ (d ^ (j+1)) := dvd_pow_self r (pow_ne_zero _ hd.ne_zero)
    have : r ∣ 1 := (Nat.dvd_add_left hp).mp hdiv
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  have hall : r ∣ 1 + q ^ n.factorization q := by
    rw [ht, pow_mul]
    exact hdiv.trans (by simpa [Nat.add_comm] using ot.nat_add_dvd_pow_add_pow (q ^ (d ^ (j+1))) 1)
  have hrn := dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hn hq hall)
  exact ⟨r, mem_S_of hn hS hu hr hr2 hr3 hne hrn, hne, hr3,
    layer_order hd hr od eqQ modQ hrQ⟩

-- In the two-prime family, a partner one larger than a power of two leaves
-- only one possible prime divisor of the exponent in the class 2 modulo 3.
theorem fermat_partner {q r d j b : ℕ} (hd : d.Prime) (od : Odd d)
    (hf : r - 1 = 2 ^ b)
    (hw : r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j+1) ∧ d ^ (j+1) ∣ r-1)) :
    d = r := by
  rcases hw with h | ⟨_, h⟩
  · exact h.symm
  · have hdp : d ∣ d ^ (j+1) := dvd_pow_self d (by omega)
    rw [hf] at h
    have hd2 := hd.dvd_of_dvd_pow (hdp.trans h)
    have heq := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp hd2
    rw [heq] at od
    have hodd := Nat.odd_iff.mp od
    omega
-- Two concrete residue classes force a third repeated odd prime if 5 divides e(q).
theorem five_forces_three {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha : padicValNat 2 n % 2 = 0) (hq : q ∈ n.primeFactors)
    (hq3 : q % 3 = 2) (he : n.factorization q % 2 = 1) (hq9 : q % 9 ≠ 8)
    (he5 : 5 ≤ n.factorization q) (hdiv : 5 ∣ n.factorization q)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    (h17 : padicValNat 2 n % 8 = 4 → 17 ∈ S)
    (h65537 : padicValNat 2 n % 32 = 16 → 65537 ∈ S)
    (haF : padicValNat 2 n % 8 = 4 ∨ padicValNat 2 n % 32 = 16) : 3 ≤ S.card := by
  have hqS : q ∈ S := (hs q).2 ⟨Nat.prime_of_mem_primeFactors hq, q_ne_two ha he,
    ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩
  obtain ⟨r, hr, hrq, _, hw⟩ := prime_power_source hn hs ha hq hq3 he hu
    (d := 5) (j := 0) (by decide) (by decide) (by simpa using hdiv)
  by_contra small
  have hsmall : (S.erase q).card ≤ 1 := by rw [Finset.card_erase_of_mem hqS]; omega
  have ruled {F b : ℕ} (hF : F ∈ S) (hFq : F ≠ q) (hneq : 5 ≠ F) (hf : F - 1 = 2 ^ b) : False := by
    have hrF := Finset.card_le_one_iff.mp hsmall (Finset.mem_erase.mpr ⟨hrq, hr⟩)
        (Finset.mem_erase.mpr ⟨hFq, hF⟩)
    subst F
    exact hneq (fermat_partner (q := q) (j := 0) (by decide) ⟨2, by decide⟩ hf hw)
  rcases haF with h | h
  · exact ruled (h17 h) (by omega) (by decide) (b := 4) (by decide)
  · exact ruled (h65537 h) (by omega) (by decide) (b := 16) (by decide)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  rintro n hn S hs hsize hbad h3 ha ⟨q, hq, hq3, he, hq9, he3, h5, hx, hy, hu, hc, hf, h17, h65537, hpar⟩ hsrc
  have witnesses := @prime_power_source n q S hn hs ha hq hq3 he hu
  by_cases htwo : S.card = 2
  · have hqS : q ∈ S := (hs q).2 ⟨Nat.prime_of_mem_primeFactors hq, q_ne_two ha he,
        ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩
    have hsmall : (S.erase q).card ≤ 1 := by rw [Finset.card_erase_of_mem hqS, htwo]
    apply (hA n hn S hs htwo hbad h3 ha ?_ hsrc).trans (le_max_left A B)
    refine ⟨q, hq, hq3, he, hq9, he3, h5, hx, hy, hu, hc, hf, h17, h65537, hpar, ?_⟩
    intro r hr hne d j hd hd3 hp
    obtain ⟨s, hsm, hsq, _, hw⟩ := witnesses hd hd3 hp
    have hsr := Finset.card_le_one_iff.mp hsmall (Finset.mem_erase.mpr ⟨hsq, hsm⟩)
        (Finset.mem_erase.mpr ⟨hne, hr⟩)
    exact hsr ▸ hw
  · apply (hB n hn S hs (by omega) hbad h3 ha ?_ hsrc).trans (le_max_right A B)
    exact ⟨q, hq, hq3, he, hq9, he3, h5, hx, hy, hu, hc, hf, h17, h65537, hpar,
      fun d j hd hd3 hp => witnesses hd hd3 hp⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3

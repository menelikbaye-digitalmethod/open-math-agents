import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-!
Bound the depth of a fresh prime in the Fermat-supported seed tower, separately for
prime components of exponent one and components of higher exponent. The reduction
proves that every tower level past the first supplies a fresh prime, using LTE, and
that the level forces a divisor of the prime minus one.

The consecutive-seed valuation and order arguments generalize the ones in the
3-free 17 branch, reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

private theorem seed_dvd_next {x p : ℕ} (hp : Odd p) (j : ℕ) :
    x ^ (p ^ j) + 1 ∣ x ^ (p ^ (j + 1)) + 1 := by
  rw [pow_succ p j, pow_mul]
  simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow (x ^ p ^ j) 1

private theorem quotient_valuation {p q y d : ℕ} (hp : Odd p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqy : q ∣ y + 1)
    (hd : y ^ p + 1 = (y + 1) * d) (hd0 : d ≠ 0) :
    padicValNat q d = padicValNat q p := by
  let : Fact q.Prime := ⟨hq⟩
  have hnot : ¬ q ∣ y := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr (show q ∣ y + 1 from hqy))
  have h := padicValNat.pow_add_pow (x := y) (y := 1)
    (hq.odd_of_ne_two hq2) hqy hnot hp
  rw [one_pow, hd, padicValNat.mul (Nat.succ_ne_zero _) hd0] at h
  exact Nat.add_left_cancel h

private theorem fresh_prime_order {x p j q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hnew : q ∣ x ^ (p ^ (j + 1)) + 1)
    (hold : ¬ q ∣ x ^ (p ^ j) + 1) : p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hpodd := hp.odd_of_ne_two hp2
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hnew
  have hb : ¬ (((x ^ (p ^ j) + 1) : ℕ) : ZMod q) = 0 :=
    fun h => hold ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hf hb
  have hF : (-(x : ZMod q)) ^ p ^ (j + 1) = 1 := by
    rw [(hpodd.pow).neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hf)
  have hB : ¬ (-(x : ZMod q)) ^ p ^ j = 1 := by
    rw [(hpodd.pow).neg_pow]
    intro h
    exact hb (by rw [neg_eq_iff_eq_neg.mp h, neg_add_cancel])
  have hnz : -(x : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at hF
    exact zero_ne_one hF
  have ho : orderOf (-(x : ZMod q)) = p ^ (j + 1) := orderOf_eq_prime_pow hB hF
  simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz

private theorem fresh_seed_prime {x p j : ℕ} (hx : 2 ≤ x) (hxe : Even x)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpx : p ∣ x + 1) (hj : 0 < j) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ x ^ (p ^ (j + 1)) + 1 ∧
      (¬ q ∣ x ^ (p ^ j) + 1) ∧ p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpodd := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hseed : ∀ i : ℕ, p ∣ x ^ (p ^ i) + 1 := by
    intro i
    induction i with
    | zero => simpa using hpx
    | succ i ih => exact ih.trans (seed_dvd_next hpodd i)
  let y := x ^ (p ^ j)
  obtain ⟨d, hd⟩ := seed_dvd_next (x := x) hpodd j
  rw [pow_succ p j, pow_mul] at hd
  change y ^ p + 1 = (y + 1) * d at hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hpy : p < y := by
    calc
      p < 2 ^ p := p.lt_two_pow_self
      _ ≤ 2 ^ (p ^ j) := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by omega) p)
      _ ≤ y := Nat.pow_le_pow_left hx _
  have hlarge : p < d := by
    by_contra! h
    have hprod := Nat.mul_le_mul_left (y + 1) (h.trans hpy.le)
    rw [← hd] at hprod
    have hcube := Nat.pow_le_pow_right (by omega : 0 < y) hp3
    have hquad := Nat.mul_le_mul_left (y ^ 2) (show 3 ≤ y by omega)
    nlinarith
  have hpval := quotient_valuation hpodd hp hp2 (hseed j) hd hd0
  rw [padicValNat_self] at hpval
  obtain ⟨m, hm⟩ := (dvd_iff_padicValNat_ne_zero hd0).mpr (by omega : padicValNat p d ≠ 0)
  have hm1 : m ≠ 1 := by rintro rfl; simp at hm; omega
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
  have hqd : q ∣ d := hm ▸ dvd_mul_of_dvd_right hqm p
  have hqp : q ≠ p := by
    intro he
    subst q
    have hsquare : p ^ 2 ∣ d := by rw [hm, pow_two]; exact Nat.mul_dvd_mul_left p hqm
    have := (padicValNat_dvd_iff_le hd0).mp hsquare
    omega
  have hnew : q ∣ x ^ (p ^ (j + 1)) + 1 := by
    rw [pow_succ p j, pow_mul, hd]
    exact dvd_mul_of_dvd_right hqd _
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact ((hxe.pow_of_ne_zero (pow_ne_zero _ hp.ne_zero)).add_one).not_two_dvd_nat hnew
  have hold : ¬ q ∣ x ^ (p ^ j) + 1 := by
    intro h
    let : Fact q.Prime := ⟨hq⟩
    have hv := quotient_valuation hpodd hq hq2 h hd hd0
    have hqval := (dvd_iff_padicValNat_ne_zero hd0).mp hqd
    have hqp' := (dvd_iff_padicValNat_ne_zero hp.ne_zero).mpr (hv ▸ hqval)
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')
  exact ⟨q, hq, hq2, hnew, hold, fresh_prime_order hp hp2 hq hnew hold⟩

/-- Bound the depths witnessed by a prime of exponent one. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    let a := n.factorization 2
    let x := 2 ^ (2 ^ a.factorization 2)
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a → p ∣ x + 1 →
    ∀ j q : ℕ, 0 < j → p ^ (j + 1) ∣ ordCompl[2] a → q ∈ S →
      q ∣ x ^ (p ^ (j + 1)) + 1 → (¬ q ∣ x ^ (p ^ j) + 1) →
      p ^ (j + 1) ∣ q - 1 → j + 1 ≤ B

/-- Bound the depths witnessed by a prime of higher exponent. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    let a := n.factorization 2
    let x := 2 ^ (2 ^ a.factorization 2)
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a → p ∣ x + 1 →
    ∀ j q : ℕ, 0 < j → p ^ (j + 1) ∣ ordCompl[2] a → q ∈ R →
      q ∣ x ^ (p ^ (j + 1)) + 1 → (¬ q ∣ x ^ (p ^ j) + 1) →
      p ^ (j + 1) ∣ q - 1 → j + 1 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro hS hR p hp
  obtain ⟨BS, hBS⟩ := hS p hp
  obtain ⟨BR, hBR⟩ := hR p hp
  refine ⟨max 1 (max BS BR), ?_⟩
  intro n hn S R a hSc hRn ha hu hf
  let u := ordCompl[2] a
  let x := 2 ^ (2 ^ a.factorization 2)
  let k := u.factorization p
  change k ≤ max 1 (max BS BR)
  by_cases hk : k ≤ 1
  · exact hk.trans (le_max_left _ _)
  let j := k - 1
  have hj : 0 < j := by dsimp [j]; omega
  have hjk : j + 1 = k := by dsimp [j]; omega
  have hxe : Even x := even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))
  have hx : 2 ≤ x := Nat.le_self_pow (pow_ne_zero _ (by decide)) 2
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hxe.add_one.not_two_dvd_nat hf
  have hdu : p ^ (j + 1) ∣ u := hjk.symm ▸ Nat.ordProj_dvd u p
  obtain ⟨q, hq, hq2, hnew, hold, hord⟩ := fresh_seed_prime hx hxe hp hp2 hf hj
  have hseed : x ^ (p ^ (j + 1)) + 1 ∣ 2 ^ a + 1 := by
    obtain ⟨m, hm⟩ := hdu
    have huodd : Odd u := Nat.not_even_iff_odd.mp
      (fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0) (even_iff_two_dvd.mp h))
    have hmodd : Odd m := huodd.of_dvd_nat (hm ▸ dvd_mul_left _ _)
    have hae := Nat.ordProj_mul_ordCompl_eq_self a 2
    change 2 ^ a.factorization 2 * u = a at hae
    rw [← hae, hm, ← mul_assoc, pow_mul, pow_mul]
    simpa only [x, one_pow] using hmodd.nat_add_dvd_pow_add_pow (x ^ (p ^ (j + 1))) 1
  have hqn : q ∣ n := hnew.trans (hseed.trans
    (OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1.seed_divides hn (by omega)))
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hb : j + 1 ≤ max BS BR := by
    by_cases hqexp : n.factorization q = 1
    · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hmem, hq2, hqexp⟩
      exact (hBS n hn hSc hRn ha hu hf j q hj hdu hqS hnew hold hord).trans (le_max_left _ _)
    · have hqR : q ∈ R := Finset.mem_filter.mpr ⟨hmem, hq2, hqexp⟩
      exact (hBR n hn hSc hRn ha hu hf j q hj hdu hqR hnew hold hord).trans (le_max_right _ _)
  exact (hjk ▸ hb).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

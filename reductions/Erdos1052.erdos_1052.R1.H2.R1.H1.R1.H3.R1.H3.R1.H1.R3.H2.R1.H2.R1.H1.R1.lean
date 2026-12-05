import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Multiplicity

/-!
The companion prime r divides the odd exponent e of p. Removing one r from
e preserves the divisibility of p^(e/r)+1 by r, by the order condition.
For each r^j dividing e, lifting gives at least j+1 copies of r from p alone.
At exponent two these exhaust r in the entire balance product. In the
higher case the two distinct prime-power components r^4 and p^r divide n.
-/

-- Credit: @PiggeryStudio
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1_H1_R1

open scoped Nat

private theorem orderLiftPrimePower {p r s e j : ℕ}
    (hr : r.Prime) (hrOdd : Odd r) (he : Odd e)
    (hse : s ∣ e) (hre : r ^ j ∣ e)
    (hord : orderOf (-(p : ZMod r)) = ordCompl[r] s) :
    r^(j+1) ∣ p^e+1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact he.pos.ne' (by simpa using hse)
  have heq := Nat.div_mul_cancel hre
  have ho : orderOf (-(p : ZMod r)) ∣ e / r ^ j := by
    rw [hord]
    apply ((Nat.coprime_ordCompl hr hs).symm.pow_right j).dvd_of_dvd_mul_left
    rw [Nat.mul_comm, heq]
    exact (Nat.ordCompl_dvd s r).trans hse
  have hodd : Odd (e / r ^ j) := (Nat.odd_mul.mp (heq.symm ▸ he)).1
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ho
  rw [hodd.neg_pow] at hpow
  have hd : r ∣ p^(e/r^j)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ← hpow]
    simp
  have hnot : ¬r ∣ p^(e/r^j) := by
    intro hh
    exact hr.not_dvd_one ((Nat.dvd_add_right hh).mp hd)
  have hval := padicValNat.pow_add_pow hrOdd hd hnot (hrOdd.pow (n := j))
  rw [one_pow, ← pow_mul, heq] at hval
  have hmin : 1 ≤ padicValNat r (p^(e/r^j)+1) :=
    one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) hd
  have hbase : j ≤ padicValNat r (r^j) :=
    (Nat.pow_dvd_iff_le_padicValNat hr.ne_one (pow_ne_zero _ hr.ne_zero)).mp dvd_rfl
  apply (Nat.pow_dvd_iff_le_padicValNat hr.ne_one (Nat.succ_ne_zero _)).mpr
  change j + 1 ≤ padicValNat r (p^e+1)
  omega

namespace EventSupply

theorem unique_supply {n p r : ℕ} (hn : 0 < n) (hr : r.Prime) (ho : Odd r)
    (hp : p ∈ n.primeFactors)
    (hbal : ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) = 2 * n)
    (hsq : r^2 ∣ 1 + p ^ n.factorization p) (he : n.factorization r = 2) :
    (∀ x ∈ n.primeFactors, x ≠ p → ¬ r ∣ 1 + x ^ n.factorization x) ∧
      ¬ r^3 ∣ 1 + p ^ n.factorization p := by
  have limit : ¬ r^3 ∣ 2 * n := by
    intro h
    have hcop : (r^3).Coprime 2 := ho.coprime_two_right.pow_left 3
    have hle := (hr.pow_dvd_iff_le_factorization hn.ne').mp (hcop.dvd_of_dvd_mul_left h)
    omega
  constructor
  · intro x hx hne hxr
    have sub : ({p,x} : Finset ℕ) ⊆ n.primeFactors := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hp
      · exact hx
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) sub
    rw [hbal] at both
    have hdiv : (1 + p ^ n.factorization p) * (1 + x ^ n.factorization x) ∣ 2 * n := by
      simpa [Ne.symm hne] using both
    apply limit
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hsq hxr).trans hdiv
  · intro hc
    apply limit
    rw [← hbal]
    exact hc.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)

end EventSupply

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (r ∣ s ∧ orderOf (-(p : ZMod r)) = ordCompl[r] s ∧ ordCompl[r] s ∣ r-1 ∧ (∀ l ∈ s.primeFactors, l ≤ r) ∧ n.factorization r = 2 ∧ ¬r^2 ∣ n.factorization p ∧ r^2 ∣ 1+p^n.factorization p ∧ ¬r^3 ∣ 1+p^n.factorization p ∧ (∀ x ∈ n.primeFactors, x ≠ p → ¬r ∣ 1+x^n.factorization x))))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (r ∣ s ∧ orderOf (-(p : ZMod r)) = ordCompl[r] s ∧ ordCompl[r] s ∣ r-1 ∧ (∀ l ∈ s.primeFactors, l ≤ r) ∧ r^4*p^r ∣ n ∧ r^((n.factorization p).factorization r + 1) ∣ 1+p^n.factorization p)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard hsize hthree ha hw hall
  obtain ⟨q,hq,hq3,hq9,hqE,hu,hc,hcAll,h17,h65,hpar,p,hp,hpq,hqp,hpe,hp3,
    hqpE,hpS,hqp1,haux,hs2,hse,hsq,r,hrS,hrp,hrq,hr3,hreven,hrdiv,
    hrs,hord,hcomp,hmax⟩ := hw
  have hr := ((hS r).mp hrS).1
  have hrOdd := hr.odd_of_ne_two ((hS r).mp hrS).2.1
  have heOdd : Odd (n.factorization p) := Nat.odd_iff.mpr hpe
  have hlift : r^2 ∣ 1+p^n.factorization p := by
    rw [add_comm]
    simpa only [one_add_one_eq_two] using
      (orderLiftPrimePower (j:=1) hr hrOdd heOdd hse (by simpa using hrs.trans hse) hord)
  have lift (j : ℕ) (h : r^j ∣ n.factorization p) : r^(j+1) ∣ 1+p^n.factorization p := by
    simpa only [Nat.add_comm (p^n.factorization p) 1] using
      orderLiftPrimePower hr hrOdd heOdd hse h hord
  by_cases he : n.factorization r = 2
  · have hh := EventSupply.unique_supply hn.2 hr hrOdd hp
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn) hlift he
    apply le_trans (hA n hn S hS hcard hsize hthree ha ?_ hall) (le_max_left _ _)
    exact ⟨q,hq,hq3,hq9,hqE,hu,hc,hcAll,h17,h65,hpar,p,hp,hpq,hqp,hpe,hp3,
      hqpE,hpS,hqp1,haux,hs2,hse,hsq,r,hrS,hrp,hrq,hr3,hreven,hrdiv,
      hrs,hord,hcomp,hmax,he,(fun h => hh.2 (lift 2 h)),hlift,hh.2,hh.1⟩
  · have h2le := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS r).mp hrS).2.2
    obtain ⟨k,hk⟩ := hreven
    have hr4 : r^4 ∣ n := (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hre : r ∣ n.factorization p := hrs.trans hse
    have hpr : p^r ∣ n := (hpp.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (Nat.le_of_dvd heOdd.pos hre)
    have hcop : r.Coprime p := (Nat.coprime_primes hr hpp).mpr hrp
    have hboth : r^4*p^r ∣ n := ((hcop.pow_left 4).pow_right r).mul_dvd_of_dvd_of_dvd hr4 hpr
    apply le_trans (hB n hn S hS hcard hsize hthree ha ?_ hall) (le_max_right _ _)
    exact ⟨q,hq,hq3,hq9,hqE,hu,hc,hcAll,h17,h65,hpar,p,hp,hpq,hqp,hpe,hp3,
      hqpE,hpS,hqp1,haux,hs2,hse,hsq,r,hrS,hrp,hrq,hr3,⟨k,hk⟩,hrdiv,
      hrs,hord,hcomp,hmax,hboth,lift _ (Nat.ordProj_dvd _ _)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1_H1_R1

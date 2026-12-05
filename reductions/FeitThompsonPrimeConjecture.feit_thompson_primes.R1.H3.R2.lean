import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1
import Mathlib

/-!
# Feit–Thompson H3 at the prime and prime-power levels

Write N = (q^p-1)/(q-1), M = (p^q-1)/(p-1).
Stephens, On the Feit-Thompson Conjecture, Mathematics of Computation 25
(1971), 625 (doi:10.1090/S0025-5718-1971-0297686-1), gives the common-prime
order obstruction. The equivalences below also recover the full prime-power
test at a common Fermat exponent. Their proofs use lifting the exponent and
unique factorization. Credit: @speech115.
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2

/-- For a squarefree N, find one failed order test. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → q % p ≠ 1 → ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    Squarefree ((q^p-1)/(q-1)) →
    ∃ r : ℕ, r.Prime ∧ r ∣ (q^p-1)/(q-1) ∧ orderOf (p : ZMod r) ≠ q

/-- When N has repeated factors and all order tests pass, find a repeated
factor at which the Fermat valuation is larger for q than for p. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → q % p ≠ 1 → ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    ¬ Squarefree ((q^p-1)/(q-1)) →
    (∀ r : ℕ, r.Prime → r ∣ (q^p-1)/(q-1) → orderOf (p : ZMod r) = q) →
    ∃ r : ℕ, r.Prime ∧ r^2 ∣ (q^p-1)/(q-1) ∧
      padicValNat r (p^(r-1)-1) < padicValNat r (q^(r-1)-1)

section
open Finset


private lemma quotient_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    0 < (b^n-1)/(b-1) := by
  rw [← Nat.geomSum_eq hb]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simpa, by simp⟩

private lemma order_from_div {b n r : ℕ} (hb : 2 ≤ b) (hn : n.Prime) (hr : r.Prime)
    (hne : r ≠ n) (hd : r ∣ (b^n-1)/(b-1)) : orderOf (b : ZMod r) = n := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact n.Prime := ⟨hn⟩
  rw [← Nat.geomSum_eq hb] at hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  apply orderOf_eq_prime
  · have hg := geom_sum_mul (b : ZMod r) n
    rw [hz,zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  · intro h
    have h0 : (n : ZMod r) = 0 := by simpa [h] using hz
    exact hne ((Nat.prime_dvd_prime_iff_eq hr hn).mp ((ZMod.natCast_eq_zero_iff _ _).mp h0))

private lemma div_from_order {b n r : ℕ} (hb : 2 ≤ b) (hn : n.Prime) (hr : r.Prime)
    (h : orderOf (b : ZMod r) = n) : r ∣ (b^n-1)/(b-1) := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact n.Prime := ⟨hn⟩
  obtain ⟨hpow,hne⟩ := orderOf_eq_prime_iff.mp h
  rw [← Nat.geomSum_eq hb, ← ZMod.natCast_eq_zero_iff]
  push_cast
  have hg := geom_sum_mul (b : ZMod r) n
  rw [hpow,sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)

/-- At a prime of order n the valuation can be read at exponent r-1.
The extra multiplier (r-1)/n is coprime to r, so LTE adds zero. -/
theorem valuation {b n r : ℕ} (hb : 2 ≤ b) (hn : n.Prime) (hr : r.Prime)
    (ho : Odd r) (h : orderOf (b : ZMod r) = n) :
    padicValNat r ((b^n-1)/(b-1)) = padicValNat r (b^(r-1)-1) := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact n.Prime := ⟨hn⟩
  obtain ⟨hpow,hne⟩ := orderOf_eq_prime_iff.mp h
  have hb0 : (b : ZMod r) ≠ 0 := by intro he; simp [he,hn.ne_zero] at hpow
  have hn0 : 1 < b^n := one_lt_pow' (by omega) hn.ne_zero
  have hdn : r ∣ b^n-1 := by
    apply (Nat.modEq_iff_dvd' (by omega)).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using hpow.symm
  have hbn : ¬ r ∣ b-1 := by
    intro hd
    have ee := (Nat.modEq_iff_dvd' (show 1 ≤ b by omega)).mpr hd
    exact hne (by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ee.symm)
  have hprod : ((b^n-1)/(b-1))*(b-1) = b^n-1 := by
    rw [← Nat.geomSum_eq hb]; exact geom_sum_mul_of_one_le (by omega) _
  have hval := padicValNat.mul (p := r) (quotient_pos hb hn.pos).ne' (by omega : b-1 ≠ 0)
  rw [hprod, padicValNat.eq_zero_of_not_dvd hbn, Nat.add_zero] at hval
  obtain ⟨t,ht⟩ : n ∣ r-1 := h ▸ ZMod.orderOf_dvd_card_sub_one hb0
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; have := hr.two_le; omega
  have hrt : ¬ r ∣ t := fun he =>
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hr.one_lt) (Nat.sub_lt hr.pos (by decide)))
      (show r ∣ r-1 by rw [ht]; exact dvd_mul_of_dvd_right he n)
  have hnb : ¬ r ∣ b^n := by
    intro he
    exact hb0 ((hr.dvd_of_dvd_pow he) |> (ZMod.natCast_eq_zero_iff _ _).mpr)
  have hlte := padicValNat.pow_sub_pow ho hn0 hdn hnb ht0
  rw [one_pow, padicValNat.eq_zero_of_not_dvd hrt, Nat.add_zero, ← pow_mul, ← ht] at hlte
  exact hval.symm.trans hlte.symm

private lemma left_order {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hmod : q % p ≠ 1) (hd : r ∣ (q^p-1)/(q-1)) :
    orderOf (q : ZMod r) = p := by
  apply order_from_div hq.two_le hp hr _ hd
  rintro rfl
  let : Fact r.Prime := ⟨hr⟩
  rw [← Nat.geomSum_eq hq.two_le] at hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hg := geom_sum_mul (q : ZMod r) r
  rw [hz,zero_mul,ZMod.pow_card] at hg
  have ee : q ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using (sub_eq_zero.mp hg.symm))
  change q % r = 1 % r at ee
  exact hmod (ee.trans (Nat.mod_eq_of_lt hr.one_lt))

private lemma factor_facts {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hmod : q % p ≠ 1) (hd : r ∣ (q^p-1)/(q-1)) : Odd r ∧ r ≠ q := by
  have ho := left_order hp hq hr hmod hd
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  have ⟨hw,_⟩ := orderOf_eq_prime_iff.mp ho
  have hn : (q : ZMod r) ≠ 0 := by intro he; simp [he,hp.ne_zero] at hw
  have hdvd := ZMod.orderOf_dvd_card_sub_one hn
  rw [ho] at hdvd
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hdvd
  have hbig := hp.two_le
  refine ⟨hr.odd_of_ne_two (by omega),?_⟩
  rintro rfl
  exact hn (by simp)

/-- A factor-by-factor characterization of full divisibility, including
prime powers. The Fermat exponents on both sides are r-1. -/
theorem criterion {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hmod : q % p ≠ 1) :
    (q^p-1)/(q-1) ∣ (p^q-1)/(p-1) ↔
    ∀ r : ℕ, r.Prime → r ∣ (q^p-1)/(q-1) →
      orderOf (p : ZMod r) = q ∧
      padicValNat r (q^(r-1)-1) ≤ padicValNat r (p^(r-1)-1) := by
  let N := (q^p-1)/(q-1)
  let M := (p^q-1)/(p-1)
  have hN : N ≠ 0 := (quotient_pos hq.two_le hp.pos).ne'
  have hM : M ≠ 0 := (quotient_pos hp.two_le hq.pos).ne'
  constructor
  · intro h r hr hd
    obtain ⟨odd,diff⟩ := factor_facts hp hq hr hmod hd
    have ordp := order_from_div hp.two_le hq hr diff (hd.trans h)
    have ordq := left_order hp hq hr hmod hd
    refine ⟨ordp,?_⟩
    rw [← valuation hq.two_le hp hr odd ordq, ← valuation hp.two_le hq hr odd ordp]
    simpa only [Nat.factorization_def _ hr] using
      (show N.factorization r ≤ M.factorization r from (Nat.factorization_le_iff_dvd hN hM).mpr h r)
  · intro h
    apply (Nat.factorization_le_iff_dvd hN hM).mp
    intro r
    by_cases hr : r.Prime
    · by_cases hd : r ∣ N
      · obtain ⟨ordp,hle⟩ := h r hr hd
        have odd := (factor_facts hp hq hr hmod hd).1
        have ordq := left_order hp hq hr hmod hd
        simpa only [N,M,Nat.factorization_def _ hr, valuation hq.two_le hp hr odd ordq,
          valuation hp.two_le hq hr odd ordp] using hle
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
      exact Nat.zero_le _

/-- On a squarefree left-hand side the tests modulo primes suffice. -/
theorem squarefree_criterion {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hmod : q % p ≠ 1)
    (hs : Squarefree ((q^p-1)/(q-1))) :
    (q^p-1)/(q-1) ∣ (p^q-1)/(p-1) ↔
      ∀ r : ℕ, r.Prime → r ∣ (q^p-1)/(q-1) → orderOf (p : ZMod r) = q := by
  constructor
  · exact fun h r hr hd => ((criterion hp hq hmod).mp h r hr hd).1
  · intro h
    apply (Nat.factorization_le_iff_dvd (quotient_pos hq.two_le hp.pos).ne'
      (quotient_pos hp.two_le hq.pos).ne').mp
    intro r
    by_cases hr : r.Prime
    · by_cases hd : r ∣ (q^p-1)/(q-1)
      · have hm := div_from_order hp.two_le hq hr (h r hr hd)
        exact (hs.natFactorization_le_one r).trans
          (hr.factorization_pos_of_dvd (quotient_pos hp.two_le hq.pos).ne' hm)
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

/-- Once all order tests pass, failure of division is equivalent to a
strict gap at a repeated prime divisor. In particular the q-base must
satisfy the Wieferich congruence modulo r squared at that prime. -/
theorem higher_obstruction {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hmod : q % p ≠ 1)
    (orders : ∀ r : ℕ, r.Prime → r ∣ (q^p-1)/(q-1) → orderOf (p : ZMod r) = q) :
    (¬ (q^p-1)/(q-1) ∣ (p^q-1)/(p-1)) ↔
    ∃ r : ℕ, r.Prime ∧ r^2 ∣ (q^p-1)/(q-1) ∧
      padicValNat r (p^(r-1)-1) < padicValNat r (q^(r-1)-1) := by
  constructor
  · intro hf
    obtain ⟨r,hr,hd,hgap⟩ : ∃ r : ℕ, r.Prime ∧ r ∣ (q^p-1)/(q-1) ∧
        padicValNat r (p^(r-1)-1) < padicValNat r (q^(r-1)-1) := by
      by_contra! hn
      exact hf ((criterion hp hq hmod).mpr fun r hr hd => ⟨orders r hr hd,hn r hr hd⟩)
    have odd := (factor_facts hp hq hr hmod hd).1
    have op := orders r hr hd
    have oq := left_order hp hq hr hmod hd
    have hM := hr.factorization_pos_of_dvd (quotient_pos hp.two_le hq.pos).ne'
      (div_from_order hp.two_le hq hr op)
    rw [Nat.factorization_def _ hr,valuation hp.two_le hq hr odd op] at hM
    refine ⟨r,hr,(hr.pow_dvd_iff_le_factorization (quotient_pos hq.two_le hp.pos).ne').mpr ?_,hgap⟩
    rw [Nat.factorization_def _ hr,valuation hq.two_le hp hr odd oq]
    omega
  · rintro ⟨r,hr,hsq,hlt⟩ h
    have hd := (dvd_pow_self r (by decide : (2 : ℕ) ≠ 0)).trans hsq
    exact hlt.not_ge (((criterion hp hq hmod).mp h r hr hd).2)

end

theorem main : H1 → H2 → OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1.H3 := by
  intro h1 h2 p q hp hq hpq hmod hclass
  by_cases hs : Squarefree ((q^p-1)/(q-1))
  · obtain ⟨r,hr,hd,hne⟩ := h1 p q hp hq hpq hmod hclass hs
    exact fun hh => hne ((squarefree_criterion hp hq hmod hs).mp hh r hr hd)
  · intro hh
    have orders := fun r hr hd => ((criterion hp hq hmod).mp hh r hr hd).1
    exact (higher_obstruction hp hq hmod orders).mpr (h2 p q hp hq hpq hmod hclass hs orders) hh

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2

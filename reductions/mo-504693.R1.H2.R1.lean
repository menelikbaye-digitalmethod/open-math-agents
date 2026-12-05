import OMAReductions.R_mo_504693_R1
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Consecutive even noncototients and odd parts
Start with the explicit run of ten at 3340304. Given a previously witnessed
block, count starts for a block one term longer that avoid every odd core
arising from two distinct odd prime factors. The number of starts lost to prime powers up to
`N` is bounded by the length times `(√N+1)(log₂ N+1)²`.
This gives a sufficient counting condition for arbitrarily long gaps.

Source: https://mathoverflow.net/questions/504693/strings-of-noncototients
Credit: @ssseeesss83
-/

namespace OMA.R_mo_504693_R1_H2_R1

/-- Every member of one explicitly specified ten-term run is a noncototient. -/
def H1 : Prop := ∀ i : Fin 10, ∀ n : ℕ, n - n.totient ≠ 3340304 + 2*i.val

/-- Given a block of length L-1 avoiding preimages with composite odd part,
find enough candidate starts of length L to survive all prime-power preimages. -/
def H2 : Prop := by
  classical
  exact ∀ L : ℕ, 10 < L →
    (∃ y : ℕ, ∀ m : ℕ, 2*y+2 ≤ m → m ≤ 2*y+2*(L-1) → Even m →
      ∀ a u : ℕ, Odd u → 1 < u → ¬ u.Prime → 2^(a+1)*u ≤ 2*m →
        2^(a+1)*u - (2^(a+1)*u).totient ≠ m) →
    ∃ X : ℕ,
    let N := 2*(X+L)
    L * ((N.sqrt+1)*(Nat.log 2 N + 1)^2) <
      ((Finset.range (X+1)).filter fun z => ∀ i ∈ Finset.Icc 1 L,
        ∀ u p q : ℕ, Odd u → p.Prime → q.Prime → p ≠ q → p ∣ u → q ∣ u →
        ordCompl[2] (z+i) ≠ u-u.totient/2).card

/-- Remove the power of two from the even preimage. -/
theorem scaled (a u : ℕ) (hu : Odd u) :
    2 ^ (a+1) * u - (2 ^ (a+1) * u).totient =
      2 ^ a * (2*u - u.totient) := by
  have hc : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr hu.not_two_dvd_nat
  rw [Nat.totient_mul (hc.pow_left _), Nat.totient_prime_pow_succ Nat.prime_two]
  simp only [Nat.reduceSub, mul_one, pow_succ, Nat.mul_sub]
  ring_nf

/-- Two distinct odd prime factors make the totient divisible by four. -/
theorem fourDvd {p q u : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpu : p ∣ u) (hqu : q ∣ u) (hu : Odd u) : 4 ∣ u.totient := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have hmul : p*q ∣ u := hc.mul_dvd_of_dvd_of_dvd hpu hqu
  apply dvd_trans _ (Nat.totient_dvd_of_dvd hmul)
  rw [Nat.totient_mul hc]
  have ho {r : ℕ} (hr : r.Prime) (hd : r ∣ u) : 2 < r := by
    have hb := hr.two_le
    by_contra! he
    obtain rfl : r = 2 := by omega
    exact hu.not_two_dvd_nat hd
  exact Nat.mul_dvd_mul (Nat.totient_even (ho hp hpu)).two_dvd
    (Nat.totient_even (ho hq hqu)).two_dvd

/-- The odd part of the output depends only on the odd part of the input. -/
theorem twoFactors {p q u : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpu : p ∣ u) (hqu : q ∣ u) (hu : Odd u) (a : ℕ) :
    Odd (u - u.totient/2) ∧
    2 ^ (a+1)*u - (2 ^ (a+1)*u).totient = 2 ^ (a+1)*(u - u.totient/2) := by
  obtain ⟨j, hj⟩ := fourDvd hp hq hne hpu hqu hu
  have ht := Nat.totient_le u
  constructor
  · rcases hu with ⟨k, hk⟩
    refine ⟨k-j, ?_⟩
    omega
  · rw [scaled _ _ hu, pow_succ]
    have hcore : 2*u-u.totient = 2*(u-u.totient/2) := by omega
    rw [hcore, mul_assoc]

private theorem primePowerValue (a b p : ℕ) (hp : p.Prime) (ho : Odd p) :
    2^(a+1)*p^(b+2) - (2^(a+1)*p^(b+2)).totient =
      2^a*(p^(b+1)*(p+1)) := by
  rw [scaled _ _ ho.pow, Nat.totient_prime_pow_succ hp (b+1)]
  congr 1
  apply Nat.sub_eq_of_eq_add
  rw [pow_succ p (b+1), ← Nat.mul_add]
  have hh : p+1+(p-1)=2*p := by have := hp.pos; omega
  rw [hh]
  ring

theorem main : H1 → H2 → OMA.R_mo_504693_R1.H2 := by
  classical
  intro base tail L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases short : L ≤ 10
    · refine ⟨1670151, ?_⟩
      intro m hm hm' he a u _ _ _ _ hc
      obtain ⟨j,hj⟩ := he
      let i : Fin 10 := ⟨j-1670152, by omega⟩
      have hval : 3340304+2*i.val=m := by dsimp [i]; omega
      exact base i _ (hc.trans hval.symm)
    obtain ⟨X,hX⟩ := tail L (by omega) (ih (L-1) (by omega))
    let N := 2*(X+L)
    let good := (Finset.range (X+1)).filter fun z => ∀ i ∈ Finset.Icc 1 L,
      ∀ u p q : ℕ, Odd u → p.Prime → q.Prime → p ≠ q → p ∣ u → q ∣ u →
        ordCompl[2] (z+i) ≠ u-u.totient/2
    let limits := Finset.range (Nat.log 2 N+1)
    let domain := (Finset.Icc 1 L).product
      ((Finset.range (N.sqrt+1)).product (limits.product limits))
    let bad := domain.image fun ij =>
      (2^ij.2.2.2*(ij.2.1^ij.2.2.1*(ij.2.1+1)))/2-ij.1
    have card_le : bad.card ≤ L*((N.sqrt+1)*(Nat.log 2 N+1)^2) := by
      calc
        _ ≤ domain.card := Finset.card_image_le
        _ = _ := by simp [domain, limits, Nat.card_Icc, pow_two]
    change L*((N.sqrt+1)*(Nat.log 2 N+1)^2) < good.card at hX
    obtain ⟨z,hz,hsafe⟩ := Finset.exists_mem_notMem_of_card_lt_card (card_le.trans_lt hX)
    simp only [good, Finset.mem_filter] at hz
    obtain ⟨hzX,havoid⟩ := hz
    have hzle : z ≤ X := by simpa using Finset.mem_range.mp hzX
    refine ⟨z, ?_⟩
    intro m hlo hhi he a u hu hu1 hcomp _ hc
    obtain ⟨j,hj⟩ := he
    let i := j-z
    have hi : i ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr (by dsimp [i]; omega)
    have hm : 2*(z+i)=m := by dsimp [i]; omega
    have hN : m ≤ N := by dsimp [N]; omega
    by_cases mixed : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ u ∧ q ∣ u
    · obtain ⟨p,q,hp,hq,hne,hpu,hqu⟩ := mixed
      obtain ⟨ho,hs⟩ := twoFactors hp hq hne hpu hqu hu a
      have hmul : z+i = 2^a*(u-u.totient/2) := by
        have hh := hm.trans (hc.symm.trans hs)
        rw [pow_succ] at hh
        nlinarith only [hh]
      apply havoid i hi u p q hu hp hq hne hpu hqu
      rw [hmul, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
      exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
        (Or.inr ho.not_two_dvd_nat)
    · let p := u.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpu : p ∣ u := Nat.minFac_dvd u
      have ho : Odd p := hp.odd_of_ne_two (by
        rintro h
        exact hu.not_two_dvd_nat (h ▸ hpu))
      have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p:=p) (by omega : u ≠ 0)
        (fun {q} hq hqu => by
          by_contra hne
          exact mixed ⟨q,p,hq,hp,hne,hqu,hpu⟩)
      obtain ⟨b,hb⟩ : ∃ b : ℕ, u = p^(b+2) := by
        cases hv : u.primeFactorsList.length with
        | zero => simp [hv] at hpow; omega
        | succ j =>
          cases j with
          | zero =>
            have hh : u = p := by simpa [hv] using hpow
            exact (hcomp (hh ▸ hp)).elim
          | succ b => exact ⟨b, by simpa only [hv] using hpow⟩
      have hform : m = 2^a*(p^(b+1)*(p+1)) := by
        rw [hb] at hc
        exact hc.symm.trans (primePowerValue a b p hp ho)
      have ppos := hp.pos
      have hblock : p^(b+1)*(p+1) ≤ m := by
        rw [hform]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      have hp_le : p ≤ p^(b+1) := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      have hsqrt : p ≤ N.sqrt := Nat.le_sqrt.mpr
        ((Nat.mul_le_mul hp_le (Nat.le_succ p)).trans (hblock.trans hN))
      have ha : a ≤ Nat.log 2 N := by
        apply Nat.le_log_of_pow_le (by decide)
        apply le_trans _ hN
        rw [hform]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      have he' : b+1 ≤ Nat.log 2 N := by
        apply Nat.le_log_of_pow_le (by decide)
        calc
          2^(b+1) ≤ p^(b+1) := Nat.pow_le_pow_left hp.two_le _
          _ ≤ p^(b+1)*(p+1) := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ N := hblock.trans hN
      apply hsafe
      apply Finset.mem_image.mpr
      refine ⟨(i,p,b+1,a), ?_, ?_⟩
      · simpa [domain, limits, hi] using
          (show p < N.sqrt+1 ∧ b+1 < Nat.log 2 N+1 ∧ a < Nat.log 2 N+1 by omega)
      · change 2^a*(p^(b+1)*(p+1))/2-i=z
        rw [←hform]
        dsimp [i]
        omega

end OMA.R_mo_504693_R1_H2_R1

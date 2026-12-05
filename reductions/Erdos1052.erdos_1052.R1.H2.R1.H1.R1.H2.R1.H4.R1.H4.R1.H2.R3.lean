import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

-- Credit: @jacklarmer (Codex)
/-!
# Joint divisor counts for a single repeated odd prime

Let a be the exponent of two, and e the even exponent of the unique repeated
odd prime z ≥ 7. For every odd divisor m of a and odd divisor k of e,
the number of divisors of m plus the number of divisors of k is at most a
if z does not divide the two-power component. When z divides it, the
corresponding unweighted bound is a+1. Those inequalities strengthen for
two classes of a. For a twice odd, add two units to the divisor total.
For odd a, add the number of squarefree divisors of a, allowing two
exceptional units when z is 3 modulo 4 and divides the two-power component.
Both uniform upper bounds on a remain open.

Cyclotomic factorization supplies one nontrivial block for each divisor
index. Every block of the z component supplies an odd prime distinct from z.
At most one block of the two component loses such a prime. The product
balance gives distinct simple primes from the other blocks, and each simple
prime contributes a factor of two through its successor. The balance
identity is due to Adam M. Carter in the merged ancestor.

When a is twice odd, the simple prime 5 forces 3, whose successor contributes
two factors of 2 outside the two power components. For odd a, the cyclotomic
blocks indexed by squarefree divisors are 3 modulo 4. Each such block
generally supplies a prime 3 modulo 4 with a successor divisible by four.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

namespace FiveDivisor

open Polynomial

/-- For odd m, the divisors of 2m outside m are precisely twice the divisors of m. -/
private theorem double_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2 * ·) := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  ext k
  constructor
  · intro hk
    rcases Finset.mem_sdiff.mp hk with ⟨hk, hn⟩
    have hkd := (Nat.mem_divisors.mp hk).1
    have he : Even k := by
      by_contra h
      have hc : k.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)
      exact hn (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hkd, hm0⟩)
    obtain ⟨r, hr⟩ := he
    have hr' : k = 2*r := by omega
    rw [hr'] at hkd
    exact Finset.mem_image.mpr ⟨r, Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hkd, hm0⟩, hr'.symm⟩
  · intro hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by omega⟩, ?_⟩
    intro h
    exact hm.not_two_dvd_nat ((dvd_mul_right 2 d).trans (Nat.mem_divisors.mp h).1)

/-- The plus-one factorization indexed by all divisors of an odd exponent. -/
theorem cyclotomic_plus_one_product {m : ℕ} (hm : Odd m) (q : ℕ) (hq : 1 < q) :
    (∏ d ∈ m.divisors, ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs) = q^m+1 := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (d := m) (n := 2*m) (dvd_mul_left _ _) (by omega)
  rw [double_divisors hm, Finset.prod_image (by intro i _ j _ e; change 2*i = 2*j at e; omega)] at h
  apply_fun Polynomial.eval (q : ℤ) at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at h
  rw [mul_comm 2 m, pow_mul, pow_two] at h
  have hq' : (1:ℤ) < q := by exact_mod_cast hq
  have hpos : 0 < (q:ℤ)^m-1 := by
    have := one_lt_pow₀ hq' hm0
    omega
  have eq : (∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (q : ℤ)) = (q:ℤ)^m+1 := by
    apply mul_left_cancel₀ (ne_of_gt hpos)
    linear_combination h
  have habs := congrArg Int.natAbs eq
  rw [← Int.natAbsHom_apply, map_prod] at habs
  simpa only [Int.natAbsHom_apply, ← Nat.cast_one (R := ℤ), ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using habs

/-- Taking the two from the d=1 factor leaves one nontrivial odd block per divisor. -/
theorem odd_blocks {m q : ℕ} (hm : Odd m) (hq : 5 ≤ q) (hq4 : q % 4 = 1) :
    ∃ B : ℕ → ℕ, (∀ d ∈ m.divisors, Odd (B d) ∧ 1 < B d) ∧
      (∏ d ∈ m.divisors, B d) ∣ q^m+1 := by
  let F (d : ℕ) := ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs
  have hF : ∏ d ∈ m.divisors, F d = q^m+1 := cyclotomic_plus_one_product hm q (by omega)
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, (by obtain ⟨k, hk⟩ := hm; omega)⟩
  have hF1 : F 1 = q+1 := by simp only [F, mul_one, cyclotomic_two, eval_add, eval_X, eval_one, ← Nat.cast_add_one, Int.natAbs_natCast]
  let B (d : ℕ) := if d = 1 then (q+1)/2 else F d
  have hstep : 2*(∏ d ∈ m.divisors, B d) = q^m+1 := by
    rw [← hF, ← Finset.mul_prod_erase _ B h1, ← Finset.mul_prod_erase _ F h1, ← mul_assoc]
    congr 1
    · simp only [B, if_true, hF1]
      omega
    · apply Finset.prod_congr rfl
      intro d hd
      simp [B, (Finset.mem_erase.mp hd).1]
  have hpow : q^m % 4 = 1 := by rw [Nat.pow_mod, hq4, one_pow]; decide
  have ho : Odd (∏ d ∈ m.divisors, B d) := Nat.odd_iff.mpr (by omega)
  refine ⟨B, ?_, ⟨2, by simpa [mul_comm] using hstep.symm⟩⟩
  intro d hd
  refine ⟨ho.of_dvd_nat (Finset.dvd_prod_of_mem B hd), ?_⟩
  by_cases heq : d=1
  · simp [B, heq]; omega
  · simp only [B, if_neg heq]
    have hd0 := Nat.pos_of_mem_divisors hd
    have hlt := sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := q) (by omega) (by omega)
    exact lt_of_le_of_lt (by omega : 1 ≤ q - 1) hlt

end FiveDivisor

namespace GenericCyclo
open Polynomial

private theorem zmod_root {z k x : ℕ}
    (hd : z ∣ ((cyclotomic k ℤ).eval (x : ℤ)).natAbs) :
    (cyclotomic k (ZMod z)).IsRoot (x : ZMod z) := by
  have hi : (z : ℤ) ∣ (cyclotomic k ℤ).eval (x : ℤ) := Int.natAbs_dvd_natAbs.mp hd
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hi
  rw [Polynomial.IsRoot.def]
  simpa using (cyclotomic.eval_apply (x : ℤ) k (Int.castRingHom (ZMod z))).trans hc

/-- A prime divisor of the cyclotomic value detects the index after
its characteristic-primary part is removed. -/
theorem order_of_cyclotomic {z k x : ℕ} (hz : z.Prime) (hk : k ≠ 0)
    (hd : z ∣ ((cyclotomic k ℤ).eval (x : ℤ)).natAbs) :
    orderOf (x : ZMod z) = k / z^(k.factorization z) := by
  let : Fact z.Prime := ⟨hz⟩
  let m := k / z^(k.factorization z)
  have hm : ¬ z ∣ m := Nat.not_dvd_ordCompl hz hk
  let : NeZero (m : ZMod z) := ⟨fun h => hm ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have hprod : z^(k.factorization z)*m = k := Nat.ordProj_mul_ordCompl_eq_self k z
  have hr := zmod_root hd
  rw [← hprod] at hr
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP (m := m) (k := k.factorization z)
    (p := z) (R := ZMod z)).mp hr).eq_orderOf.symm

theorem order_of_dvd {z d x : ℕ} (hz : z.Prime) (h : ¬ z ∣ 2*d)
    (hd : z ∣ ((cyclotomic (2*d) ℤ).eval (x : ℤ)).natAbs) :
    orderOf (x : ZMod z) = 2*d := by
  let : Fact z.Prime := ⟨hz⟩
  let : NeZero ((2*d : ℕ) : ZMod z) := ⟨fun he => h ((ZMod.natCast_eq_zero_iff _ _).mp he)⟩
  exact (isRoot_cyclotomic_iff.mp (zmod_root hd)).eq_orderOf.symm

end GenericCyclo

namespace GenericCyclo

open Polynomial

/-- For an odd index divisible by the odd prime z, the corresponding
cyclotomic factor of a plus-one product can absorb at most one z. -/
theorem imprimitive_not_sq {x d z : ℕ} (hx : 1 < x) (hd : Odd d)
    (hz : z.Prime) (hz2 : z ≠ 2) (hzd : z ∣ d) :
    ¬ z^2 ∣ ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs := by
  obtain ⟨t, ht'⟩ := hzd
  have hdt : d = t*z := by simpa [Nat.mul_comm] using ht'
  have hdo : d ≠ 0 := by obtain ⟨k,hk⟩ := hd; omega
  have hto : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp [hdt] at hdo)
  have htd : t ∣ d := ⟨z, hdt⟩
  have hlt : t < d := by
    rw [hdt]
    simpa using Nat.mul_lt_mul_of_pos_left hz.one_lt hto
  let F (i : ℕ) := ((cyclotomic (2*i) ℤ).eval (x:ℤ)).natAbs
  have hsub : insert d t.divisors ⊆ d.divisors := by
    apply Finset.insert_subset
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hdo⟩
    · exact Nat.divisors_subset_of_dvd hdo htd
  have hnd : d ∉ t.divisors := fun h => (not_le.mpr hlt)
    (Nat.le_of_dvd hto (Nat.mem_divisors.mp h).1)
  have hfac : F d * (x^t+1) ∣ x^d+1 := by
    have h := Finset.prod_dvd_prod_of_subset _ _ F hsub
    rw [Finset.prod_insert hnd] at h
    simpa only [F, FiveDivisor.cyclotomic_plus_one_product hd x hx,
      FiveDivisor.cyclotomic_plus_one_product (hd.of_dvd_nat htd) x hx] using h
  intro hs
  have hbig : z^2*(x^t+1) ∣ x^d+1 :=
    (mul_dvd_mul hs (dvd_refl _)).trans hfac
  have hzbig := ((dvd_pow_self z (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)).trans hbig
  let : Fact z.Prime := ⟨hz⟩
  have hzt : z ∣ x^t+1 := by
    have hzero := (ZMod.natCast_eq_zero_iff _ z).mpr hzbig
    apply (ZMod.natCast_eq_zero_iff _ z).mp
    simpa only [hdt, pow_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, ZMod.pow_card] using hzero
  have hzx : ¬ z ∣ x^t := fun h => hz.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hzt)
  have hval : (x^d+1).factorization z = (x^t+1).factorization z + 1 := by
    have h := padicValNat.pow_add_pow (p := z) (x := x^t) (y := 1)
      (hz.odd_of_ne_two hz2) hzt hzx (hz.odd_of_ne_two hz2)
    simpa only [hdt, pow_mul, one_pow, Nat.factorization_def _ hz, padicValNat.self hz.one_lt] using h
  have hzp := hz.pos
  have hl := (Nat.factorization_le_iff_dvd (by positivity : z^2*(x^t+1) ≠ 0)
    (by positivity : x^d+1 ≠ 0)).mpr hbig z
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow_self hz, hval] at hl
  omega

end GenericCyclo

namespace GenericCyclo

open Polynomial

private theorem power_gap {x : ℝ} (hx : 2 ≤ x) {p : ℕ} (hp : 5 ≤ p) :
    (p : ℝ)*(x+1) < x^p-1 := by
  induction p, hp using Nat.le_induction with
  | base =>
    have hfour : (2:ℝ)^4 ≤ x^4 := pow_le_pow_left₀ (by norm_num) hx 4
    rw [pow_succ]
    norm_num at hfour ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hfour) (show 0 ≤ x by linarith)]
  | succ p hp ih =>
    have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
    have xpos : 0 ≤ x^p := by positivity
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) xpos,
      mul_nonneg (show 0 ≤ (p:ℝ)-1 by linarith) (show 0 ≤ x+1 by linarith)]

/-- A prime divisor of the index gives a lower bound for the cyclotomic value.
At an imprimitive index divisible by p twice, expansion reduces the index;
at the last p it gives a quotient bounded by the two root-norm estimates. -/
private theorem real_cyclotomic_size {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (n : ℕ) (hn : n ≠ 0) (hpn : p ∣ n) (x : ℝ) (hx : 2 ≤ x) :
    (p : ℝ) < (cyclotomic n ℝ).eval x := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨m, hm⟩ := hpn
    have hm0 : m ≠ 0 := by rintro rfl; simp_all
    have hlt : m < n := by
      rw [hm]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
    rw [hm, mul_comm p m]
    have hxpow : x ≤ x^p := by
      calc x = x^1 := (pow_one _).symm
           _ ≤ x^p := pow_le_pow_right₀ (by linarith) (by omega)
    by_cases hpm : p ∣ m
    · rw [← cyclotomic_expand_eq_cyclotomic hp hpm, expand_eval]
      exact ih m hlt hm0 hpm _ (hx.trans hxpow)
    · have heq := congrArg (Polynomial.eval x) (cyclotomic_expand_eq_cyclotomic_mul hp hpm ℝ)
      rw [expand_eval, eval_mul] at heq
      have hv : 0 < (cyclotomic m ℝ).eval x := cyclotomic_pos' m (by linarith)
      apply lt_of_mul_lt_mul_right (a := (cyclotomic m ℝ).eval x)
      · rw [← heq]
        have hpos : 0 < Nat.totient m := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
        calc
          (p:ℝ) * (cyclotomic m ℝ).eval x
              ≤ (p:ℝ) * (x+1)^m.totient :=
            mul_le_mul_of_nonneg_left (cyclotomic_eval_le_add_one_pow_totient (by linarith) m)
              (Nat.cast_nonneg _)
          _ ≤ (p:ℝ)^m.totient * (x+1)^m.totient := by
            gcongr
            calc (p:ℝ) = (p:ℝ)^1 := (pow_one _).symm
                 _ ≤ _ := pow_le_pow_right₀ hp1 hpos
          _ = ((p:ℝ)*(x+1))^m.totient := (mul_pow _ _ _).symm
          _ < (x^p-1)^m.totient :=
            pow_lt_pow_left₀ (power_gap hx hp5) (by positivity) hpos.ne'
          _ ≤ (cyclotomic m ℝ).eval (x^p) :=
            sub_one_pow_totient_le_cyclotomic_eval (by linarith) m
      · exact hv.le

/-- For every index divisible by a prime at least five and base at least two,
the cyclotomic value is strictly larger than that prime. -/
theorem cyclotomic_size {p n x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : n ≠ 0) (hpn : p ∣ n) (hx : 2 ≤ x) :
    p < ((cyclotomic n ℤ).eval (x:ℤ)).natAbs := by
  rw [← @Nat.cast_lt ℝ, Nat.cast_natAbs]
  have h := real_cyclotomic_size hp hp5 n hn hpn x (by exact_mod_cast hx)
  apply h.trans_le
  convert! (cyclotomic.eval_apply (x : ℤ) n (algebraMap ℤ ℝ)).trans_le (le_abs_self _)
  simp

theorem imprimitive_size {x d z : ℕ} (hx : 2 ≤ x) (hd : Odd d)
    (hz : z.Prime) (hz7 : 7 ≤ z) (hzd : z ∣ d) :
    z < ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs := by
  have hd0 : d ≠ 0 := by obtain ⟨j, h⟩ := hd; omega
  exact cyclotomic_size hz (by omega) (by omega) (dvd_mul_of_dvd_right hzd 2) hx

end GenericCyclo

namespace GenericCyclo

open Polynomial

/-- An integer larger than a prime and indivisible by its square has a different prime factor. -/
private theorem another_prime {n z : ℕ} (hz : z.Prime) (hlt : z < n) (hn : ¬z^2 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ z ∧ p ∣ n := by
  by_contra! h
  have uniq {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p = z := by
    by_contra hne
    exact h p hp hne hd
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n ≠ 0) uniq
  have hlen : 2 ≤ n.primeFactorsList.length := by
    by_contra! hsmall
    have ha : n.primeFactorsList.length = 0 ∨ n.primeFactorsList.length = 1 := by omega
    rcases ha with ha | ha <;> rw [ha] at hpow
    · simp at hpow
      have := hz.two_le
      omega
    · simpa using (hlt.ne (by simpa using hpow.symm))
  exact hn (hpow ▸ pow_dvd_pow z hlen)

/-- For the two-component there is at most one divisor whose cyclotomic
factor supplies no simple prime other than the distinguished odd prime. -/
theorem two_blocks {a m z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (ha : a ≠ 0)
    (hm : Odd m) (hd : m ∣ a) :
    ∃ S : Finset ℕ, ∃ B : ℕ → ℕ,
      m.divisors.card ≤ S.card + (if z ∣ 2^a+1 then 1 else 0) ∧
      (∀ d ∈ S, Odd (B d) ∧ 1 < B d ∧ ¬ z ∣ B d) ∧ (∏ d ∈ S, B d) ∣ 2^a+1 := by
  classical
  obtain ⟨v,hav⟩ := hd
  have hv : v ≠ 0 := by rintro rfl; simp_all
  let x := 2^v
  have hx : 2 ≤ x := Nat.le_self_pow hv 2
  let F (d : ℕ) := ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs
  have hfull : ∏ d ∈ m.divisors, F d = 2^a+1 := by
    rw [FiveDivisor.cyclotomic_plus_one_product hm x (by omega)]
    simp only [x, ← pow_mul, hav, Nat.mul_comm v m]
  let T := m.divisors.filter (fun d => ¬ z ∣ d ∧ z ∣ F d)
  let S := m.divisors \ T
  have hT : T ⊆ m.divisors := Finset.filter_subset _ _
  have order (d : ℕ) (hd : d ∈ T) : orderOf (x : ZMod z) = 2*d := by
    obtain ⟨_,hnd,hdvd⟩ := Finset.mem_filter.mp hd
    have h2 : ¬ z ∣ 2 := by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega
    exact order_of_dvd hz (fun h => (hz.dvd_mul.mp h).elim h2 hnd) hdvd
  have hcount : T.card ≤ (if z ∣ 2^a+1 then 1 else 0) := by
    split_ifs with h
    · apply Finset.card_le_one.mpr
      intro i hi j hj
      have h := (order i hi).symm.trans (order j hj)
      omega
    · have ht : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨hdm,_,hdvd⟩ := Finset.mem_filter.mp hd
        apply h
        rw [← hfull]
        exact hdvd.trans (Finset.dvd_prod_of_mem F hdm)
      simp [ht]
  have ho : Odd (2^a+1) := by
    obtain ⟨k,hk⟩ := (show Even (2:ℕ) by decide).pow_of_ne_zero ha
    exact ⟨k, by omega⟩
  have choose (d : ℕ) (hdS : d ∈ S) :
      ∃ p : ℕ, p.Prime ∧ p ≠ z ∧ p ∣ F d := by
    obtain ⟨hdm, hnot⟩ := Finset.mem_sdiff.mp hdS
    have hdpos := Nat.pos_of_mem_divisors hdm
    have hdodd := hm.of_dvd_nat (Nat.mem_divisors.mp hdm).1
    by_cases hzd : z ∣ d
    · exact another_prime hz (imprimitive_size hx hdodd hz hz7 hzd)
        (imprimitive_not_sq (by omega) hdodd hz (by omega) hzd)
    · have hno : ¬ z ∣ F d := fun hdvd => hnot (Finset.mem_filter.mpr ⟨hdm,hzd,hdvd⟩)
      have hbig : 1 < F d := by
        have h := sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := x) (by omega) (by omega)
        exact lt_of_le_of_lt (by omega : 1 ≤ x-1) h
      have hdiv := Nat.minFac_dvd (F d)
      exact ⟨_, Nat.minFac_prime (by omega), fun e => hno (e ▸ hdiv), hdiv⟩
  let B (d : ℕ) := if h : d ∈ S then (choose d h).choose else 1
  have spec (d : ℕ) (hdS : d ∈ S) : (B d).Prime ∧ B d ≠ z ∧ B d ∣ F d := by
    simpa only [B, dif_pos hdS] using (choose d hdS).choose_spec
  refine ⟨S,B,?_,?_,?_⟩
  · have ht := Finset.card_sdiff_add_card_eq_card hT
    dsimp only [S]
    omega
  · intro d hdS
    obtain ⟨hp,hne,hdiv⟩ := spec d hdS
    have hprod := hdiv.trans (Finset.dvd_prod_of_mem F (Finset.mem_sdiff.mp hdS).1)
    rw [hfull] at hprod
    exact ⟨ho.of_dvd_nat hprod, hp.one_lt, fun h => hne ((Nat.prime_dvd_prime_iff_eq hz hp).mp h).symm⟩
  · rw [← hfull]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun d h => (spec d h).2.2).trans
      (Finset.prod_dvd_prod_of_subset _ _ F Finset.sdiff_subset)

end GenericCyclo

namespace GenericJoint

private theorem not_dvd_prime_product {q : ℕ} {P : Finset ℕ}
    (hq : q.Prime) (hp : ∀ p ∈ P, p.Prime) (h : q ∉ P) :
    ¬ q ∣ ∏ p ∈ P, p := by
  intro hd
  obtain ⟨p, hmem, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact h ((Nat.prime_dvd_prime_iff_eq hq (hp p hmem)).mp hqp ▸ hmem)

/-- Ordinary primes of the product have exactly one occurrence outside the
two distinguished primes. -/
theorem simple_prime {a e F G q z : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hz : z.Prime)
    (E : F * G = 2^(a+1)*z^e*∏ p ∈ P, p) (hd : q ∣ F) :
    q ∈ P ∧ ¬ q^2 ∣ F := by
  have hblock : ¬ q ∣ 2^(a+1)*z^e := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact hqz ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow h))
  have hmem : q ∈ P := by
    by_contra hn
    have hr : q ∣ F * G := hd.mul_right _
    rw [E] at hr
    exact (hq.dvd_mul.mp hr).elim hblock (not_dvd_prime_product hq hP hn)
  refine ⟨hmem, ?_⟩
  intro hsq
  have hr := hsq.mul_right G
  rw [E, pow_two, ← Finset.mul_prod_erase P (fun t => t) hmem, mul_left_comm] at hr
  have hd' := Nat.dvd_of_mul_dvd_mul_left hq.pos hr
  exact (hq.dvd_mul.mp hd').elim hblock (not_dvd_prime_product hq
    (fun p ht => hP p (Finset.mem_of_mem_erase ht)) (Finset.notMem_erase _ _))


theorem card_le_simple_support {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (B : ι → ℕ) {P : Finset ℕ} {F : ℕ} (hd : (∏ i ∈ S, B i) ∣ F)
    (hs : ∀ i ∈ S, (B i).minFac ∈ P ∧ ¬ (B i).minFac^2 ∣ F) : S.card ≤ P.card := by
  apply Finset.card_le_card_of_injOn (fun i => (B i).minFac) (fun i hi => (hs i hi).1)
  intro i hi j hj heq
  by_contra hne
  apply (hs i hi).2
  apply dvd_trans _ hd
  rw [← Finset.mul_prod_erase S B hi, pow_two]
  apply mul_dvd_mul (Nat.minFac_dvd _)
  change (B i).minFac = (B j).minFac at heq
  rw [heq]
  exact (Nat.minFac_dvd _).trans
    (Finset.dvd_prod_of_mem B (Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩))

/-- In a unitary balance, the simple primes have enough
two-adic weight to pay for at least one copy of 2 per prime. -/
theorem support_card_le {a e z : ℕ} {P : Finset ℕ} (hzo : Odd z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p) :
    P.card ≤ a := by
  have heven : 2 ∣ 1+z^e := by
    have ho : Odd (z^e : ℕ) := hzo.pow
    obtain ⟨k, hk⟩ := ho
    omega
  have hprod : 2^P.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have ho := (hP p hp).1.odd_of_ne_two (hP p hp).2
    obtain ⟨k,hk⟩ := ho
    omega
  have hd : 2^(P.card+1) ∣ 2^(a+1) * (z^e * ∏ p ∈ P, p) := by
    have h := (mul_dvd_mul heven hprod).mul_left (2^a+1)
    rw [← mul_assoc, E, mul_assoc] at h
    simpa only [pow_succ, Nat.mul_comm 2 (2^P.card)] using h
  by_contra h
  have hl := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ P.card+1)).trans hd
  rw [pow_succ 2 (a+1)] at hl
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hl
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · have := Nat.prime_two.dvd_of_dvd_pow hf
    exact hzo.not_two_dvd_nat this
  · obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2).symm


theorem joint_card_of_odd_blocks_subset {a e z : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p)
    {S T : Finset ℕ} {B C : ℕ → ℕ}
    (hB : ∀ i ∈ S, Odd (B i) ∧ 1 < B i ∧ ¬ z ∣ B i) (hBD : (∏ i ∈ S, B i) ∣ 2^a+1)
    (hC : ∀ i ∈ T, Odd (C i) ∧ 1 < C i) (hCD : (∏ i ∈ T, C i) ∣ z^e+1) {X : Finset ℕ} (hX : ∀ p ∈ X, ¬ p ∣ (2^a+1)*(z^e+1)) :
    S.card + T.card ≤ (P \ X).card := by
  let D : ℕ ⊕ ℕ → ℕ := Sum.elim B C
  let U := S.disjSum T
  let F := (2^a+1)*(z^e+1)
  have hprod : (∏ i ∈ U, D i) ∣ F := by
    simpa [U, D, F, Finset.prod_disjSum] using mul_dvd_mul hBD hCD
  have hb (x) (hx : x ∈ U) : Odd (D x) ∧ 1 < D x ∧ ¬ z ∣ D x := by
    cases x with
    | inl i => exact hB i (Finset.inl_mem_disjSum.mp hx)
    | inr i =>
      have hi := Finset.inr_mem_disjSum.mp hx
      refine ⟨(hC i hi).1, (hC i hi).2, ?_⟩
      intro h
      have h5 := (h.trans (Finset.dvd_prod_of_mem C hi)).trans hCD
      by_cases hz : e=0
      · simp only [hz, pow_zero] at h5
        have := Nat.le_of_dvd (by decide : 0 < 1+1) h5
        omega
      · have := Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_pow_self z hz)).mp h5)
        omega
  have hcard : U.card ≤ (P \ X).card := by
    apply card_le_simple_support U D hprod
    intro i hi
    obtain ⟨ho,hgt,h5⟩ := hb i hi
    have hm := Nat.minFac_dvd (D i)
    have hd := (hm.trans (Finset.dvd_prod_of_mem D hi)).trans hprod
    have h2 : (D i).minFac ≠ 2 := by
      rintro heq
      exact ho.not_two_dvd_nat (heq ▸ hm)
    have hs := simple_prime (z := z) (fun p hp => (hP p hp).1)
      (Nat.minFac_prime (by omega)) h2 (fun heq => h5 (heq ▸ hm)) hz
      (G := ∏ p ∈ P, (p+1)) (by simpa only [F, Nat.add_comm 1] using E) hd
    exact ⟨Finset.mem_sdiff.mpr ⟨hs.1, fun ht => hX _ ht hd⟩, hs.2⟩
  simpa only [U, Finset.card_disjSum] using hcard



/-- Every divisor of an odd divisor of the even exponent at z supplies a
distinct nontrivial odd block of the z component. -/
theorem odd_component_blocks {z e k : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (he : e ≠ 0) (heven : Even e) (hk : Odd k) (hkd : k ∣ e) :
    ∃ C : ℕ → ℕ, (∀ i ∈ k.divisors, Odd (C i) ∧ 1 < C i) ∧
      (∏ i ∈ k.divisors, C i) ∣ z^e+1 := by
  obtain ⟨v, hev⟩ := hkd
  have hv : v ≠ 0 := by rintro rfl; simp_all
  have hv2 : Even v := by
    rw [hev, Nat.even_mul] at heven
    exact heven.resolve_left (Nat.not_even_iff_odd.mpr hk)
  have hzo := hz.odd_of_ne_two (by omega)
  have hz4 : z % 4 = 1 ∨ z % 4 = 3 := by
    obtain ⟨i, hi⟩ := hzo
    omega
  have hsq : z^2 % 4 = 1 := by
    rw [pow_two,Nat.mul_mod]
    rcases hz4 with h | h <;> rw [h]
  have hpow : z^v % 4 = 1 := by
    obtain ⟨t, ht⟩ := hv2
    rw [show v = 2*t by omega, pow_mul, Nat.pow_mod, hsq, one_pow]
    decide
  rw [hev, Nat.mul_comm k v, pow_mul]
  exact FiveDivisor.odd_blocks hk (le_trans (by omega : 5 ≤ z) (Nat.le_self_pow hv z)) hpow

end GenericJoint

namespace GenericJoint

theorem joint_support_subset {a e z m k : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    (ha : a ≠ 0) (he : e ≠ 0) (heven : Even e)
    (hm : Odd m) (hmd : m ∣ a) (hk : Odd k) (hkd : k ∣ e)
    {X : Finset ℕ} (hX : ∀ p ∈ X, ¬ p ∣ (2^a+1)*(z^e+1)) :
    m.divisors.card + k.divisors.card ≤ (P \ X).card + (if z ∣ 2^a+1 then 1 else 0) := by
  obtain ⟨S,B,hcard,hB,hBD⟩ := GenericCyclo.two_blocks hz hz7 ha hm hmd
  obtain ⟨C,hC,hCD⟩ := odd_component_blocks hz hz7 he heven hk hkd
  have hc := joint_card_of_odd_blocks_subset hz hz7 hP E hB hBD hC hCD hX
  omega

theorem joint_support {a e z m k : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    (ha : a ≠ 0) (he : e ≠ 0) (heven : Even e)
    (hm : Odd m) (hmd : m ∣ a) (hk : Odd k) (hkd : k ∣ e) :
    m.divisors.card + k.divisors.card ≤ P.card + (if z ∣ 2^a+1 then 1 else 0) := by
  simpa only [Finset.sdiff_empty] using joint_support_subset hz hz7 hP E ha he heven hm hmd hk hkd
    (X := ∅) (by simp)

theorem joint_bound {a e z m k : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    (ha : a ≠ 0) (he : e ≠ 0) (heven : Even e)
    (hm : Odd m) (hmd : m ∣ a) (hk : Odd k) (hkd : k ∣ e) :
    m.divisors.card + k.divisors.card ≤ a + (if z ∣ 2^a+1 then 1 else 0) :=
  (joint_support hz hz7 hP E ha he heven hm hmd hk hkd).trans
    (Nat.add_le_add_right (support_card_le (hz.odd_of_ne_two (by omega)) hP E) _)

end GenericJoint

namespace ExponentWeight

/-- Every simple prime supplies a two through its successor. Those with
successor divisible by four supply one further two each. -/
theorem weighted_support {a e z : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz7 : 7 ≤ z)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p)
    (hQ : Q ⊆ P) (h4 : ∀ p ∈ Q, 4 ∣ p+1) : P.card + Q.card ≤ a := by
  have hd2 : 2^((P \ Q).card) ∣ ∏ p ∈ P \ Q, (p+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hp', hp2⟩ := hP p (Finset.mem_sdiff.mp hp).1
    obtain ⟨t, ht⟩ := hp'.odd_of_ne_two hp2
    omega
  have hd4 : 4^Q.card ∣ ∏ p ∈ Q, (p+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    exact h4
  have hprod := mul_dvd_mul hd2 hd4
  rw [Finset.prod_sdiff hQ] at hprod
  have hexp : 2^((P \ Q).card)*4^Q.card = 2^(P.card+Q.card) := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
    have := Finset.card_sdiff_add_card_eq_card hQ
    congr 1
    omega
  rw [hexp] at hprod
  have hze : 2 ∣ 1+z^e := by
    obtain ⟨t, ht⟩ := (hz.odd_of_ne_two (by omega)).pow (n := e)
    omega
  have hd : 2^(P.card+Q.card+1) ∣ 2^(a+1)*(z^e*∏ p ∈ P, p) := by
    have h := (mul_dvd_mul hze hprod).mul_left (2^a+1)
    rw [← mul_assoc, E, mul_assoc] at h
    simpa only [pow_succ, Nat.mul_comm 2 (2^(P.card+Q.card))] using h
  by_contra h
  have hl := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ P.card+Q.card+1)).trans hd
  rw [pow_succ 2 (a+1)] at hl
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hl
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hf)
    omega
  · obtain ⟨p,hp,hp'⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hp').symm

private theorem mem_of_dvd_balance {a e z p L : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p.Prime) (hz : z.Prime)
    (h2 : p ≠ 2) (hpz : p ≠ z) (h : p ∣ L)
    (E : L = 2^(a+1)*z^e*∏ r ∈ P, r) : p ∈ P := by
  rw [E] at h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)))
    · exact False.elim (hpz ((Nat.prime_dvd_prime_iff_eq hp hz).mp (hp.dvd_of_dvd_pow h)))
  · obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact ((Nat.prime_dvd_prime_iff_eq hp (hP r hr)).mp hpr).symm ▸ hr

/-- A twice-odd exponent forces five into the support and hence three through its successor. -/
theorem three_of_two_mod_four {a e z : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz7 : 7 ≤ z)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p)
    (ha : a%4=2) : 3 ∈ P ∧ 5 ∈ P := by
  have hall := fun p hp => (hP p hp).1
  have hx := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (a/4)
  have hx' : (2:ℕ)^a ≡ 4 [MOD 5] := by
    rw [show a=4*(a/4)+2 by omega, pow_add, pow_mul]
    simpa using hx.mul_right 4
  have h5d : 5 ∣ 2^a+1 := Nat.dvd_of_mod_eq_zero (hx'.add_right 1)
  have h5 := mem_of_dvd_balance hall (by decide : Nat.Prime 5) hz (by decide) (by omega)
    ((h5d.mul_right _).mul_right _) E
  have h3d := (show 3 ∣ 5+1 by decide).trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) h5)
  exact ⟨mem_of_dvd_balance hall Nat.prime_three hz (by decide) (by omega) (h3d.mul_left _) E,h5⟩

/-- Three divides neither power component when both exponents are even. -/
theorem three_avoids_components {a e z : ℕ} (ha : Even a) (he : Even e) :
    ¬3 ∣ (2^a+1)*(z^e+1) := by
  have hs {b k : ℕ} (hk : Even k) : ¬3 ∣ b^k+1 := by
    obtain ⟨j, hj⟩ := hk
    rw [hj, pow_add]
    have h := Nat.mod_lt (b^j) (by decide : 0 < 3)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    interval_cases b^j % 3 <;> decide
  exact fun hd => (Nat.prime_three.dvd_mul.mp hd).elim (hs ha) (hs he)

end ExponentWeight

namespace SharpJoint

/-- When a is twice an odd number, three is forced by the simple prime five.
Its successor costs two units of the two-adic budget and three divides neither
power component. -/
theorem two_mod_four {a e z m k : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p)
    (ha : a%4=2) (he : e ≠ 0) (heven : Even e)
    (hm : Odd m) (hmd : m ∣ a) (hk : Odd k) (hkd : k ∣ e) :
    m.divisors.card + k.divisors.card + 2 ≤ a + (if z ∣ 2^a+1 then 1 else 0) := by
  have h3 := (ExponentWeight.three_of_two_mod_four hP hz hz7 E ha).1
  have hset : ({3} : Finset ℕ) ⊆ P := Finset.singleton_subset_iff.mpr h3
  have hw := ExponentWeight.weighted_support hP hz hz7 E hset (by simp)
  simp only [Finset.card_singleton] at hw
  have ha0 : a ≠ 0 := by omega
  obtain ⟨S,B,hcards,hB,hBD⟩ := GenericCyclo.two_blocks hz hz7 ha0 hm hmd
  obtain ⟨C,hC,hCD⟩ := GenericJoint.odd_component_blocks hz hz7 he heven hk hkd
  have hn := ExponentWeight.three_avoids_components (z:=z) (show Even a from ⟨a/2,by omega⟩) heven
  have hX : ∀ p ∈ ({3} : Finset ℕ), ¬p ∣ (2^a+1)*(z^e+1) := by simpa using hn
  have h := GenericJoint.joint_card_of_odd_blocks_subset hz hz7 hP E hB hBD hC hCD hX
  have hc := Finset.card_sdiff_add_card_eq_card hset
  simp only [Finset.card_singleton] at hc
  omega

end SharpJoint

namespace GeneralZ

open Polynomial

private theorem eval_two_four (d : ℕ) (hd : Odd d) :
    (cyclotomic (2*d) (ZMod 4)).eval 2 = if Squarefree d then 3 else 1 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hd1 : d = 1
    · subst d
      simp [cyclotomic_two]
      decide
    obtain ⟨p, hp, r, rfl⟩ := Nat.exists_prime_and_dvd hd1
    have hro := (Nat.odd_mul.mp hd).2
    have hpo := (Nat.odd_mul.mp hd).1
    have hr : 0 < r := by obtain ⟨k,hk⟩ := hro; omega
    have hrlt : r < p*r := by have := hp.one_lt; nlinarith
    have hpi : ¬ p ∣ 2 := by
      intro h
      have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      obtain ⟨k,hk⟩ := hpo
      omega
    have hzero : (2 : ZMod 4)^p = 0 := by
      rw [show p = 2+(p-2) by have := hp.two_le; omega, pow_add]
      rw [show (2:ZMod 4)^2=0 by decide, zero_mul]
    have eval0 : (cyclotomic (2*r) (ZMod 4)).eval (2^p) = 1 := by
      rw [hzero, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega)]
    rw [show 2*(p*r) = (2*r)*p by ring]
    by_cases hpr : p ∣ r
    · have hns : ¬ Squarefree (p*r) := by
        intro h
        exact hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul h) hpr
      rw [if_neg hns, ← cyclotomic_expand_eq_cyclotomic hp (dvd_mul_of_dvd_right hpr 2), expand_eval]
      exact eval0
    · have he := congrArg (fun f : (ZMod 4)[X] => f.eval 2)
        (cyclotomic_expand_eq_cyclotomic_mul hp (n:=2*r)
          (fun h => (hp.dvd_mul.mp h).elim hpi hpr) (ZMod 4))
      rw [expand_eval, eval_mul, eval0, ih r hrlt hro] at he
      have hc := hp.coprime_iff_not_dvd.mpr hpr
      by_cases hu : Squarefree r
      · simp only [if_pos hu] at he
        rw [if_pos (Nat.squarefree_mul_iff.mpr ⟨hc, hp.squarefree, hu⟩)]
        have h := congrArg (· * (3 : ZMod 4)) he
        simpa only [mul_assoc, show (3:ZMod 4)*3 = 1 by decide, mul_one, one_mul] using h.symm
      · rw [if_neg (fun ht => hu (Nat.squarefree_mul_iff.mp ht).2.2)]
        simpa [hu] using he.symm

/-- Exactly the squarefree odd divisors have a two-component block which
is three modulo four. -/
theorem phi_two_mod_four {d : ℕ} (hd : Odd d) :
    ((cyclotomic (2*d) ℤ).eval 2).natAbs % 4 = if Squarefree d then 3 else 1 := by
  have hm := eval_two_four d hd
  have hd0 : 0 < d := by obtain ⟨k,hk⟩ := hd; omega
  have hpos : 0 ≤ (cyclotomic (2*d) ℤ).eval 2 := by
    by_cases h : d = 1
    · simp [h, cyclotomic_two]
    · exact (cyclotomic_pos (by omega : 2 < 2*d) (2 : ℤ)).le
  have hh := cyclotomic.eval_apply (2 : ℤ) (2*d) (Int.castRingHom (ZMod 4))
  have ha : ((((cyclotomic (2*d) ℤ).eval 2).natAbs : ℕ) : ZMod 4) =
      (cyclotomic (2*d) (ZMod 4)).eval 2 := by
    rw [← Int.cast_natCast (R := ZMod 4), Int.natCast_natAbs, abs_of_nonneg hpos]
    simpa using hh.symm
  by_cases hu : Squarefree d
  · rw [if_pos hu] at hm ⊢
    exact (ZMod.natCast_eq_natCast_iff' _ 3 4).mp (ha.trans hm)
  · rw [if_neg hu] at hm ⊢
    exact (ZMod.natCast_eq_natCast_iff' _ 1 4).mp (ha.trans hm)

end GeneralZ

namespace GeneralZ

/-- A squarefree divisor is determined by a subset of the prime support. -/
theorem squarefree_divisor_count {m : ℕ} (hm : m ≠ 0) :
    (m.divisors.filter Squarefree).card = 2 ^ m.primeFactors.card := by
  simpa [Nat.factors_eq] using
    (Nat.sum_divisors_filter_squarefree hm (f := fun _ => (1 : ℕ)))

end GeneralZ

namespace GeneralZ

open Polynomial

/-- An integer congruent to three modulo four has a prime divisor
in that same class. -/
theorem prime_three_mod_four (M : ℕ) (h : M % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p % 4 = 3 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    let p := M.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ M := Nat.minFac_dvd M
    by_cases hb : p % 4 = 3
    · exact ⟨p, hp, hd, hb⟩
    obtain ⟨k, hk⟩ := hd
    have hm : (p%4 * (k%4))%4 = 3 := by rwa [← Nat.mul_mod, ← hk]
    have h1 : p%4=1 ∧ k%4=3 := by
      have hp4 := Nat.mod_lt p (by decide : 0<4)
      have hk4 := Nat.mod_lt k (by decide : 0<4)
      interval_cases x : p%4 <;> interval_cases y : k%4 <;> simp_all
    have hk0 : 0 < k := by omega
    have hkm : k < M := by
      rw [hk]
      simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right hp.one_lt hk0)
    obtain ⟨q,hq,hdq,hq4⟩ := ih k hkm h1.2
    exact ⟨q,hq, hdq.trans ⟨p, hk.trans (Nat.mul_comm _ _)⟩, hq4⟩

/-- A squarefree cyclotomic index whose block is three modulo four
requires a different simple prime congruent to three modulo four. -/
theorem squarefree_subset_support {a z : ℕ} {P S : Finset ℕ} (ha : Odd a)
    (hS : S ⊆ a.divisors.filter Squarefree)
    (hz : ∀ d ∈ S, z%4 ≠ 3 ∨ ¬ z ∣ ((cyclotomic (2*d) ℤ).eval (2:ℤ)).natAbs)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ 2^a+1 → q ∈ P ∧ ¬ q^2 ∣ 2^a+1)
    : S.card ≤ (P.filter (fun p => p%4=3)).card := by
  classical
  let F (d : ℕ) := ((cyclotomic (2*d) ℤ).eval (2:ℤ)).natAbs
  have prodF : ∏ d ∈ a.divisors, F d = 2^a+1 := FiveDivisor.cyclotomic_plus_one_product ha 2 (by decide)
  have choose (d : ℕ) (hd : d ∈ S) : ∃ p : ℕ, p.Prime ∧ p ∣ F d ∧ p%4=3 := by
    obtain ⟨hda,hsf⟩ := Finset.mem_filter.mp (hS hd)
    have hdo := ha.of_dvd_nat (Nat.mem_divisors.mp hda).1
    exact prime_three_mod_four (F d) (by simpa only [if_pos hsf] using phi_two_mod_four hdo)
  let B (d : ℕ) := if h : d ∈ S then (choose d h).choose else 1
  have spec (d : ℕ) (hd : d ∈ S) : (B d).Prime ∧ B d ∣ F d ∧ B d%4=3 := by
    simpa only [B, dif_pos hd] using (choose d hd).choose_spec
  have hdvd : (∏ d ∈ S, B d) ∣ 2^a+1 := by
    rw [← prodF]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun d h => (spec d h).2.1).trans
      (Finset.prod_dvd_prod_of_subset _ _ F (hS.trans (Finset.filter_subset _ _)))
  apply GenericJoint.card_le_simple_support S B hdvd
  intro d hd
  obtain ⟨hp, hF, h4⟩ := spec d hd
  have hdiv := (Finset.dvd_prod_of_mem B hd).trans hdvd
  have hz' : B d ≠ z := by
    intro h
    rcases hz d hd with hm | hn
    · exact hm (h ▸ h4)
    · exact hn (h ▸ hF)
  obtain ⟨hP, hsq⟩ := hs _ hp (by omega) hz' hdiv
  rw [hp.minFac_eq]
  exact ⟨Finset.mem_filter.mpr ⟨hP,h4⟩,hsq⟩

theorem squarefree_support {a z : ℕ} {P : Finset ℕ} (ha : Odd a)
    (hz : z%4 ≠ 3 ∨ ¬ z ∣ 2^a+1)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ 2^a+1 → q ∈ P ∧ ¬ q^2 ∣ 2^a+1) :
    2^a.primeFactors.card ≤ (P.filter (fun p => p%4=3)).card := by
  rw [← squarefree_divisor_count (m:=a) (by obtain ⟨k,h⟩ := ha; omega)]
  apply squarefree_subset_support ha (Finset.Subset.refl _) _ hs
  intro d hd
  rcases hz with h | h
  · exact Or.inl h
  · right
    intro hzF
    apply h
    rw [← FiveDivisor.cyclotomic_plus_one_product ha 2 (by decide)]
    exact hzF.trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mp hd).1)

end GeneralZ

namespace GeneralZ
open Polynomial

/-- At most two squarefree indices can have a cyclotomic factor divisible
by the distinguished odd prime. The two possible indices differ by that prime. -/
theorem exceptional_squarefree_le_two {a z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) :
    ((a.divisors.filter Squarefree).filter
      (fun d => z ∣ ((cyclotomic (2*d) ℤ).eval (2 : ℤ)).natAbs)).card ≤ 2 := by
  let k := orderOf (2 : ZMod z)
  apply le_trans (b := ({k / 2, z*k / 2} : Finset ℕ).card) _ Finset.card_le_two
  apply Finset.card_le_card
  intro d hd
  obtain ⟨hs, hdiv⟩ := Finset.mem_filter.mp hd
  obtain ⟨_, hsq⟩ := Finset.mem_filter.mp hs
  have hd0 := hsq.ne_zero
  have hd2 : 2*d ≠ 0 := by omega
  have hk : k = (2*d) / z^((2*d).factorization z) :=
    GenericCyclo.order_of_cyclotomic (x := 2) hz hd2 hdiv
  have hprod : z^((2*d).factorization z) * k = 2*d := by
    rw [hk]
    exact Nat.ordProj_mul_ordCompl_eq_self (2*d) z
  have hnz : ¬ z ∣ 2 := by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) hd0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnz, zero_add] at hprod
  have hsmall := hsq.natFactorization_le_one z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (by omega : d.factorization z = 0 ∨ d.factorization z = 1) with h | h
  · rw [h, pow_zero, one_mul] at hprod
    exact Or.inl (by omega)
  · rw [h, pow_one] at hprod
    exact Or.inr (by omega)

/-- If the distinguished prime does not divide the exponent, only its
multiplicative order can occur, even without the squarefree restriction. -/
theorem exceptional_indices_le_one {a z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hza : ¬ z ∣ a) :
    (a.divisors.filter
      (fun d => z ∣ ((cyclotomic (2*d) ℤ).eval (2 : ℤ)).natAbs)).card ≤ 1 := by
  let k := orderOf (2 : ZMod z)
  apply le_trans (b := ({k / 2} : Finset ℕ).card) _ (by simp)
  apply Finset.card_le_card
  intro d hd
  obtain ⟨hm,hdiv⟩ := Finset.mem_filter.mp hd
  have hnz : ¬ z ∣ 2 := by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hn : ¬ z ∣ 2*d := fun h => (hz.dvd_mul.mp h).elim hnz fun h' =>
    hza (h'.trans (Nat.dvd_of_mem_divisors hm))
  have h : k = 2*d := GenericCyclo.order_of_dvd (x := 2) hz hn hdiv
  exact Finset.mem_singleton.mpr (by omega)

end GeneralZ

namespace GeneralZ

open Polynomial

/-- Each squarefree divisor of the odd exponent at two requires an
extra unit of two-adic valuation from its three-mod-four prime. There
are at most two exceptional indices when the repeated prime can supply
that residue itself. -/
theorem odd_joint_weight {a e z k : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p)
    (ha : Odd a) (he : e ≠ 0) (heven : Even e) (hk : Odd k) (hkd : k ∣ e) :
    a.divisors.card + k.divisors.card + 2^a.primeFactors.card ≤
      a + (if z ∣ 2^a+1 then 1 else 0) +
        (if z%4=3 ∧ z ∣ 2^a+1 then 2 else 0) := by
  classical
  have ha0 : a ≠ 0 := by obtain ⟨t, ht⟩ := ha; omega
  have hs (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hn : q ≠ z) (hd : q ∣ 2^a+1) :
      q ∈ P ∧ ¬ q^2 ∣ 2^a+1 := by
    exact GenericJoint.simple_prime (fun p hp => (hP p hp).1) hq h2 hn hz
      (G := (1+z^e)*(∏ p ∈ P, (p+1))) (by simpa only [mul_assoc] using E) hd
  let Q := P.filter (fun p => p%4=3)
  have h4 : ∀ p ∈ Q, 4 ∣ p+1 := by
    intro p hp
    have hx : p%4=3 := (Finset.mem_filter.mp hp).2
    omega
  have hw : P.card + Q.card ≤ a := ExponentWeight.weighted_support hP hz hz7 E (Finset.filter_subset _ _) h4
  have hbaseline := GenericJoint.joint_support hz hz7 hP E ha0 he heven ha (dvd_refl a) hk hkd
  by_cases h : z%4=3 ∧ z ∣ 2^a+1
  · let D := a.divisors.filter Squarefree
    let X := D.filter (fun d => z ∣ ((cyclotomic (2*d) ℤ).eval (2:ℤ)).natAbs)
    have hX : X.card ≤ 2 := exceptional_squarefree_le_two hz hz7
    have hS : D \ X ⊆ D := Finset.sdiff_subset
    have hgood : (D \ X).card ≤ Q.card := by
      apply squarefree_subset_support ha hS _ hs
      intro d hd
      right
      intro hx
      obtain ⟨hdD, no⟩ := Finset.mem_sdiff.mp hd
      exact no (Finset.mem_filter.mpr ⟨hdD, hx⟩)
    have hpart : (D \ X).card + X.card = D.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : X ⊆ D)
    have hDc : D.card = 2^a.primeFactors.card := squarefree_divisor_count ha0
    rw [if_pos h]
    omega
  · have hclean : z%4 ≠ 3 ∨ ¬ z ∣ 2^a+1 := by by_cases h4 : z%4=3 <;> tauto
    have hgood : 2^a.primeFactors.card ≤ Q.card := squarefree_support ha hclean hs
    rw [if_neg h]
    omega

end GeneralZ

namespace GenericJoint

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
/-- Recover the product balance of the two distinguished exponents. -/
theorem unitary_balance {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) :
    n.factorization 2 ≠ 0 ∧ n.factorization z ≠ 0 ∧
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2^(n.factorization 2)+1)*(1+z^(n.factorization z))*(∏ p ∈ P, (p+1)) =
        2^(n.factorization 2+1)*z^(n.factorization z)*∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hrz ((hu r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hzsq := ((hu z).mpr rfl).2.2
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq, hn0⟩
  exact ⟨(Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn)).ne',
    (hz.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hzmem)).ne',
    _, kernel_balance_one hn hzmem (by omega) hs⟩

/-- The joint divisor bound for the actual unitary-perfect number. -/
theorem unitary_count {n z m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz7 : 7 ≤ z) (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (heven : Even (n.factorization z)) (hm : Odd m) (hmd : m ∣ padicValNat 2 n)
    (hk : Odd k) (hkd : k ∣ n.factorization z) :
    m.divisors.card + k.divisors.card +
      (if Odd (padicValNat 2 n) then 2^(padicValNat 2 n).primeFactors.card
       else if padicValNat 2 n % 4 = 2 then 2 else 0) ≤
      padicValNat 2 n + (if z ∣ 2^(padicValNat 2 n)+1 then 1 else 0) +
      (if Odd (padicValNat 2 n) ∧ z%4=3 ∧ z ∣ 2^(padicValNat 2 n)+1 then 2 else 0) := by
  obtain ⟨ha,he,P,hP,E⟩ := unitary_balance hn hz hz7 hu
  rw [← Nat.factorization_def n Nat.prime_two] at hmd ⊢
  by_cases ho : Odd (n.factorization 2)
  · have h := GeneralZ.odd_joint_weight hz hz7 hP E ho he heven hk hkd
    have hcard := Finset.card_le_card (Nat.divisors_subset_of_dvd ha hmd)
    simp only [ho, if_true, true_and]
    omega
  · simp only [ho, if_false, false_and, Nat.add_zero]
    by_cases hclass : n.factorization 2 % 4 = 2
    · simpa only [if_pos hclass] using SharpJoint.two_mod_four hz hz7 hP E hclass he heven hm hmd hk hkd
    · simpa only [if_neg hclass, Nat.add_zero] using joint_bound hz hz7 hP E ha he heven hm hmd hk hkd

end GenericJoint

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1 ∨ (z % 3 = 2 ∧ z ∣ 2 ^ d + 1)) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ z ∣ 2^(padicValNat 2 n)+1) →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization z →
      m.divisors.card + k.divisors.card +
        (if Odd (padicValNat 2 n) then 2^(padicValNat 2 n).primeFactors.card
         else if padicValNat 2 n % 4 = 2 then 2 else 0) ≤ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1 ∨ (z % 3 = 2 ∧ z ∣ 2 ^ d + 1)) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (z ∣ 2^(padicValNat 2 n)+1) →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization z →
      m.divisors.card + k.divisors.card +
        (if Odd (padicValNat 2 n) then 2^(padicValNat 2 n).primeFactors.card
         else if padicValNat 2 n % 4 = 2 then 2 else 0) ≤ padicValNat 2 n + 1 +
          (if Odd (padicValNat 2 n) ∧ z%4=3 then 2 else 0)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn z hz hz7 hzmax hu he h7 h6 h10 h14 h20 h28 h8 h16 h4096 ho hdy
  have heven : Even (n.factorization z) := ⟨(n.factorization z)/2, by omega⟩
  by_cases hdiv : z ∣ 2^(padicValNat 2 n)+1
  · apply Nat.le_trans _ (Nat.le_max_right A B)
    apply hB n hn z hz hz7 hzmax hu he h7 h6 h10 h14 h20 h28 h8 h16 h4096 ho hdy hdiv
    intro m k hm hmd hk hkd
    simpa only [hdiv, if_true, and_true] using GenericJoint.unitary_count hn hz hz7 hu heven hm hmd hk hkd
  · apply Nat.le_trans _ (Nat.le_max_left A B)
    apply hA n hn z hz hz7 hzmax hu he h7 h6 h10 h14 h20 h28 h8 h16 h4096 ho hdy hdiv
    intro m k hm hmd hk hkd
    simpa only [hdiv, if_false, and_false, Nat.add_zero] using GenericJoint.unitary_count hn hz hz7 hu heven hm hmd hk hkd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

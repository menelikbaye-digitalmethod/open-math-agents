import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1
import Mathlib

/-! The neighboring fourth-power factors cannot be pure powers of five above the cutoff. -/

namespace OMA.SmoothGermain

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.omega

private theorem exponential_gap (e : ℕ) (he : 6 ≤ e) : 180*e^2 < 5^e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (5:ℕ) k]
    calc
      _ ≤ 5*(180*k^2) := by nlinarith
      _ < _ := by simpa only [mul_comm (5^k:ℕ) 5] using Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 5)

private theorem limited_power {u v r t e : ℕ} (hr : r = 2^u*3^v) (hv : 0 < v)
    (hr0 : 0 < r) (ht : t ≤ r+1) (he : 0 < e)
    (heq : 5^e = 2*r*t+1) : r ≤ 30 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have odd_eq : ((5:ZMod 3)^e) = 1 := by
    have h := congrArg (fun q : ℕ => (q : ZMod 3)) heq
    push_cast at h
    simpa [hr, show (3:ZMod 3)=0 by decide, zero_pow hv.ne'] using h
  have even_e : Even e := by
    rcases Nat.even_or_odd e with heven | hodd
    · exact heven
    · rw [show (5:ZMod 3)=-(1:ZMod 3) by decide,hodd.neg_pow,one_pow] at odd_eq
      exact False.elim ((by decide : -(1:ZMod 3) ≠ 1) odd_eq)
  have nn : (5:ℕ)^e-1 ≠ 0 := by
    have h : 1 < (5:ℕ)^e := one_lt_pow₀ (by decide) he.ne'
    omega
  have dv2 : 2^(u+1) ∣ 5^e-1 := by
    refine ⟨3^v*t,?_⟩
    rw [heq,Nat.add_sub_cancel,hr,pow_succ]
    ring
  have v2 := padicValNat.pow_two_sub_one (x:=5) (by decide) (by decide) he.ne' even_e
  have v2small : padicValNat 2 6 = 1 ∧ padicValNat 2 4 = 2 := by decide +kernel
  norm_num only at v2
  rw [v2small.1,v2small.2] at v2
  have bound2 := (padicValNat_dvd_iff_le nn).1 dv2
  have dvE2 : 2^(u-1) ∣ e := (padicValNat_dvd_iff_le he.ne').2 (by omega)
  have dv3 : 3^v ∣ 5^e-1 := by
    refine ⟨2*2^u*t,?_⟩
    rw [heq,Nat.add_sub_cancel,hr]
    ring
  obtain ⟨k,hk⟩ := even_e
  have hk0 : k ≠ 0 := by omega
  have exp25 : (5:ℕ)^e = 25^k := by rw [hk,← two_mul,pow_mul]; norm_num
  have v3 : padicValNat 3 (25^k-1) = 1+padicValNat 3 k := by
    have h := padicValNat.pow_sub_pow (p:=3) (x:=25) (y:=1)
      (by decide) (by decide) (by decide) (by decide) hk0
    have small : padicValNat 3 24 = 1 := by decide +kernel
    simpa only [one_pow,show (25:ℕ)-1=24 by decide,small] using h
  have bound3 := (padicValNat_dvd_iff_le nn).1 dv3
  rw [exp25,v3] at bound3
  have dvK3 : 3^(v-1) ∣ k := (padicValNat_dvd_iff_le hk0).2 (by omega)
  have dvE3 : 3^(v-1) ∣ e := dvK3.trans (by rw [hk]; exact dvd_add dvd_rfl dvd_rfl)
  have cop : (2^(u-1)).Coprime (3^(v-1)) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have product := Nat.le_of_dvd he (cop.mul_dvd_of_dvd_of_dvd dvE2 dvE3)
  have uBound : 2^u ≤ 2*2^(u-1) := by
    cases u with
    | zero => decide
    | succ u => simp [pow_succ,mul_comm]
  have vExact : 3^v = 3*3^(v-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ v by omega),pow_succ']
  have small_r : r ≤ 6*e := by
    calc
      _ = 2^u*3^v := hr
      _ ≤ (2*2^(u-1))*(3*3^(v-1)) := Nat.mul_le_mul uBound vExact.le
      _ = 6*(2^(u-1)*3^(v-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ product
  have maxTerm : 2*r*t+1 ≤ 5*r^2 := by
    have main := Nat.mul_le_mul_left (2*r) ht
    nlinarith
  have upper : (5:ℕ)^e ≤ 180*e^2 := by
    calc
      _ ≤ 5*r^2 := heq.trans_le maxTerm
      _ ≤ 5*(6*e)^2 := Nat.mul_le_mul_left _ (pow_le_pow_left' small_r 2)
      _ = _ := by ring
  have e_small : e < 6 := by
    by_contra! h
    exact (not_lt_of_ge upper) (exponential_gap e h)
  omega

private theorem product_formula (r : ℕ) (hr : 0 < r) :
    (2*r*(r-1)+1)*(2*r*(r+1)+1) = 4*r^4+1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

private theorem difference_formula (r : ℕ) (hr : 0 < r) :
    2*r*(r+1)+1 = (2*r*(r-1)+1) + 4*r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

private theorem factors_coprime (r : ℕ) (hr : 0 < r) :
    Nat.Coprime (2*r*(r-1)+1) (2*r*(r+1)+1) := by
  by_contra hn
  obtain ⟨q,hq,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hd : q ∣ 4*r := by
    simpa only [difference_formula r hr,Nat.add_sub_cancel_left] using Nat.dvd_sub h₂ h₁
  have hdiv : q ∣ 2*r := by
    rcases hq.dvd_mul.mp hd with d4|dr
    · have h : q ∣ (2:ℕ)^2 := d4
      exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _
    · exact dvd_mul_of_dvd_right dr _
  have hbad : q ∣ 1 := by
    simpa only [Nat.add_sub_cancel_left] using (Nat.dvd_sub h₂ (dvd_mul_of_dvd_left hdiv (r+1)))
  exact hq.not_dvd_one hbad

private theorem five_divides (u v : ℕ) :
    5 ∣ 4*(2^u*3^v)^4+1 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have r0 : ((2:ZMod 5)^u*(3:ZMod 5)^v) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
  have r4 := ZMod.pow_card_sub_one_eq_one r0
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [show (5:ℕ)-1=4 by decide] at r4
  rw [r4]
  decide

private theorem factor_enough {r t u v : ℕ} (hr : r = 2^u*3^v) (hv : 0 < v) (large : 30 < r)
    (ht0 : 0 < t) (ht : t ≤ r+1) (h5 : 5 ∣ 2*r*t+1) :
    2 ≤ ω (2*r*t+1) := by
  have r0 : 0 < r := by omega
  have bound : 1 < 2*r*t+1 := by
    have p : 0 < 2*r*t := by positivity
    omega
  have positive := ArithmeticFunction.cardDistinctFactors_pos.mpr bound
  by_contra! h
  have one : ω (2*r*t+1) = 1 := by omega
  obtain ⟨p,e,hp,he,hpow⟩ := (isPrimePow_nat_iff _).mp
    (ArithmeticFunction.cardDistinctFactors_eq_one_iff.mp one)
  have pp : p=5 :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp
      (Nat.prime_five.dvd_of_dvd_pow (hpow ▸ h5)) |>.symm
  subst p
  exact (not_le_of_gt large) (limited_power hr hv r0 ht (by omega) hpow)

theorem three_factors {r u v : ℕ} (hr : r = 2^u*3^v) (hv : 0 < v) (large : 30 < r) :
    3 ≤ ω (4*r^4+1) := by
  have pos : 0 < r := by omega
  have left_pos : 1 < 2*r*(r-1)+1 := by
    have hs : 0 < r-1 := by omega
    have hp : 0 < 2*r*(r-1) := by positivity
    omega
  have right_pos : 1 < 2*r*(r+1)+1 := by
    have hp : 0 < 2*r*(r+1) := by positivity
    omega
  have div : 5 ∣ (2*r*(r-1)+1)*(2*r*(r+1)+1) := by
    rw [product_formula r pos,hr]
    exact five_divides u v
  rw [← product_formula r pos,ArithmeticFunction.cardDistinctFactors_mul (factors_coprime r pos)]
  rcases Nat.prime_five.dvd_mul.mp div with h|h
  · have cut := factor_enough hr hv large (show 0<r-1 by omega) (show r-1≤r+1 by omega) h
    have other := ArithmeticFunction.cardDistinctFactors_pos.mpr right_pos
    omega
  · have cut := factor_enough hr hv large (show 0<r+1 by omega) le_rfl h
    have other := ArithmeticFunction.cardDistinctFactors_pos.mpr left_pos
    omega

theorem window :
    ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → M = 2 ^ a * 3 ^ b → a % 4 = 2 → b % 4 = 0 →
      ∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m := by
  filter_upwards [eventually_ge_atTop (3240001 : ℕ)] with M hM a b _ha hb hMa ha4 hb4
  obtain ⟨u,hu⟩ : ∃ u : ℕ, a=u*4+2 := ⟨a/4,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v : ℕ, b=v*4 := ⟨b/4,by omega⟩
  let r := 2^u * 3^v
  have equality : M = 4*r^4 := by
    rw [hMa,hu,hv,pow_add,pow_mul,pow_mul]
    simp [r,mul_pow]
    ring
  have big : 30 < r := by
    by_contra! h
    have hbnd := Nat.mul_le_mul_left 4 (pow_le_pow_left' h 4)
    norm_num at hbnd
    omega
  exact ⟨M+1,mem_Ico.mpr ⟨by omega,by omega⟩,by
    rw [equality]
    exact three_factors (rfl : r = _) (by omega) big⟩

end OMA.SmoothGermain

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1.H2 := OMA.SmoothGermain.window
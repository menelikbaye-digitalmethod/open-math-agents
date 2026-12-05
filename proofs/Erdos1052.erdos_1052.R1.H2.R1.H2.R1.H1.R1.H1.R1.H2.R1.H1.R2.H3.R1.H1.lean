import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! # Local restrictions in dyadic valuation seven -/

section

/- Classification and mutual exclusion of the two additional small simple primes in #44122.H3. -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

def fixed : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}

def weight (p : ℕ) : ℚ := (1 + (p : ℚ)) / p

theorem product_simple_le_two {n : ℕ} (hn : IsUnitaryPerfect n) {X : Finset ℕ}
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) :
    ∏ p ∈ X, weight p ≤ 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  let W : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  have hW (p : ℕ) (hp : p ∈ n.primeFactors) : 1 ≤ W p := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    apply (le_div_iff₀ (pow_pos hp0 _)).2
    simp
  have num : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have den : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have bal : ∏ p ∈ n.primeFactors, W p = 2 := by
    dsimp [W]
    rw [Finset.prod_div_distrib, num, den]
    exact mul_div_cancel_right₀ 2 (by exact_mod_cast hn0)
  have sub : X ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hx p hp).1, (hx p hp).2.1, hn0⟩
  calc
    ∏ p ∈ X, weight p = ∏ p ∈ X, W p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [W, weight, (hx p hp).2.2]
    _ ≤ ∏ p ∈ n.primeFactors, W p := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p hp => le_trans zero_le_one (hW p (sub hp))) (fun p hp _ => hW p hp)
    _ = 2 := bal

theorem small_simple {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q)
    (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ n) (hsmall : p < 25000) :
    n.factorization p = 1 := by
  have h0 : n ≠ 0 := hn.2.ne'
  have hpos := hp.factorization_pos_of_dvd h0 hd
  have hlt : ¬ 2 ≤ n.factorization p := by
    intro h
    exact (Nat.not_le_of_gt hsmall) (hmin p ((hS p).2 ⟨hp, hne,
      (hp.pow_dvd_iff_le_factorization h0).2 h⟩))
  omega


theorem extra_product {n : ℕ} {S X : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ p ∈ fixed, p ∣ n)
    (hdis : Disjoint fixed X)
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) :
    ∏ p ∈ X, weight p ≤ 4398379319617 / 4398046511104 := by
  have cert : ∀ p ∈ fixed, p.Prime ∧ p ≠ 2 ∧ p < 25000 := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have eval : ∏ p ∈ fixed, weight p = 8796093022208 / 4398379319617 := by decide +kernel
  have all_simple : ∀ p ∈ fixed ∪ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hf | he
    · obtain ⟨hpr, hodd, hlt⟩ := cert p hf
      exact ⟨hpr, hfixed p hf, small_simple hn hS hmin hpr hodd (hfixed p hf) hlt⟩
    · exact hx p he
  have h := product_simple_le_two hn all_simple
  rw [Finset.prod_union hdis, eval] at h
  linarith

theorem linear_count {X : Finset ℕ} {y : ℕ} (hy : 0 < y)
    (hx : ∀ p ∈ X, 0 < p ∧ p ≤ y) :
    1 + (X.card : ℚ) / y ≤ ∏ p ∈ X, weight p := by
  classical
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  induction X using Finset.induction_on with
  | empty => simp
  | @insert p X hp ih =>
    have hs := hx p (Finset.mem_insert_self _ _)
    have hpq : (0 : ℚ) < p := by exact_mod_cast hs.1
    have hpy : (p : ℚ) ≤ y := by exact_mod_cast hs.2
    have hw : 1 + 1 / (y : ℚ) ≤ weight p := by
      unfold weight
      field_simp
      linarith
    have htail := ih (fun r hr => hx r (Finset.mem_insert_of_mem hr))
    have hcard : (0 : ℚ) ≤ X.card := by positivity
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (1 + 1 / (y : ℚ)) * (1 + (X.card : ℚ) / y) := by
        field_simp
        nlinarith
      _ ≤ weight p * ∏ r ∈ X, weight r :=
        mul_le_mul hw htail (by positivity) (by unfold weight; positivity)

theorem count_bound {n y : ℕ} {S X : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ p ∈ fixed, p ∣ n)
    (hdis : Disjoint fixed X) (hy : 0 < y)
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ p ≤ y) :
    4398046511104 * X.card ≤ 332808513 * y := by
  have h := extra_product hn hS hmin hfixed hdis
    (fun p hp => ⟨(hx p hp).1, (hx p hp).2.1, (hx p hp).2.2.1⟩)
  have hl := linear_count hy (fun p hp => ⟨(hx p hp).1.pos, (hx p hp).2.2.2⟩)
  have hrat := le_trans hl h
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  have result : (4398046511104 : ℚ) * X.card ≤ 332808513 * y := by
    field_simp at hrat
    linarith
  exact_mod_cast result

theorem prime_gap {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ n) (hout : p ∉ fixed) :
    13215 ≤ p := by
  by_contra! hsmall
  have hs := small_simple hn hS hmin hp hne hd (by omega)
  have dis : Disjoint fixed {p} := Finset.disjoint_singleton_right.mpr hout
  have h := count_bound (X := {p}) hn hS hmin hfixed dis hp.pos
    (by simpa only [Finset.mem_singleton, forall_eq] using
      (show p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ p ≤ p from ⟨hp, hd, hs, le_rfl⟩))
  simp only [Finset.card_singleton, Nat.mul_one] at h
  omega

theorem at_most_one {n : ℕ} {S X : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (hdis : Disjoint fixed X) (hx : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p < 25000) :
    X.card ≤ 1 := by
  have h := count_bound (y := 24999) hn hS hmin hfixed hdis (by decide)
    (fun p hp => by
      obtain ⟨pr, ne, dvd, lt⟩ := hx p hp
      exact ⟨pr, dvd, small_simple hn hS hmin pr ne dvd lt, by omega⟩)
  omega

end OMA.Large128.Mass

namespace OMA.Large128.SimpleComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem component {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (qp : q.Prime) (q2 : q≠2)
    (div : q∣1+p^n.factorization p) : q∣n := by
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
  have all : q∣2*n := prod_eq_two_mul h ▸
    div.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) pm)
  exact (qp.dvd_mul.mp all).resolve_left (fun x => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp x))

theorem collision {n p s c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (sp : s.Prime) (sn : s∣n) (distinct : p≠s)
    (cp : c.Prime) (c2 : c≠2)
    (dc : c∣1+p^n.factorization p) (ds : c∣1+s^n.factorization s) : c^2∣n := by
  have sub : ({p,s} : Finset ℕ) ⊆ n.primeFactors := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
    · obtain rfl := Finset.mem_singleton.mp m
      exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  have two := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair distinct,prod_eq_two_mul h] at two
  have sq : c^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul dc ds).trans two
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp dv).symm)).symm
  exact (cop.pow_left 2).dvd_of_dvd_mul_left sq

end OMA.Large128.SimpleComponents

namespace OMA.Large128.LowSupport

open Finset Mass
open OMA.Large128.SimpleComponents (component collision)

private def free : Finset ℕ := {223,607,3967,8191,16381,19423}
private def saturated : Finset ℕ := {3,5,7,19,31}

private theorem half_bound {r c : ℕ} (rp : r.Prime) (r2 : r≠2) (cp : c.Prime)
    (c2 : c≠2) (div : c∣r+1) : 2*c≤r+1 := by
  have even : 2∣r+1 := by have := Nat.odd_iff.mp (rp.odd_of_ne_two r2); omega
  have cop : (2:ℕ).Coprime c :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun d =>
      c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp d).symm)
  exact Nat.le_of_dvd (Nat.succ_pos _) (cop.mul_dvd_of_dvd_of_dvd even div)

private theorem possibilities : ∀ k : Fin 16, ∀v∈insert 1 free,
    13215≤2^k.val*v-1 → 2^k.val*v-1<50000 → (2^k.val*v-1).Prime →
    2^k.val*v-1=16381 ∨ 2^k.val*v-1=19423 := by
  have table : ∀k : Fin 16, ∀v∈insert 1 free,
      let r := 2^k.val*v-1
      13215≤r → r<50000 → r≠16381 → r≠19423 →
        ∃d∈({2,3,5,7,17,181} : Finset ℕ), 1<d ∧ d<r ∧ d∣r := by decide +kernel
  intro k v vm lo hi pr
  by_contra! off
  obtain ⟨d,_,one,less,dv⟩ := table k v vm lo hi off.1 off.2
  rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega

private theorem narrow {r : ℕ} (rp : r.Prime) (lo : 13215≤r) (hi : r<50000)
    (support : ∀c, c.Prime → c≠2 → c∣r+1 → c∈free) : r=16381 ∨ r=19423 := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : r+1≠0)
  have vd : v∣r+1 := ⟨2^k,eq.trans (Nat.mul_comm _ _)⟩
  have pos : 0<v := by
    by_contra! bad
    have zero : v=0 := by omega
    simp [zero] at odd
  have ko : k≠0 := by
    rintro rfl
    simp only [pow_zero,one_mul] at eq
    have o := Nat.odd_iff.mp odd
    have rr := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
    omega
  have twok : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have two_v : 2*v ≤ r+1 := eq ▸ Nat.mul_le_mul_right v twok
  have vk : 2^k ≤ r+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨v,eq⟩
  have kr : k<16 := by
    by_contra! large
    have step : (2:ℕ)^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) large
    norm_num at step
    omega
  have free_factor (p : ℕ) (pp : p.Prime) (pd : p∣v) : p∈free := by
    have off : p≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd)
    exact support p pp off (pd.trans vd)
  have floor (p : ℕ) (m : p∈free) : 223≤p :=
    (by decide +kernel : ∀p∈free,223≤p) p m
  have values : v∈insert 1 free := by
    by_cases one : v=1
    · simp [one]
    obtain ⟨p,pp,div⟩ := Nat.exists_prime_and_dvd one
    have pm := free_factor p pp div
    obtain ⟨z,zv⟩ := div
    by_cases z1 : z=1
    · have v_eq : v=p := by simpa [z1] using zv
      rw [v_eq]; exact Finset.mem_insert_of_mem pm
    obtain ⟨q,qp,qz⟩ := Nat.exists_prime_and_dvd z1
    have zd : z∣v := ⟨p,zv.trans (Nat.mul_comm _ _)⟩
    have qm := free_factor q qp (qz.trans zd)
    have zdpos : 0<z := by
      by_contra! bad
      have zero : z=0 := by omega
      rw [zero,mul_zero] at zv
      omega
    have bound := Nat.mul_le_mul (floor p pm) ((floor q qm).trans (Nat.le_of_dvd zdpos qz))
    omega
  have rew : 2^k*v-1=r := by omega
  have candidates := possibilities ⟨k,kr⟩ v values
  specialize candidates (by simpa only [rew] using lo) (by simpa only [rew] using hi)
    (by simpa only [rew] using rp)
  simpa only [rew] using candidates

private theorem narrow_simple {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (rp : r.Prime) (rd : r∣n) (er : n.factorization r=1) (low : 13215≤r) (hi : r<50000)
    (previous : ∀c, c.Prime → c≠2 → c∣n → c∣r+1 → c∈Mass.fixed ∨ c=16381 ∨ c=19423) :
    r=16381 ∨ r=19423 := by
  apply narrow rp low hi
  intro c cp c2 cd
  have cc : c∣1+r^n.factorization r := by simpa [er,Nat.add_comm] using cd
  have cn := component hn rp rd cp c2 cc
  have known : c∈Mass.fixed ∨ c=16381 ∨ c=19423 := previous c cp c2 cn cd
  have cs : c∉saturated := by
    intro sat
    have donors : ∀x∈saturated, ∃s∈Mass.fixed,s≠2 ∧ s<13215 ∧ x∣s+1 := by decide +kernel
    obtain ⟨s,ms,s2,sl,d⟩ := donors c sat
    have sp : s.Prime := by
      simp only [Mass.fixed,Finset.mem_insert,Finset.mem_singleton] at ms
      rcases ms with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have es := Mass.small_simple hn hS hmin sp s2 (hf s ms) (by omega)
    have ds : c∣1+s^n.factorization s := by simpa [es,Nat.add_comm] using d
    have sq := collision hn rp rd sp (hf s ms) (by omega) cp c2 cc ds
    have bottom := hmin c ((hS c).mpr ⟨cp,c2,sq⟩)
    have bound := (by decide +kernel : ∀x∈saturated,x≤31) c sat
    omega
  rcases known with m|rfl|rfl
  · exact (by decide +kernel : ∀x∈Mass.fixed,x∉saturated → x∈free) c m cs
  · decide
  · decide

/-- Every odd prime divisor below 25000 is either forced in #44122.H3
or one of the two possible additional simple primes. -/
theorem below_25000 {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (rp : r.Prime) (r2 : r≠2) (rd : r∣n) (hi : r<25000) :
    r∈Mass.fixed ∨ r=16381 ∨ r=19423 := by
  by_cases fm : r∈Mass.fixed
  · exact Or.inl fm
  have low := Mass.prime_gap hn hS hmin hf rp r2 rd fm
  refine Or.inr (narrow_simple hn hS hmin hf rp rd (Mass.small_simple hn hS hmin rp r2 rd hi)
    low (by omega) ?_)
  intro c cp c2 cn cd
  have half := half_bound rp r2 cp c2 cd
  refine Or.inl ?_
  by_contra missing
  have gap := Mass.prime_gap hn hS hmin hf cp c2 cn missing
  omega

/-- The same list exhausts all *simple* odd prime divisors below 50000. -/
theorem simple_below_50000 {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (rp : r.Prime) (r2 : r≠2) (rd : r∣n) (er : n.factorization r=1) (hi : r<50000) :
    r∈Mass.fixed ∨ r=16381 ∨ r=19423 := by
  by_cases fm : r∈Mass.fixed
  · exact Or.inl fm
  refine Or.inr (narrow_simple hn hS hmin hf rp rd er (Mass.prime_gap hn hS hmin hf rp r2 rd fm) hi ?_)
  intro c cp c2 cn cd
  have half := half_bound rp r2 cp c2 cd
  have ne25 : c≠25000 := by rintro rfl; exact (by norm_num : ¬(25000:ℕ).Prime) cp
  exact below_25000 hn hS hmin hf cp c2 cn (by omega)

end OMA.Large128.LowSupport

namespace OMA.Large128.Official

/-- Every simple odd prime below 50000 is on this list. At most one of the two
additional primes can divide the same unitary-perfect number. -/
theorem structural {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p)
    (hfixed : ∀p∈({3,5,7,19,31,223,607,3967,8191}:Finset ℕ),p∣n) :
    (∀r : ℕ, r.Prime → r≠2 → r∣n → n.factorization r=1 → r<50000 →
      r∈({3,5,7,19,31,223,607,3967,8191,16381,19423}:Finset ℕ)) ∧
      ¬(16381∣n ∧ 19423∣n) := by
  constructor
  · intro r pr r2 rn e small
    rcases LowSupport.simple_below_50000 hn hS hmin hfixed pr r2 rn e small with m|rfl|rfl
    · exact (by decide +kernel :
        Mass.fixed ⊆ ({3,5,7,19,31,223,607,3967,8191,16381,19423}:Finset ℕ)) m
    · decide
    · decide
  · rintro ⟨d1,d2⟩
    have dis : Disjoint Mass.fixed ({16381,19423}:Finset ℕ) := by decide +kernel
    have count := Mass.at_most_one hn hS hmin hfixed dis (by
      intro p m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨by norm_num,by decide,d1,by decide⟩
      · obtain rfl := Finset.mem_singleton.mp m
        exact ⟨by norm_num,by decide,d2,by decide⟩)
    have two : ({16381,19423}:Finset ℕ).card=2 := by decide
    omega


end OMA.Large128.Official

end

section

/- # Contribution from the repeated odd primes and the remaining ordinary primes -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

def component (n p : ℕ) : ℚ :=
  (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p

def extras (n : ℕ) (S : Finset ℕ) : Finset ℕ := (n.primeFactors.erase 2 \ S) \ fixed

theorem product_interpolation {X : Finset ℕ} (g : ℕ → ℚ) {t : ℚ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hg : ∀ p ∈ X, 0 ≤ g p) :
    ∏ p ∈ X, (1 + t * g p) ≤ 1 + t * ((∏ p ∈ X, (1 + g p)) - 1) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert p X hp ih =>
    have hgp := hg p (Finset.mem_insert_self _ _)
    have hrest (r : ℕ) (hr : r ∈ X) := hg r (Finset.mem_insert_of_mem hr)
    have hP : 1 ≤ ∏ r ∈ X, (1 + g r) := Finset.one_le_prod
      (fun r hr => by linarith [hrest r hr])
    have cross := mul_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) hgp)
      (sub_nonneg.mpr hP)
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    calc
      _ ≤ (1 + t * g p) * (1 + t * ((∏ r ∈ X, (1 + g r)) - 1)) :=
        mul_le_mul_of_nonneg_left (ih hrest) (by positivity)
      _ ≤ _ := by nlinarith only [cross]

theorem component_eq {n p : ℕ} (hp : 0 < p) :
    component n p = 1 + 1 / (p : ℚ) ^ n.factorization p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  unfold component
  field_simp
  ring

theorem repeated_upper {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hy : ∏ p ∈ S, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000) :
    ∏ p ∈ S, component n p ≤ 1 + 1 / 625000000 := by
  have hg (p : ℕ) (_ : p ∈ S) : 0 ≤ 5 / (p : ℚ) := by positivity
  have loc (p : ℕ) (hp : p ∈ S) :
      component n p ≤ 1 + (1 / 125000 : ℚ) * (5 / p) := by
    obtain ⟨pr, _, dvd⟩ := (hS p).1 hp
    have he := (pr.pow_dvd_iff_le_factorization hn.2.ne').1 dvd
    have hq : (25000 : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpos : (0 : ℚ) < p := by linarith
    have pw : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p :=
      pow_le_pow_right₀ (by linarith) he
    rw [component_eq pr.pos]
    calc
      _ ≤ 1 + 1 / (p : ℚ) ^ 2 := by gcongr
      _ ≤ _ := by field_simp; nlinarith
  have first := Finset.prod_le_prod (fun p (_ : p ∈ S) => by unfold component; positivity) loc
  have second := product_interpolation (X := S) (fun p => 5 / (p : ℚ))
    (t := 1 / 125000) (by norm_num) (by norm_num) hg
  exact le_trans first (le_trans second (by linarith))

theorem extras_balance {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (h2 : 2 ∣ n) :
    component n 2 * (∏ p ∈ S, component n p) *
        (8796093022208 / 4398379319617) * (∏ p ∈ extras n S, weight p) = 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have num : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have den : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have total : ∏ p ∈ n.primeFactors, component n p = 2 := by
    unfold component
    rw [Finset.prod_div_distrib, num, den]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast hn0)
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have subS : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨pr, ne, dvd⟩ := (hS p).1 hp
    exact Finset.mem_erase.mpr ⟨ne, Nat.mem_primeFactors.mpr ⟨pr,
      dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) dvd, hn0⟩⟩
  have cert : ∀ p ∈ fixed, p.Prime ∧ p ≠ 2 ∧ p < 25000 := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have subF : fixed ⊆ n.primeFactors.erase 2 \ S := by
    intro p hp
    obtain ⟨pr, ne, lt⟩ := cert p hp
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne,
      Nat.mem_primeFactors.mpr ⟨pr, hfixed p hp, hn0⟩⟩, fun m => (not_le_of_gt lt) (hmin p m)⟩
  have one (p : ℕ) (hp : p ∈ n.primeFactors.erase 2 \ S) : component n p = weight p := by
    obtain ⟨he, hs⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ne, hnmem⟩ := Finset.mem_erase.mp he
    obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hnmem
    have pos := pr.factorization_pos_of_dvd hn0 dvd
    have e : n.factorization p = 1 := by
      by_contra h
      exact hs ((hS p).2 ⟨pr, ne, (pr.pow_dvd_iff_le_factorization hn0).2 (by omega)⟩)
    simp [component, weight, e]
  have eval : ∏ p ∈ fixed, weight p = 8796093022208 / 4398379319617 := by decide +kernel
  have hF : ∏ p ∈ fixed, component n p = 8796093022208 / 4398379319617 :=
    (Finset.prod_congr rfl (fun p hp => one p (subF hp))).trans eval
  have hX : ∏ p ∈ extras n S, component n p = ∏ p ∈ extras n S, weight p :=
    Finset.prod_congr rfl (fun p hp => one p (Finset.mem_sdiff.mp hp).1)
  rw [← Finset.mul_prod_erase _ _ htwo, ← Finset.prod_sdiff subS, ← Finset.prod_sdiff subF, hF] at total
  change (∏ p ∈ (n.primeFactors.erase 2 \ S) \ fixed, component n p) = _ at hX
  rw [hX] at total
  linarith only [total]

theorem lower_extras {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (h128 : 128 ≤ padicValNat 2 n) (hy : ∏ p ∈ S, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000) :
    1000075670 / 1000000000 ≤ ∏ p ∈ extras n S, weight p := by
  have h2 := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 128) h128)
  have hb := extras_balance hn hS hmin hfixed h2
  have two : component n 2 ≤ 1 + 1 / (2 : ℚ) ^ 128 := by
    have he : 128 ≤ n.factorization 2 := (n.factorization_def Nat.prime_two).symm ▸ h128
    have pw : (2 : ℚ)^128 ≤ 2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) he
    rw [component_eq (by decide : 0 < 2)]
    push_cast
    gcongr
  have sr := repeated_upper hn hS hmin hy
  have x0 : 0 ≤ ∏ p ∈ extras n S, weight p := Finset.prod_nonneg (by
    intro p hp
    unfold weight
    positivity)
  have s0 : 0 ≤ ∏ p ∈ S, component n p := Finset.prod_nonneg (by
    intro p hp
    unfold component
    positivity)
  have hs := mul_le_mul two sr s0 (by norm_num)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (by norm_num : (0 : ℚ) ≤ 8796093022208 / 4398379319617)) x0
  rw [hb] at hm
  norm_num at hm ⊢
  linarith

end OMA.Large128.Mass

end

section

/- Prime-power components and collisions in a unitary-perfect number. -/
namespace OMA.ElevenIndexPairs
open OMA.Large128.SimpleComponents (component collision)
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)



end OMA.ElevenIndexPairs

end

section

/- Divisibility restrictions on the odd index in the 128 modulo 256 branch of #44122. -/
namespace OMA.ElevenIndexPairs
open OMA.Large128.SimpleComponents (component collision)

open Finset

def smallPrimes : Finset ℕ := {2,3,5,7,19,31,223,607,3967}
def suppliers : Finset ℕ := {5,19,223,607,3967}

structure Row where
  index : ℕ
  prime : ℕ
  charge : ℕ
deriving DecidableEq

/-- The charge either cannot divide n, or already divides the successor of a distinct simple prime. -/
def Checks (w : Row) : Prop :=
  w.prime≠2 ∧ w.prime∣2^(128*w.index)+1 ∧
  w.charge.Prime ∧ w.charge≠2 ∧ w.charge<5057 ∧ w.charge∣w.prime+1 ∧
  (w.charge∉smallPrimes ∨ ∃ s∈suppliers, w.prime≠s ∧ w.charge∣s+1)

instance (w : Row) : Decidable (Checks w) := by unfold Checks; infer_instance

def Valid (w : Row) : Prop := w.prime.Prime ∧ Checks w

structure Data (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  floor : ∀z∈S, 25000≤z
  small : ∀q : ℕ, q.Prime → q∣n → q<5057 → q∈smallPrimes
  fixed : ∀s∈suppliers, s.Prime ∧ s∣n ∧ s<25000 ∧ s≠2
  residue : padicValNat 2 n % 256 = 128

private theorem simple {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (pn : p∣n) (p2 : p≠2) (off : p∉S) : n.factorization p=1 := by
  have low : 1≤n.factorization p :=
    (pp.pow_dvd_iff_le_factorization D.perfect.2.ne').mp (by simpa using pn)
  have high : ¬2≤n.factorization p := fun z =>
    off ((D.kernel p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization D.perfect.2.ne').mpr z⟩)
  omega

/-- A residue witness whose index divides a/128 forces an actual repeated prime in n. -/
theorem forced {n : ℕ} {S : Finset ℕ} (D : Data n S) {w : Row} (valid : Valid w)
    (dv : w.index ∣ padicValNat 2 n/128) : w.prime∈S := by
  obtain ⟨pp,p2,seed,cp,c2,small,charge,bad⟩ := valid
  have a8 := D.residue
  let u := padicValNat 2 n/128
  have hu : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have au : padicValNat 2 n=128*u := by dsimp [u]; omega
  have h2 : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  obtain ⟨k,eq⟩ := dv
  have eq' : u = w.index*k := eq
  have odd := (Nat.odd_mul.mp (eq' ▸ hu : Odd (w.index*k))).2
  have next := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^(128*w.index)) 1
  have root : w.prime∣2^padicValNat 2 n+1 := by
    rw [au,eq',←Nat.mul_assoc,pow_mul]
    exact seed.trans (by simpa only [one_pow] using next)
  have pm := component D.perfect Nat.prime_two h2 pp p2 (by
    rw [Nat.factorization_def n Nat.prime_two,Nat.add_comm]; exact root)
  by_contra off
  have ep := simple D pp pm p2 off
  have atP : w.charge∣1+w.prime^n.factorization w.prime := by simpa [ep,Nat.add_comm] using charge
  rcases bad with missing|⟨s,mem,ne,cs⟩
  · exact missing (D.small _ cp (component D.perfect pp pm cp c2 atP) small)
  · obtain ⟨sp,sn,low,s2⟩ := D.fixed s mem
    have os : s∉S := fun m => (Nat.not_le_of_lt low) (D.floor s m)
    have es := simple D sp sn s2 os
    have atS : w.charge∣1+s^n.factorization s := by simpa [es,Nat.add_comm] using cs
    have sq := collision D.perfect pp pm sp sn ne cp c2 atP atS
    have lower := D.floor _ ((D.kernel _).mpr ⟨cp,c2,sq⟩)
    omega

def sources : Finset Row := [
  ⟨15,7681,23⟩, ⟨7,10753,19⟩, ⟨9,18433,13⟩, ⟨19,19457,3⟩,
  ⟨51,26113,11⟩, ⟨71,36353,3⟩, ⟨89,45569,3⟩, ⟨101,51713,3⟩,
  ⟨23,70657,7⟩, ⟨149,76289,3⟩, ⟨59,211457,3⟩, ⟨143,219649,5⟩,
  ⟨11,444929,3⟩, ⟨87,534529,5⟩].toFinset

set_option maxRecDepth 16384 in
private theorem certified : ∀w∈sources, Valid w := by
  have data : ∀w∈sources, Checks w := by decide +kernel
  intro w hw
  refine ⟨?_,data w hw⟩
  simp only [sources, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

def kernelPrimes (k : ℕ) : Finset ℕ :=
  (sources.filter fun w => w.index∣k).image Row.prime

/-- Any divisor with excessive total product is excluded, including composite divisors
beyond the finite list below. -/
theorem product_sieve {n k : ℕ} {S : Finset ℕ} (D : Data n S)
    (cap : (∏z∈S,(1+5/(z:ℚ)))≤5001/5000)
    (excess : 5001/5000 < ∏q∈kernelPrimes k,(1+5/(q:ℚ))) :
    ¬k∣padicValNat 2 n/128 := by
  intro km
  have sub : kernelPrimes k ⊆ S := by
    intro q hq
    obtain ⟨w,m,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨m,dk⟩ := Finset.mem_filter.mp m
    exact forced D (certified w m) (dk.trans km)
  have mono : (∏q∈kernelPrimes k,(1+5/(q:ℚ))) ≤ ∏q∈S,(1+5/(q:ℚ)) := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro q _; positivity
    · intro q _ _
      have nonneg : 0≤5/(q:ℚ) := by positivity
      linarith
  exact (not_lt_of_ge (mono.trans cap)) excess

/-- The divisibility-minimal obstructions obtained by combining these fourteen sources. -/
def indices : Finset ℕ := [
  7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,
  10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,
  11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset

set_option maxRecDepth 16384 in
private theorem excesses : ∀k∈indices, 5001/5000 < ∏q∈kernelPrimes k,(1+5/(q:ℚ)) := by
  decide +kernel

/-- Direct specialization to the hypotheses of #44122.H3. -/
theorem h3_indices {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (d5 : 5∣n) (d19 : 19∣n)
    (small : ∀q : ℕ, q.Prime → q∣n → q<5057 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967)
    (d223 : 223∣n) (d607 : 607∣n) (d3967 : 3967∣n)
    (cap : (∏z∈S,(1+5/(z:ℚ)))≤5001/5000) (floor : ∀z∈S,25000≤z)
    (residue : padicValNat 2 n % 256=128) :
    ∀k∈indices, ¬k∣padicValNat 2 n/128 := by
  have known (p : ℕ) (m : p∈suppliers) : p.Prime ∧ p<25000 ∧ p≠2 := by
    simp only [suppliers,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> norm_num
  refine fun k mk => product_sieve (n:=n) (S:=S) ⟨h,hS,floor,?_,?_,residue⟩ cap (excesses k mk)
  · intro q qp qn lt
    simpa only [smallPrimes,Finset.mem_insert,Finset.mem_singleton] using small q qp qn lt
  · intro p m
    obtain ⟨pp,lo,p2⟩ := known p m
    refine ⟨pp,?_,lo,p2⟩
    simp only [suppliers,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> assumption

end OMA.ElevenIndexPairs

end

section

/- The second Fermat cofactor in the 128 modulo 256 branch of #44122.H3.
The prime Q=5704689200685129054721 divides the dyadic source and belongs to
the repeated odd prime support. Write s for the two-adic valuation of its
exponent. Either s=3, s=4, s=8, or s≥10. Each of the three low alternatives
forces further kernel primes, with explicit divisibility of their exponents.
The seven base inputs and the literal full H3 implication are both provided. -/

/- Binary Lucas certificates for primes forced by the second factor of F7. -/

namespace OMA.Large128Pow
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

end OMA.Large128Pow

namespace OMA.Large128Lucas
open OMA.Large128Pow

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)


end OMA.Large128Lucas



namespace OMA.Large128Certs

open OMA.Large128Lucas

theorem c2 : Nat.Prime 2 := by norm_num

theorem c3 : Nat.Prime 3 := by norm_num

theorem c5 : Nat.Prime 5 := by norm_num

theorem c7 : Nat.Prime 7 := by norm_num

theorem c11 : Nat.Prime 11 := by norm_num

theorem c13 : Nat.Prime 13 := by norm_num

theorem c17 : Nat.Prime 17 := by norm_num

theorem c31 : Nat.Prime 31 := by norm_num

theorem c37 : Nat.Prime 37 := by norm_num

theorem c47 : Nat.Prime 47 := by norm_num

theorem c59 : Nat.Prime 59 := by norm_num

theorem c139 : Nat.Prime 139 := by norm_num

theorem c167 : Nat.Prime 167 := by norm_num

theorem c283 : Nat.Prime 283 := by norm_num

theorem c389 : Nat.Prime 389 := by norm_num

theorem c1783 : Nat.Prime 1783 := by norm_num

theorem c2203 : Nat.Prime 2203 := by norm_num

theorem c2711 : Nat.Prime 2711 := by norm_num

theorem c12497 : Nat.Prime 12497 := by norm_num

theorem c92849 : Nat.Prime 92849 := by norm_num

set_option maxRecDepth 32768 in
theorem c225601 : Nat.Prime 225601 := by
  apply certify 225601 7 18 [2,2,2,2,2,2,3,5,5,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,3,5,5,47]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=47 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c47
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c994501 : Nat.Prime 994501 := by
  apply certify 994501 2 20 [2,2,3,3,5,5,5,13,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,3,3,5,5,5,13,17]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=13 ∨ q=17 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c13
    · exact c17
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c2429057 : Nat.Prime 2429057 := by
  apply certify 2429057 3 22 [2,2,2,2,2,2,2,7,2711] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,7,2711]:List ℕ), q=2 ∨ q=7 ∨ q=2711 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c2711
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c6939437 : Nat.Prime 6939437 := by
  apply certify 6939437 2 23 [2,2,7,139,1783] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,7,139,1783]:List ℕ), q=2 ∨ q=7 ∨ q=139 ∨ q=1783 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c139
    · exact c1783
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c31382963 : Nat.Prime 31382963 := by
  apply certify 31382963 2 25 [2,13,13,92849] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,13,13,92849]:List ℕ), q=2 ∨ q=13 ∨ q=92849 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c13
    · exact c92849
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c55515497 : Nat.Prime 55515497 := by
  apply certify 55515497 3 26 [2,2,2,6939437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,6939437]:List ℕ), q=2 ∨ q=6939437 := by decide +kernel
    rcases h q hq with rfl|rfl
    · exact c2
    · exact c6939437
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c59932673 : Nat.Prime 59932673 := by
  apply certify 59932673 3 26 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,31,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,31,59]:List ℕ), q=2 ∨ q=31 ∨ q=59 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c31
    · exact c59
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c84546817 : Nat.Prime 84546817 := by
  apply certify 84546817 7 27 [2,2,2,2,2,2,2,2,3,283,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,3,283,389]:List ℕ), q=2 ∨ q=3 ∨ q=283 ∨ q=389 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c283
    · exact c389
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c169093633 : Nat.Prime 169093633 := by
  apply certify 169093633 5 28 [2,2,2,2,2,2,2,2,2,3,283,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,3,283,389]:List ℕ), q=2 ∨ q=3 ∨ q=283 ∨ q=389 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c283
    · exact c389
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c902404001 : Nat.Prime 902404001 := by
  apply certify 902404001 3 30 [2,2,2,2,2,5,5,5,225601] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,5,5,5,225601]:List ℕ), q=2 ∨ q=5 ∨ q=225601 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c225601
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c1471861481 : Nat.Prime 1471861481 := by
  apply certify 1471861481 3 31 [2,2,2,5,37,994501] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,5,37,994501]:List ℕ), q=2 ∨ q=5 ∨ q=37 ∨ q=994501 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c37
    · exact c994501
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c733803839347 : Nat.Prime 733803839347 := by
  apply certify 733803839347 2 40 [2,3,2203,55515497] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,3,2203,55515497]:List ℕ), q=2 ∨ q=3 ∨ q=2203 ∨ q=55515497 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c2203
    · exact c55515497
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c4072970629036927147729 : Nat.Prime 4072970629036927147729 := by
  apply certify 4072970629036927147729 7 72 [2,2,2,2,3,11,167,31382963,1471861481] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,3,11,167,31382963,1471861481]:List ℕ), q=2 ∨ q=3 ∨ q=11 ∨ q=167 ∨ q=31382963 ∨ q=1471861481 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c11
    · exact c167
    · exact c31382963
    · exact c1471861481
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply certify 5704689200685129054721 21 73 [2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,12497,733803839347] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,12497,733803839347]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=12497 ∨ q=733803839347 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c12497
    · exact c733803839347
  · decide +kernel

end OMA.Large128Certs

/- Consequences of the actual unitary divisor product in the 128 modulo 256 branch. -/
namespace OMA.Large128
open Finset OMA.Large128Certs

abbrev Q : ℕ := 5704689200685129054721
abbrev Kernel (n : ℕ) (S : Finset ℕ) := ∀ p : ℕ, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
abbrev Floor (S : Finset ℕ) := ∀ p∈S, 25000≤p
abbrev Listed (p : ℕ) := p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967
abbrev Small (n : ℕ) := ∀p:ℕ, p.Prime → p∣n → p<5057 → Listed p
abbrev valuation (n p : ℕ) := padicValNat 2 (n.factorization p)

theorem divides_component {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (bp : b.Prime) (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (cd : c∣b^n.factorization b+1) : c∣n := by
  have bm := Nat.mem_primeFactors.mpr ⟨bp,bn,h.2.ne'⟩
  have dv : c∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun p:ℕ => 1+p^n.factorization p) bm)
    simpa only [Nat.add_comm] using cd
  exact (cp.dvd_mul.mp dv).resolve_left fun d => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp d)

private theorem nonsquare {n p : ℕ} {S : Finset ℕ} (hs : Kernel n S) (floor : Floor S)
    (pp : p.Prime) (p2 : p≠2) (low : p<25000) : ¬p^2∣n :=
  fun d => (not_le_of_gt low) (floor p ((hs p).mpr ⟨pp,p2,d⟩))

theorem small_exponent {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (pp : p.Prime) (p2 : p≠2) (dp : p∣n) (low : p<25000) :
    n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd h.2.ne' dp
  have ns := nonsquare hs floor pp p2 low
  have nb : ¬2≤n.factorization p := fun e => ns ((pp.pow_dvd_iff_le_factorization h.2.ne').mpr e)
  omega

theorem even_member {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (pp : p.Prime) (p2 : p≠2) (dp : p∣n) (ev : Even (n.factorization p)) : p∈S := by
  have pos := pp.factorization_pos_of_dvd h.2.ne' dp
  obtain ⟨k,hk⟩ := ev
  exact (hs p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

private theorem dyadic_index {e : ℕ} (ep : 0<e) :
    ∃u : ℕ, Odd u ∧ e=2^(padicValNat 2 e)*u := by
  let u := e/2^(e.factorization 2)
  have nu : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two ep.ne'
  have eq : 2^(e.factorization 2)*u=e := Nat.ordProj_mul_ordCompl_eq_self e 2
  exact ⟨u,Nat.odd_iff.mpr (by omega),by simpa only [Nat.factorization_def _ Nat.prime_two] using eq.symm⟩

theorem dyadic_divisor {b e : ℕ} (ep : 0<e) : b^(2^(padicValNat 2 e))+1∣b^e+1 := by
  obtain ⟨u,odd,eq⟩ := dyadic_index ep
  have d := odd.nat_add_dvd_pow_add_pow (b^(2^(padicValNat 2 e))) 1
  rwa [one_pow,←pow_mul,←eq] at d

theorem phase_divisor {n b c s : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (phase : valuation n b=s)
    (fd : c∣b^(2^s)+1) : c∣n := by
  have d := dyadic_divisor (b:=b) (bp.factorization_pos_of_dvd h.2.ne' bn)
  change b^(2^(valuation n b))+1∣b^(n.factorization b)+1 at d
  rw [phase] at d
  exact divides_component h bp bn cp c2 (fd.trans d)

theorem low_obstruction {n b c s : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bp : b.Prime) (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (low : c<5057) (off : ¬Listed c)
    (fd : c∣b^(2^s)+1) : valuation n b≠s :=
  fun phase => off (small c cp (phase_divisor h bp bn cp c2 phase fd) low)

theorem shifted_simple_impossible {n b c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (bp : b.Prime) (b2 : b≠2)
    (below : b<25000) (cp : c.Prime) (c2 : c≠2) (low : c<5057) (off : ¬Listed c)
    (step : c∣b+1) : ¬b∣n := by
  intro bn
  have e := small_exponent h hs floor bp b2 bn below
  exact off (small c cp (divides_component h bp bn cp c2 (by simpa only [e,pow_one] using step)) low)

private theorem odd_shift {b e c : ℕ} (odd : Odd e) (d : c∣b+1) : c∣b^e+1 :=
  d.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow b 1)

theorem even_forbidden {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (off : ¬c∣n) (step : c∣b+1) :
    Even (n.factorization b) := by
  rcases Nat.even_or_odd (n.factorization b) with ev|odd
  · exact ev
  · exact (off (divides_component h bp bn cp c2 (odd_shift odd step))).elim

theorem even_paid {n b f c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (bp : b.Prime) (bn : b∣n)
    (fp : f.Prime) (f2 : f≠2) (fn' : f∣n) (flow : f<25000) (bf : b≠f)
    (cp : c.Prime) (c2 : c≠2) (clow : c<25000) (cb : c∣b+1) (cf : c∣f+1) :
    Even (n.factorization b) := by
  rcases Nat.even_or_odd (n.factorization b) with ev|odd
  · exact ev
  exfalso
  have one := small_exponent h hs floor fp f2 fn' flow
  have left : c∣1+b^n.factorization b := by simpa only [Nat.add_comm] using odd_shift odd cb
  have right : c∣1+f^n.factorization f := by simpa only [one,pow_one,Nat.add_comm] using cf
  have sub : ({b,f}:Finset ℕ)⊆n.primeFactors := by
    intro p mem
    rcases Finset.mem_insert.mp mem with rfl|mem
    · exact Nat.mem_primeFactors.mpr ⟨bp,bn,h.2.ne'⟩
    · have e := Finset.mem_singleton.mp mem
      exact e ▸ Nat.mem_primeFactors.mpr ⟨fp,fn',h.2.ne'⟩
  have dv : (∏p∈({b,f}:Finset ℕ), (1+p^n.factorization p))∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  rw [Finset.prod_pair bf] at dv
  have twice : c^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul left right).trans dv
  have cop : (c^2).Coprime 2 := (Nat.coprime_pow_left_iff (by decide : 0<2) c 2).mpr
    (cp.coprime_iff_not_dvd.mpr fun dc => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp dc))
  exact nonsquare hs floor cp c2 clow (cop.dvd_of_dvd_mul_left twice)

end OMA.Large128

/- Dyadic valuation restrictions for Q and its forced prime successors. -/
namespace OMA.Large128
open OMA.Large128Certs

private theorem val_pos {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime) (bn : b∣n)
    (ev : Even (n.factorization b)) : 1≤valuation n b := by
  have ep := bp.factorization_pos_of_dvd h.2.ne' bn
  have positive : 0<valuation n b := by
    simpa only [valuation,Nat.factorization_def _ Nat.prime_two] using
      Nat.prime_two.factorization_pos_of_dvd ep.ne' ev.two_dvd
  omega

private theorem pow_dvd_of_val {n b k : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (bn : b∣n) (lb : k≤valuation n b) : 2^k∣n.factorization b := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (bp.factorization_pos_of_dvd h.2.ne' bn).ne').mpr
  simpa only [Nat.factorization_def _ Nat.prime_two] using lb

theorem base_valuation {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (qn : Q∣n) (ev : Even (n.factorization Q)) :
    8∣n.factorization Q ∧
    (valuation n Q=3 ∨ valuation n Q=4 ∨ valuation n Q=8 ∨ 10≤valuation n Q) := by
  have lo := val_pos h c5704689200685129054721 qn ev
  have h1 := low_obstruction (s:=1) h small c5704689200685129054721 qn (by norm_num : Nat.Prime 277) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := low_obstruction (s:=2) h small c5704689200685129054721 qn (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  have h6 := low_obstruction (s:=6) h small c5704689200685129054721 qn (by norm_num : Nat.Prime 769) (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 := low_obstruction (s:=7) h small c5704689200685129054721 qn (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide) (by decide +kernel)
  have n11329 := shifted_simple_impossible h hs floor small (by norm_num : Nat.Prime 11329) (by decide) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide)
  have h5 : valuation n Q≠5 := fun e => n11329 (phase_divisor h c5704689200685129054721 qn (by norm_num) (by decide) e (by decide +kernel))
  have n13313 := shifted_simple_impossible h hs floor small (by norm_num : Nat.Prime 13313) (by decide) (by decide) (by norm_num : Nat.Prime 317) (by decide) (by decide) (by decide) (by decide)
  have h9 : valuation n Q≠9 := fun e => n13313 (phase_divisor h c5704689200685129054721 qn (by norm_num) (by decide) e (by decide +kernel))
  dsimp only [Q] at *
  exact ⟨pow_dvd_of_val h c5704689200685129054721 qn (by omega : 3≤valuation n 5704689200685129054721),by omega⟩

private theorem base4072970629036927147729 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 4072970629036927147729∣n) (ev : Even (n.factorization 4072970629036927147729)) : 4∣n.factorization 4072970629036927147729 := by
  have lo := val_pos h c4072970629036927147729 bn ev
  have h1 := low_obstruction (s:=1) h small c4072970629036927147729 bn (by norm_num : Nat.Prime 733) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=2) h c4072970629036927147729 bn (by omega)

private theorem base2429057 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 2429057∣n) (ev : Even (n.factorization 2429057)) : 256∣n.factorization 2429057 := by
  have lo := val_pos h c2429057 bn ev
  have h1 := low_obstruction (s:=1) h small c2429057 bn (by norm_num : Nat.Prime 29) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := low_obstruction (s:=2) h small c2429057 bn (by norm_num : Nat.Prime 4993) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := low_obstruction (s:=3) h small c2429057 bn (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 := low_obstruction (s:=4) h small c2429057 bn (by norm_num : Nat.Prime 2273) (by decide) (by decide) (by decide) (by decide +kernel)
  have h5 := low_obstruction (s:=5) h small c2429057 bn (by norm_num : Nat.Prime 641) (by decide) (by decide) (by decide) (by decide +kernel)
  have h6 := low_obstruction (s:=6) h small c2429057 bn (by norm_num : Nat.Prime 1409) (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 := low_obstruction (s:=7) h small c2429057 bn (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=8) h c2429057 bn (by omega)

private theorem base902404001 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 902404001∣n) (ev : Even (n.factorization 902404001)) : 4∣n.factorization 902404001 := by
  have lo := val_pos h c902404001 bn ev
  have h1 := low_obstruction (s:=1) h small c902404001 bn (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=2) h c902404001 bn (by omega)

private theorem base59932673 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 59932673∣n) (ev : Even (n.factorization 59932673)) : 4∣n.factorization 59932673 := by
  have lo := val_pos h c59932673 bn ev
  have h1 := low_obstruction (s:=1) h small c59932673 bn (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=2) h c59932673 bn (by omega)

private theorem base169093633 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 169093633∣n) (ev : Even (n.factorization 169093633)) : 16∣n.factorization 169093633 := by
  have lo := val_pos h c169093633 bn ev
  have h1 := low_obstruction (s:=1) h small c169093633 bn (by norm_num : Nat.Prime 613) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := low_obstruction (s:=2) h small c169093633 bn (by norm_num : Nat.Prime 73) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := low_obstruction (s:=3) h small c169093633 bn (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=4) h c169093633 bn (by omega)

private theorem base84546817 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 84546817∣n) (ev : Even (n.factorization 84546817)) : 32∣n.factorization 84546817 := by
  have lo := val_pos h c84546817 bn ev
  have h1 := low_obstruction (s:=1) h small c84546817 bn (by norm_num : Nat.Prime 2161) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := low_obstruction (s:=2) h small c84546817 bn (by norm_num : Nat.Prime 1481) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := low_obstruction (s:=3) h small c84546817 bn (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 := low_obstruction (s:=4) h small c84546817 bn (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=5) h c84546817 bn (by omega)

private theorem phase_four_169093633 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (bn : 169093633∣n) :
    valuation n 169093633≠4 := by
  intro phase
  have step {b c : ℕ} (bp : b.Prime) (b2 : b≠2) (low : b<25000) (dv : b∣n)
      (cp : c.Prime) (c2 : c≠2) (cd : c∣b+1) : c∣n := by
    have one := small_exponent h hs floor bp b2 dv low
    exact divides_component h bp dv cp c2 (by simpa only [one,pow_one] using cd)
  have d1 := phase_divisor h c169093633 bn (by norm_num : Nat.Prime 24481) (by decide) phase (by decide +kernel)
  have d2 := step (by norm_num) (by decide) (by decide) d1 (by norm_num : Nat.Prime 12241) (by decide) (by decide)
  have d3 := step (by norm_num) (by decide) (by decide) d2 (by norm_num : Nat.Prime 6121) (by decide) (by decide)
  have d4 := step (by norm_num) (by decide) (by decide) d3 (by norm_num : Nat.Prime 3061) (by decide) (by decide)
  exact (by decide : ¬Listed 3061) (small 3061 (by norm_num) d4 (by decide))

theorem third_phase {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (small : Small n) (qn : Q∣n) (e : valuation n Q=3) :
    4072970629036927147729∈S ∧ 4∣n.factorization 4072970629036927147729 := by
  have bn := phase_divisor h c5704689200685129054721 qn c4072970629036927147729
    (by decide) e (by decide +kernel)
  have bad : ¬37∣n := fun d => (by decide : ¬Listed 37) (small 37 (by norm_num) d (by decide))
  have ev := even_forbidden h c4072970629036927147729 bn (by norm_num : Nat.Prime 37) (by decide) bad (by decide)
  exact ⟨even_member h hs c4072970629036927147729 (by decide) bn ev,base4072970629036927147729 h small bn ev⟩

theorem fourth_phase {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (fiv : 5∣n) (qn : Q∣n) (e : valuation n Q=4) :
    2429057∈S ∧ 256∣n.factorization 2429057 ∧ 902404001∈S ∧ 4∣n.factorization 902404001 := by
  have an := phase_divisor h c5704689200685129054721 qn c2429057 (by decide) e (by decide +kernel)
  have bn := phase_divisor h c5704689200685129054721 qn c902404001 (by decide) e (by decide +kernel)
  have ae := even_paid h hs floor c2429057 an (by norm_num : Nat.Prime 5) (by decide) fiv (by decide)
    (by decide) Nat.prime_three (by decide) (by decide) (by decide) (by decide)
  have be := even_paid h hs floor c902404001 bn (by norm_num : Nat.Prime 5) (by decide) fiv (by decide)
    (by decide) Nat.prime_three (by decide) (by decide) (by decide) (by decide)
  exact ⟨even_member h hs c2429057 (by decide) an ae,base2429057 h small an ae,
    even_member h hs c902404001 (by decide) bn be,base902404001 h small bn be⟩

theorem eighth_phase {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (qn : Q∣n) (e : valuation n Q=8) :
    59932673∈S ∧ 4∣n.factorization 59932673 ∧ 169093633∣n ∧
    ((169093633∈S ∧ 32∣n.factorization 169093633) ∨ (84546817∈S ∧ 32∣n.factorization 84546817)) := by
  have an := phase_divisor h c5704689200685129054721 qn c59932673 (by decide) e (by decide +kernel)
  have bn := phase_divisor h c5704689200685129054721 qn c169093633 (by decide) e (by decide +kernel)
  have bad : ¬37∣n := fun d => (by decide : ¬Listed 37) (small 37 (by norm_num) d (by decide))
  have ae := even_forbidden h c59932673 an (by norm_num : Nat.Prime 37) (by decide) bad (by decide)
  refine ⟨even_member h hs c59932673 (by decide) an ae,base59932673 h small an ae,bn,?_⟩
  rcases Nat.even_or_odd (n.factorization 169093633) with be|bo
  · have div16 : 2^4∣n.factorization 169093633 := base169093633 h small bn be
    have lb : 4≤valuation n 169093633 := by
      simpa only [valuation,Nat.factorization_def _ Nat.prime_two] using
        (Nat.prime_two.pow_dvd_iff_le_factorization (c169093633.factorization_pos_of_dvd h.2.ne' bn).ne').mp div16
    have off := phase_four_169093633 h hs floor small bn
    exact Or.inl ⟨even_member h hs c169093633 (by decide) bn be,pow_dvd_of_val (k:=5) h c169093633 bn (by omega)⟩
  · have induced : 84546817∣169093633^n.factorization 169093633+1 :=
      (show 84546817∣169093633+1 by decide).trans
        (by simpa only [one_pow] using bo.nat_add_dvd_pow_add_pow (169093633:ℕ) 1)
    have cn := divides_component h c169093633 bn c84546817 (by decide) induced
    have nb := shifted_simple_impossible h hs floor small (by norm_num : Nat.Prime 6301)
      (by decide) (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide) (by decide)
    have ce := even_forbidden h c84546817 cn (by norm_num : Nat.Prime 6301) (by decide) nb (by decide)
    exact Or.inr ⟨even_member h hs c84546817 (by decide) cn ce,base84546817 h small cn ce⟩

end OMA.Large128

/- A third distinct repeated prime in the eighth dyadic phase. -/
namespace OMA.Large128
open OMA.Large128Certs

private theorem prime_two_mod_three (n : ℕ) (rem : n%3=2) :
    ∃r:ℕ, r.Prime ∧ r∣n ∧ r%3=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    by_cases good : p%3=2
    · exact ⟨p,pp,pd,good⟩
    obtain ⟨k,hk⟩ := pd
    have kp : 0<k := by
      by_contra! zero
      have e : k=0 := by omega
      simp [e] at hk
      omega
    have lt : k<n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt kp
    have kr : k%3=2 := by
      rw [hk,Nat.mul_mod] at rem
      rcases (show p%3=0 ∨ p%3=1 by omega) with m|m
      · simp [m] at rem
      · simp only [m,one_mul,Nat.mod_mod] at rem
        exact rem
    obtain ⟨r,rp,rk,mod⟩ := ih k lt kr
    exact ⟨r,rp,rk.trans ⟨p,by rw [hk,mul_comm]⟩,mod⟩

private def eighthRemainder : ℕ := (Q^256+1)/(2*59932673*169093633)
private def eighthKnown : ℕ := 2*5*59649589127497217*Q*59932673*169093633*84546817

set_option maxRecDepth 65536 in
private theorem remainder_certificate :
    eighthRemainder∣Q^256+1 ∧ eighthRemainder%3=2 ∧ eighthRemainder.Coprime eighthKnown := by
  decide +kernel

private theorem eighth_order {r : ℕ} (rp : r.Prime) (large : 2<r) (rd : r∣Q^256+1) :
    512∣r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  have neg : (Q : ZMod r)^(2^8:ℕ) = -1 := by
    have z : ((Q^256+1:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr rd
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have ne : (-1:ZMod r)≠1 := by
    intro eq
    have two : ((2:ℕ):ZMod r)=0 := by
      have : (2:ZMod r)=0 := by linear_combination -eq
      exact_mod_cast this
    exact (by omega : ¬r≤2) (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 r).mp two))
  have ord : orderOf (Q:ZMod r) = 2^(8+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=8) (by rw [neg]; exact ne) (by rw [pow_succ,pow_mul,neg]; norm_num)
  have nz : (Q:ZMod r)≠0 := fun eq => by
    rw [eq,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have dvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dvd
  exact dvd

/-- After both named phase-eight factors have been extracted, an additional
repeated prime lies in the residue class 1025 modulo 1536. -/
theorem additional_eighth_prime {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (five : 5∣n) (qn : Q∣n) (phase : valuation n Q=8) :
    ∃r∈S, r.Prime ∧ 25601≤r ∧ r%1536=1025 ∧
      r∉({59649589127497217,Q,59932673,169093633,84546817}:Finset ℕ) ∧
      Even (n.factorization r) := by
  obtain ⟨divisor,rem,coprime⟩ := remainder_certificate
  obtain ⟨r,rp,rd,mod⟩ := prime_two_mod_three eighthRemainder rem
  have excluded : ¬r∣eighthKnown := rp.coprime_iff_not_dvd.mp (coprime.coprime_dvd_left rd)
  have r2 : r≠2 := by rintro rfl; exact excluded (by decide +kernel)
  have r5 : r≠5 := by rintro rfl; exact excluded (by decide +kernel)
  have fd := rd.trans divisor
  have rn := phase_divisor h c5704689200685129054721 qn rp r2 phase fd
  have ev := even_paid h hs floor rp rn (by norm_num : Nat.Prime 5) (by decide) five (by decide) r5
    Nat.prime_three (by decide) (by decide) (by omega) (by decide)
  have member := even_member h hs rp r2 rn ev
  have outside : r∉({59649589127497217,Q,59932673,169093633,84546817}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl) <;> exact excluded (by decide +kernel)
  have lb := floor r member
  have order := eighth_order rp (by omega) fd
  rcases order with ⟨k,hk⟩
  have residue : r%1536=1025 := by omega
  exact ⟨r,member,rp,by omega,residue,outside,ev⟩

end OMA.Large128

/- The second prime factor of F7 in the literal #44122.H3 equations. -/
namespace OMA.Large128
open Finset OMA.Large128Certs

structure Profile (n : ℕ) (S : Finset ℕ) : Prop where
  source : Q∣2^(padicValNat 2 n)+1
  divides : Q∣n
  member : Q∈S
  positive : 0<n.factorization Q
  even : Even (n.factorization Q)
  eight : 8∣n.factorization Q
  dyadicDivisor : Q^(2^(valuation n Q))+1∣Q^n.factorization Q+1
  cases : valuation n Q=3 ∨ valuation n Q=4 ∨ valuation n Q=8 ∨ 10≤valuation n Q
  third : valuation n Q=3 → 4072970629036927147729∈S ∧ 4∣n.factorization 4072970629036927147729
  fourth : valuation n Q=4 → 2429057∈S ∧ 256∣n.factorization 2429057 ∧
    902404001∈S ∧ 4∣n.factorization 902404001
  eighth : valuation n Q=8 → 59932673∈S ∧ 4∣n.factorization 59932673 ∧ 169093633∣n ∧
    ((169093633∈S ∧ 32∣n.factorization 169093633) ∨ (84546817∈S ∧ 32∣n.factorization 84546817))

  extraEighth : valuation n Q=8 → ∃r∈S, r.Prime ∧ 25601≤r ∧ r%1536=1025 ∧
    r∉({59649589127497217,Q,59932673,169093633,84546817}:Finset ℕ) ∧ Even (n.factorization r)

/-- Only seven of the literal H3 hypotheses are needed for these restrictions. -/
theorem actual {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : Kernel n S)
    (floor : Floor S) (small : Small n) (five : 5∣n) (p223 : 223∣n)
    (phase : padicValNat 2 n%256=128) : Profile n S := by
  let a := padicValNat 2 n
  have eq : a=128*(2*(a/256)+1) := by change a%256=128 at phase; omega
  have odd : Odd (2*(a/256)+1) := ⟨a/256,rfl⟩
  have seed128 : 2^128+1∣2^a+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((2:ℕ)^128) 1
  have source : Q∣2^a+1 := (show Q∣2^128+1 from ⟨59649589127497217,by decide⟩).trans seed128
  have evn : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  have qn := divides_component h Nat.prime_two evn c5704689200685129054721 (by decide)
    (by simpa only [Nat.factorization_def _ Nat.prime_two] using source)
  have qe := even_paid h hs floor c5704689200685129054721 qn (by norm_num : Nat.Prime 223)
    (by decide) p223 (by decide) (by decide) (by norm_num : Nat.Prime 7)
    (by decide) (by decide) (by decide) (by decide)
  have qm := even_member h hs c5704689200685129054721 (by decide) qn qe
  have qp := c5704689200685129054721.factorization_pos_of_dvd h.2.ne' qn
  have ⟨eight,cases⟩ := base_valuation h hs floor small qn qe
  exact ⟨source,qn,qm,qp,qe,eight,dyadic_divisor qp,cases,third_phase h hs small qn,
    fourth_phase h hs floor small five qn,eighth_phase h hs floor small qn,
    additional_eighth_prime h hs floor five qn⟩


end OMA.Large128

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1.H1 := by
  intro n S
  dsimp only
  intro hn hS hmin fd small thin phase
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  have fixedD : ∀p∈F, p∣n := fd
  have five := fixedD 5 (by decide)
  have p223 := fixedD 223 (by decide)
  have q := OMA.Large128.actual hn hS hmin small five p223 phase
  obtain ⟨low, apart⟩ := OMA.Large128.Official.structural hn hS hmin fd
  have idx := OMA.ElevenIndexPairs.h3_indices hn hS five (fixedD 19 (by decide)) small p223
    (fixedD 607 (by decide)) (fixedD 3967 (by decide)) thin hmin phase
  have h128 : 128 ≤ padicValNat 2 n := by omega
  have lo := OMA.Large128.Mass.lower_extras hn hS hmin fd h128 thin
  let X := OMA.Large128.Mass.extras n S
  have dis : Disjoint OMA.Large128.Mass.fixed X := by
    exact Finset.disjoint_left.mpr (fun p fp xp => (Finset.mem_sdiff.mp xp).2 fp)
  have simple : ∀p∈X, p.Prime ∧ p∣n ∧ n.factorization p=1 := by
    intro p m
    obtain ⟨mp,_⟩ := Finset.mem_sdiff.mp m
    obtain ⟨me,ms⟩ := Finset.mem_sdiff.mp mp
    obtain ⟨ne,mn⟩ := Finset.mem_erase.mp me
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mn
    have he := pr.factorization_pos_of_dvd hn.2.ne' dv
    refine ⟨pr,dv,?_⟩
    by_contra neq
    exact ms ((hS p).2 ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)
  have up := OMA.Large128.Mass.extra_product hn hS hmin fd dis simple
  refine ⟨⟨?_,apart⟩,q.member,q.eight,q.cases,idx,lo,up⟩
  have incl : ({3,5,7,19,31,223,607,3967,8191,16381,19423}:Finset ℕ) ⊆
      insert 16381 (insert 19423 F) := by decide +kernel
  exact fun r pr ne dv e lt => incl (low r pr ne dv e lt)

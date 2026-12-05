import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1

/-! # Ordinary divisibility failures and shared repeated suppliers

In the 19423 branch an ordinary prime that receives a repeated prime
exclusively can be charged to that repeated prime exactly once. All other
recipients are counted by the shared-supplier term. The physical
normalization also bounds the repeated support, controls the least
ordinary prime and resolves every bounded ordinary support. -/

noncomputable section

/- The positive 19423 alternative of #59037.H4. In addition to the two small
ordinary-support and mass lemmas from the parent reductions (SimpleMass,
Large128Tools, Large128SmallSupport, OddMass, SupportCount), this source
contains the two-prime exclusion, the injective repeated-set bound, and
the options for the smallest remaining prime. All numeric tests are kernel checked. -/


noncomputable section
/- # Products of the simple prime factors in the eightfold dyadic branch -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

noncomputable def fixed : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}

noncomputable def weight (p : ℕ) : ℚ := (1 + (p : ℚ)) / p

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

theorem fixed_divides {n : ℕ} (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (h3967 : 3967 ∣ n) (h8191 : 8191 ∣ n) : ∀ p ∈ fixed, p ∣ n := by
  intro p hp
  simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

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
end

noncomputable section
/- Prime-power components and collisions in a unitary-perfect number. -/
namespace OMA.ElevenIndexPairs
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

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

end OMA.ElevenIndexPairs
end

noncomputable section
/- Classification of the possible small simple prime divisors in branch #44122.H3. -/
namespace OMA.Large128.LowSupport

open Finset Mass
open OMA.ElevenIndexPairs (component collision)

private noncomputable def free : Finset ℕ := {223,607,3967,8191,16381,19423}
private noncomputable def saturated : Finset ℕ := {3,5,7,19,31}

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

/-- There is at most one further simple prime below 50000. -/
theorem at_most_one_simple_below_50000 {n : ℕ} {S X : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (dis : Disjoint Mass.fixed X)
    (hx : ∀p∈X,p.Prime ∧ p≠2 ∧ p∣n ∧ n.factorization p=1 ∧ p<50000) : X.card≤1 := by
  apply Mass.at_most_one hn hS hmin hf dis
  intro p pm
  obtain ⟨pr,ne,dv,ex,lt⟩ := hx p pm
  refine ⟨pr,ne,dv,?_⟩
  rcases simple_below_50000 hn hS hmin hf pr ne dv ex lt with fixed|e|e
  · exact (Finset.disjoint_left.mp dis fixed pm).elim
  · omega
  · omega


end OMA.Large128.LowSupport
end

noncomputable section
/- # Contribution from the repeated odd primes and the remaining ordinary primes -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

noncomputable def component (n p : ℕ) : ℚ :=
  (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p

noncomputable def extras (n : ℕ) (S : Finset ℕ) : Finset ℕ := (n.primeFactors.erase 2 \ S) \ fixed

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

noncomputable section
/- # Minimum number of ordinary primes after the nine prescribed primes are removed -/

open scoped BigOperators
open Erdos1052

namespace OMA.Large128.Mass

private theorem no_prime_interval {r : ℕ} (pr : r.Prime) :
    ¬(68378 ≤ r ∧ r ≤ 68386) ∧ ¬(41348 ≤ r ∧ r ≤ 41350) := by
  constructor <;> rintro ⟨lo,hi⟩ <;> interval_cases r <;> norm_num at pr

theorem four_if_large {X : Finset ℕ}
    (large : ∀ p ∈ X, 50000 ≤ p)
    (lower : 1000075670 / 1000000000 ≤ ∏ p ∈ X, weight p) :
    4 ≤ X.card := by
  by_contra! few
  have up (p : ℕ) (hp : p ∈ X) : weight p ≤ (50001 / 50000 : ℚ) := by
    have h : (50000 : ℚ) ≤ p := by exact_mod_cast large p hp
    unfold weight
    field_simp
    linarith
  have b := Finset.prod_le_prod (fun p (_ : p ∈ X) => by unfold weight; positivity) up
  rw [Finset.prod_const] at b
  have c : (50001/50000 : ℚ)^X.card ≤ (50001/50000 : ℚ)^3 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [le_trans (le_trans lower b) c]

theorem three_if_small {X : Finset ℕ} {p : ℕ} (pm : p ∈ X)
    (choice : p = 16381 ∨ p = 19423) (pr : ∀r∈X, r.Prime)
    (lower : 1000075670 / 1000000000 ≤ ∏ r ∈ X, weight r)
    (upper : ∏ r ∈ X, weight r ≤ 4398379319617 / 4398046511104) : 3 ≤ X.card := by
  by_contra! few
  have erase := Finset.card_erase_of_mem pm
  rw [← Finset.mul_prod_erase _ _ pm] at lower upper
  by_cases empty : X.erase p = ∅
  · rw [empty,Finset.prod_empty,mul_one] at lower
    rcases choice with rfl | rfl <;> norm_num [weight] at lower
  · have pos : 0 < (X.erase p).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show (X.erase p).card = 1 by omega)
    have rmem : r ∈ X.erase p := hr ▸ Finset.mem_singleton_self r
    have rp := pr r (Finset.mem_erase.mp rmem).2
    have hp : (0 : ℚ) < r := by exact_mod_cast rp.pos
    rw [hr,Finset.prod_singleton] at lower upper
    have bounds := no_prime_interval rp
    rcases choice with rfl | rfl
    · norm_num [weight] at lower upper
      field_simp at lower upper
      have a : 68378 ≤ r := by
        by_contra! h
        have hh : (r : ℚ) ≤ 68377 := by exact_mod_cast (show r ≤ 68377 by omega)
        linarith
      have b : r ≤ 68386 := by
        by_contra! h
        have hh : (68387 : ℚ) ≤ r := by exact_mod_cast (show 68387 ≤ r by omega)
        linarith
      exact bounds.1 ⟨a,b⟩
    · norm_num [weight] at lower upper
      field_simp at lower upper
      have a : 41348 ≤ r := by
        by_contra! h
        have hh : (r : ℚ) ≤ 41347 := by exact_mod_cast (show r ≤ 41347 by omega)
        linarith
      have b : r ≤ 41350 := by
        by_contra! h
        have hh : (41351 : ℚ) ≤ r := by exact_mod_cast (show 41351 ≤ r by omega)
        linarith
      exact bounds.2 ⟨a,b⟩

theorem extras_card {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hmin : ∀q∈S, 25000≤q) (fd : ∀p∈fixed, p∣n)
    (ha : 128 ≤ padicValNat 2 n) (hy : ∏p∈S,(1+5/(p:ℚ)) ≤ 5001/5000) :
    3 ≤ (extras n S).card ∧
    ((¬16381∣n ∧ ¬19423∣n) → 4 ≤ (extras n S).card) := by
  let X := extras n S
  have simple (p : ℕ) (m : p ∈ X) : p.Prime ∧ p≠2 ∧ p∣n ∧ n.factorization p=1 ∧ p∉fixed := by
    obtain ⟨m, nf⟩ := Finset.mem_sdiff.mp m
    obtain ⟨m, ns⟩ := Finset.mem_sdiff.mp m
    obtain ⟨ne, m⟩ := Finset.mem_erase.mp m
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp m
    have hp := pr.factorization_pos_of_dvd hn.2.ne' dv
    refine ⟨pr,ne,dv,?_,nf⟩
    by_contra bad
    exact ns ((hS p).2 ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)
  have lo := lower_extras hn hS hmin fd ha hy
  have dis : Disjoint fixed X := Finset.disjoint_left.mpr
    (fun p pf xp => (Finset.mem_sdiff.mp xp).2 pf)
  have up := extra_product hn hS hmin fd dis (fun p m => by
    obtain ⟨pr, _, dv, e, _⟩ := simple p m
    exact ⟨pr,dv,e⟩)
  have options (p : ℕ) (m : p ∈ X) (small : p < 50000) : p=16381 ∨ p=19423 := by
    obtain ⟨pr, ne, dv, e, nf⟩ := simple p m
    exact (OMA.Large128.LowSupport.simple_below_50000 hn hS hmin fd pr ne dv e small).resolve_left nf
  have large_case (none : ∀p∈X, p≠16381 ∧ p≠19423) : 4 ≤ X.card := by
    apply four_if_large _ lo
    intro p m
    by_contra! h
    rcases options p m h with h1 | h2
    · exact (none p m).1 h1
    · exact (none p m).2 h2
  constructor
  · by_cases small : ∃p∈X, p<50000
    · obtain ⟨p,m,h⟩ := small
      exact three_if_small m (options p m h) (fun q mq => (simple q mq).1) lo up
    · push Not at small
      exact le_trans (by decide : 3 ≤ 4) (four_if_large small lo)
  · rintro ⟨n1,n2⟩
    apply large_case
    intro p m
    have d := (simple p m).2.2.1
    exact ⟨fun e => n1 (e ▸ d),fun e => n2 (e ▸ d)⟩

end OMA.Large128.Mass
end

noncomputable section
/- The exact residual mass for the 19423 branch, and the rational bounds for two primes. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass

abbrev L : ℚ := 1942446973841/1942400000000
abbrev U : ℚ := 140740892133313/140737488355328

private theorem wmono {x y : ℕ} (xp : 0 < x) (le : x ≤ y) : weight y ≤ weight x := by
  have xq : (0:ℚ) < x := by exact_mod_cast xp
  have lq : (x:ℚ) ≤ y := by exact_mod_cast le
  exact (div_le_div_iff₀ (xq.trans_le lq) xq).mpr (by nlinarith)

private theorem wprod {a b x y : ℕ} (ap : 0 < a) (bp : 0 < b) (ax : a ≤ x) (bv : b ≤ y) :
    weight x * weight y ≤ weight a * weight b :=
  mul_le_mul (wmono ap ax) (wmono bp bv) (by unfold weight; positivity) (by unfold weight; positivity)

theorem pair_bounds {q r : ℕ} (base : 50000 ≤ q) (order : q < r) (lower : L ≤ weight q*weight r) :
    q ≤ 82702 ∧ r ≤ 239044 := by
  constructor
  · by_contra! large
    have bounds := wprod (by decide : 0 < 82703) (by decide : 0 < 82703) (by omega : 82703 ≤ q) (by omega : 82703 ≤ r)
    exact (not_lt_of_ge (lower.trans bounds)) (by norm_num [weight,L])
  · by_contra! large
    have bounds := wprod (by decide : 0 < 50000) (by decide : 0 < 239045) base (by omega : 239045 ≤ r)
    exact (not_lt_of_ge (lower.trans bounds)) (by norm_num [weight,L])

private theorem weight_from_kernel {q u : ℕ} (large : 50000 ≤ q) (upos : 0 < u) (half : 2*u ≤ q+1) :
    weight q ≤ 1+(5/(u:ℚ))/9 := by
  have qpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have upos' : (0:ℚ)<u := by exact_mod_cast upos
  have small : 9*(u:ℚ) ≤ 5*q := by exact_mod_cast (show 9*u ≤ 5*q by omega)
  unfold weight
  field_simp
  nlinarith

theorem no_distinct_kernels {q r u v : ℕ} (ql : 50000 ≤ q) (rl : 50000 ≤ r)
    (up : 0 < u) (vp : 0 < v) (halfq : 2*u ≤ q+1) (halfr : 2*v ≤ r+1)
    (lower : L ≤ weight q * weight r)
    (thin : (1+5/(u:ℚ))*(1+5/(v:ℚ)) ≤ 5001/5000) : False := by
  have left := weight_from_kernel ql up halfq
  have right := weight_from_kernel rl vp halfr
  have pair := mul_le_mul left right (by unfold weight; positivity : 0 ≤ weight r) (by positivity)
  let A : ℚ := 5/u
  let B : ℚ := 5/v
  change (1+A)*(1+B) ≤ 5001/5000 at thin
  change weight q*weight r ≤ (1+A/9)*(1+B/9) at pair
  have cross : 0 ≤ A*B := by dsimp [A,B]; positivity
  have interp : (1+A/9)*(1+B/9) ≤ 1+((1+A)*(1+B)-1)/9 := by nlinarith only [cross]
  have lim := lower.trans (pair.trans interp)
  norm_num [L] at lim
  linarith

theorem near2 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : (2*q-1 ≤ r ∧ r ≤ 2*q+1)) : False := by
  have qpos := qp.pos
  have bottom : 62022 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 62021) (by omega : r ≤ 124043)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 62026 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 62027) (by decide : 0 < 124053) (by omega : 62027 ≤ q) (by omega : 124053 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem near3 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : (3*q-1 ≤ r ∧ r ≤ 3*q+2)) : False := by
  have qpos := qp.pos
  have bottom : 55130 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 55129) (by omega : r ≤ 165389)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 55134 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 55135) (by decide : 0 < 165404) (by omega : 55135 ≤ q) (by omega : 165404 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem near4 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : (4*q-1 ≤ r ∧ r ≤ 4*q+3)) : False := by
  have qpos := qp.pos
  have bottom : 51685 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 51684) (by omega : r ≤ 206739)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 51688 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 51689) (by decide : 0 < 206755) (by omega : 51689 ≤ q) (by omega : 206755 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem fixed126943 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : r=126943) : False := by
  have qpos := qp.pos
  have bottom : 61322 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 61321) (by omega : r ≤ 126943)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 61328 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 61329) (by decide : 0 < 126943) (by omega : 61329 ≤ q) (by omega : 126943 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem fixed131071 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : r=131071) : False := by
  have qpos := qp.pos
  have bottom : 60403 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 60402) (by omega : r ≤ 131071)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 60409 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 60410) (by decide : 0 < 131071) (by omega : 60410 ≤ q) (by omega : 131071 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem fixed155383 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : r=155383) : False := by
  have qpos := qp.pos
  have bottom : 56340 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 56339) (by omega : r ≤ 155383)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 56345 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 56346) (by decide : 0 < 155383) (by omega : 56346 ≤ q) (by omega : 155383 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

end OMA.Large128.With19423
end

noncomputable section
/- Ordinary successor factorizations below the pair mass cutoff. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass

noncomputable def heads : Finset ℕ := {223,3967,8191,19423}
private noncomputable def odds : Finset ℕ := {1,223,3967,8191,19423,49729}

theorem twice_dvd {r c : ℕ} (rp : r.Prime) (r2 : r≠2) (cp : c.Prime) (c2 : c≠2)
    (dv : c∣r+1) : 2*c∣r+1 := by
  have even : 2∣r+1 := by have := Nat.odd_iff.mp (rp.odd_of_ne_two r2); omega
  have cop : (2:ℕ).Coprime c := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun d => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp d).symm)
  exact cop.mul_dvd_of_dvd_of_dvd even dv

private theorem tiny_odd {v : ℕ} (positive : 0 < v) (odd : Odd v) (cap : v ≤ 119522)
    (allowed : ∀p,p.Prime → p∣v → p∈heads) : v∈odds := by
  by_cases one : v=1
  · simp [one,odds]
  obtain ⟨x,xp,xd⟩ := Nat.exists_prime_and_dvd one
  have xm := allowed x xp xd
  obtain ⟨z,eq⟩ := xd
  by_cases z1 : z=1
  · have vx : v=x := by simpa [z1] using eq
    rw [vx]
    exact (by decide : heads⊆odds) xm
  obtain ⟨y,yp,yd⟩ := Nat.exists_prime_and_dvd z1
  have zv : z∣v := ⟨x,eq.trans (mul_comm _ _)⟩
  have ym := allowed y yp (yd.trans zv)
  have zp : 0<z := by
    by_contra! h
    have zero : z=0 := by omega
    rw [zero,mul_zero] at eq
    omega
  have size : x*y ≤ 119522 := by
    have le := Nat.mul_le_mul_left x (Nat.le_of_dvd zp yd)
    omega
  have both := (by decide +kernel : ∀x∈heads,∀y∈heads,x*y≤119522 → x=223 ∧ y=223) x xm y ym size
  rcases both with ⟨rfl,rfl⟩
  obtain ⟨k,zk⟩ := yd
  have ov := Nat.odd_iff.mp odd
  have vk : v=49729 := by omega
  simp [vk,odds]

private theorem pure_table : ∀k : Fin 18, ∀v∈odds,
    let t := 2^k.val*v-1
    50000≤t → t≤239044 → t≠126943 → t≠131071 → t≠155383 →
      ∃d∈({3,5,7,271}: Finset ℕ),
        1 < d ∧ d < t ∧ d∣t := by decide +kernel

theorem pure_options {r : ℕ} (rp : r.Prime) (lo : 50000 ≤ r) (hi : r ≤ 239044)
    (support : ∀c,c.Prime → c≠2 → c∣r+1 → c∈heads) : r=126943 ∨ r=131071 ∨ r=155383 := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : r+1≠0)
  have vp : 0<v := by have := Nat.odd_iff.mp odd; omega
  have kp : k≠0 := by
    rintro rfl
    simp only [pow_zero,one_mul] at eq
    have := Nat.odd_iff.mp odd
    have := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
    omega
  have two : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have vv := Nat.mul_le_mul_right v two
  have cap : v ≤ 119522 := by omega
  have vd : v∣r+1 := ⟨2^k,eq.trans (mul_comm _ _)⟩
  have kk : k < 18 := by
    by_contra! bad
    have big : (2:ℕ)^18 ≤ 2^k := Nat.pow_le_pow_right (by decide) bad
    have le : 2^k ≤ r+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨v,eq⟩
    norm_num at big
    omega
  have vm := tiny_odd vp odd cap (fun c cp cd => support c cp (fun two => by
    subst c
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr cd)) (cd.trans vd))
  by_contra! none
  have tv : 2^k*v-1=r := by omega
  have table := pure_table ⟨k,kk⟩ v vm
  dsimp only at table
  rw [tv] at table
  obtain ⟨d,_,gt,lt,dv⟩ := table lo hi none.1 none.2.1 none.2.2
  have pair := (Nat.dvd_prime rp).mp dv
  omega

/-- One repeated prime must divide the successor of the smaller member. -/
theorem smaller_from_kernel {q u : ℕ} (ql : 50000 ≤ q) (qh : q ≤ 82702) (ul : 25000 ≤ u)
    (dv : 2*u∣q+1) : q+1=2*u := by
  obtain ⟨j,eq⟩ := dv
  by_cases zero : j=0
  · simp [zero] at eq
  by_cases one : j=1
  · simpa [one] using eq
  have le := Nat.mul_le_mul_left (2*u) (show 2 ≤ j by omega)
  omega

/-- A direct q-edge or a repeated factor shared by q+1,r+1 gives a narrow linear band. -/
theorem no_pair_link {q r : ℕ} (qp : q.Prime) (ql : 50000 ≤ q) (ord : q < r)
    (rh : r ≤ 239044) (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U)
    (link : (2*q ∣ r+1) ∨ (q+1 ∣ r+1)) : False := by
  rcases link with direct|shared
  · obtain ⟨j,eq⟩ := direct
    have max : j ≤ 2 := by
      by_contra! large
      have le := Nat.mul_le_mul_left (2*q) large
      omega
    interval_cases j
    · simp at eq
    · exact near2 qp (by omega) lower upper (by omega)
    · exact near4 qp (by omega) lower upper (by omega)
  · obtain ⟨j,eq⟩ := shared
    have max : j ≤ 4 := by
      by_contra! large
      have le := Nat.mul_le_mul_left (q+1) large
      omega
    interval_cases j
    · simp at eq
    · simp at eq; omega
    · exact near2 qp (by omega) lower upper (by omega)
    · exact near3 qp (by omega) lower upper (by omega)
    · exact near4 qp (by omega) lower upper (by omega)

end OMA.Large128.With19423
end

noncomputable section
/- The successor alternatives exhaust every possible pair in the residual mass interval. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass

theorem pair_impossible {q r : ℕ} {S : Finset ℕ} (qprime : q.Prime) (rprime : r.Prime)
    (ql : 50000 ≤ q) (order : q < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U)
    (floor : ∀s∈S,25000 ≤ s) (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000)
    (qs : ∀c,c.Prime → c≠2 → c∣q+1 → c∈heads ∨ c∈S)
    (rs : ∀c,c.Prime → c≠2 → c∣r+1 → c∈heads ∨ c=q ∨ c∈S) : False := by
  obtain ⟨qh,rh⟩ := pair_bounds ql order lower
  have rl : 50000 ≤ r := by omega
  have x : ∃u∈S,u.Prime ∧ u≠2 ∧ u∣q+1 := by
    by_contra none
    have vals := pure_options qprime ql (by omega) (fun c cp c2 dc =>
      (qs c cp c2 dc).resolve_right (fun m => none ⟨c,m,cp,c2,dc⟩))
    omega
  obtain ⟨u,um,up,u2,uq⟩ := x
  have uq2 := twice_dvd qprime (by omega) up u2 uq
  have qeq := smaller_from_kernel ql qh (floor u um) uq2
  by_cases direct : q∣r+1
  · exact no_pair_link qprime ql order rh lower upper (Or.inl (twice_dvd rprime (by omega) qprime (by omega) direct))
  by_cases kernel : ∃v∈S,v.Prime ∧ v≠2 ∧ v∣r+1
  · obtain ⟨v,vm,vp,v2,vr⟩ := kernel
    have vr2 := twice_dvd rprime (by omega) vp v2 vr
    by_cases same : u=v
    · subst v
      exact no_pair_link qprime ql order rh lower upper (Or.inr (qeq.symm ▸ vr2))
    have sub : ({u,v}:Finset ℕ)⊆S := by
      intro t mt
      rcases Finset.mem_insert.mp mt with rfl|h
      · exact um
      · rw [Finset.mem_singleton] at h
        subst t
        exact vm
    have cap := Finset.prod_le_prod_of_subset_of_one_le (f:=fun x:ℕ => 1+5/(x:ℚ)) sub
      (fun _ _ => by positivity) (fun z _ _ => by
        have non : (0:ℚ) ≤ 5/(z:ℚ) := by positivity
        linarith)
    rw [Finset.prod_pair same] at cap
    exact no_distinct_kernels ql rl up.pos vp.pos (Nat.le_of_dvd (Nat.succ_pos _) uq2)
      (Nat.le_of_dvd (Nat.succ_pos _) vr2) lower (cap.trans thin)
  · have vals := pure_options rprime rl rh (fun c cp c2 dc =>
      (rs c cp c2 dc).resolve_right (fun h => h.elim (fun eq => direct (eq ▸ dc))
        (fun m => kernel ⟨c,m,cp,c2,dc⟩)))
    rcases vals with eq|eq|eq
    · exact fixed126943 qprime rprime.pos lower upper eq
    · exact fixed131071 qprime rprime.pos lower upper eq
    · exact fixed155383 qprime rprime.pos lower upper eq

end OMA.Large128.With19423
end

noncomputable section
/- With 19423 present, the residual product needs at least three additional simple primes. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052 OMA.ElevenIndexPairs

private noncomputable def known : Finset ℕ := insert 19423 fixed
private noncomputable def spent : Finset ℕ := {3,5,7,19,31,607}

theorem extras_data {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (mem : p∈extras n S) :
    p.Prime ∧ p≠2 ∧ p∣n ∧ n.factorization p=1 ∧ p∉fixed := by
  obtain ⟨m,nf⟩ := Finset.mem_sdiff.mp mem
  obtain ⟨m,ns⟩ := Finset.mem_sdiff.mp m
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp m
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
  have pos := pr.factorization_pos_of_dvd hn.2.ne' dv
  refine ⟨pr,ne,dv,?_,nf⟩
  by_contra bad
  exact ns ((hS p).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem known_numbers : ∀s∈known,s.Prime ∧ s≠2 ∧ s<25000 := by
  intro s m
  simp only [known,fixed,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem known_donor : ∀c∈spent,∃s∈known,c∣s+1 := by decide +kernel
private theorem open_choice : ∀c∈known,c∉spent → c∈heads := by decide +kernel

theorem free_successor {n z c : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n)
    (zm : z∈extras n S) (zl : 50000 ≤ z) (cp : c.Prime) (c2 : c≠2)
    (dv : c∣z+1) : c∈heads ∨ c∈S ∨ (c∈(extras n S).erase 19423 ∧ c < z) := by
  by_cases inKernel : c∈S
  · exact Or.inr (Or.inl inKernel)
  obtain ⟨zp,_,zn,ze,_⟩ := extras_data hn hS zm
  have comp : c∣1+z^n.factorization z := by simpa [ze,Nat.add_comm] using dv
  have cn := OMA.ElevenIndexPairs.component hn zp zn cp c2 comp
  by_cases ck : c∈known
  · refine Or.inl (open_choice c ck ?_)
    intro used
    obtain ⟨s,sm,ds⟩ := known_donor c used
    obtain ⟨sp,s2,sl⟩ := known_numbers s sm
    have sn : s∣n := by
      rcases Finset.mem_insert.mp sm with eq|sf
      · exact eq ▸ d194
      · exact fd s sf
    have se := small_simple hn hS floor sp s2 sn sl
    have sq := collision hn zp zn sp sn (by omega) cp c2 comp
      (by simpa [se,Nat.add_comm] using ds)
    exact inKernel ((hS c).2 ⟨cp,c2,sq⟩)
  have nf : c∉fixed := fun cf => ck (Finset.mem_insert_of_mem cf)
  have cm : c∈extras n S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨c2,Nat.mem_primeFactors.mpr ⟨cp,cn,hn.2.ne'⟩⟩,inKernel⟩,nf⟩
  have not194 : c≠19423 := fun eq => ck (by simp [known,eq])
  have half := Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd zp (by omega) cp c2 dv)
  exact Or.inr (Or.inr ⟨Finset.mem_erase.mpr ⟨not194,cm⟩,by omega⟩)

private theorem support {n q r z c : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n) (all : extras n S = {19423,q,r})
    (zm : z∈extras n S) (zl : 50000 ≤ z) (cp : c.Prime) (c2 : c≠2)
    (dv : c∣z+1) : c∈heads ∨ c=q ∨ c=r ∨ c∈S := by
  rcases free_successor hn hS floor fd d194 zm zl cp c2 dv with h|h|⟨ce,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨ne,cm⟩ := Finset.mem_erase.mp ce
    rw [all] at cm
    simp only [Finset.mem_insert,Finset.mem_singleton] at cm
    exact Or.inr ((cm.resolve_left ne).imp_right Or.inl)

theorem four_with_19423 {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000)
    (d194 : 19423∣n) (off163 : ¬16381∣n) : 4 ≤ (extras n S).card := by
  classical
  let X := extras n S
  have min := (extras_card hn hS floor fd ha thin).1
  by_contra! few
  change 3 ≤ X.card at min
  change X.card < 4 at few
  have Xcard : X.card=3 := by omega
  have pp : Nat.Prime 19423 := by norm_num1
  have nS : 19423∉S := fun m => (by have := floor _ m; omega)
  have pm : 19423∈X := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨pp,d194,hn.2.ne'⟩⟩,nS⟩,by decide⟩
  have cy : (X.erase 19423).card=2 := by rw [Finset.card_erase_of_mem pm,Xcard]
  have sorted : ∃q r, q<r ∧ X.erase 19423={q,r} := by
    obtain ⟨x,y,ne,h⟩ := Finset.card_eq_two.mp cy
    rcases lt_or_gt_of_ne ne with ord|ord
    · exact ⟨x,y,ord,h⟩
    · exact ⟨y,x,ord,h.trans (Finset.pair_comm _ _)⟩
  obtain ⟨q,r,order,pair⟩ := sorted
  have qer : q∈X.erase 19423 := by rw [pair]; simp
  have rer : r∈X.erase 19423 := by rw [pair]; simp
  have qm := (Finset.mem_erase.mp qer).2
  have rm := (Finset.mem_erase.mp rer).2
  have qdata := extras_data hn hS qm
  have rdata := extras_data hn hS rm
  have ql : 50000 ≤ q := by
    by_contra! small
    rcases OMA.Large128.LowSupport.simple_below_50000 hn hS floor fd qdata.1 qdata.2.1
      qdata.2.2.1 qdata.2.2.2.1 small with fm|eq|eq
    · exact qdata.2.2.2.2 fm
    · exact off163 (eq ▸ qdata.2.2.1)
    · exact (Finset.mem_erase.mp qer).1 eq
  have actual : extras n S={19423,q,r} := by
    change X=insert 19423 {q,r}
    rw [←pair,Finset.insert_erase pm]
  have lo := lower_extras hn hS floor fd ha thin
  have dis : Disjoint fixed X := Finset.disjoint_left.mpr (fun s sf sx => (Finset.mem_sdiff.mp sx).2 sf)
  have hi := extra_product hn hS floor fd dis (fun z h => by
    obtain ⟨zp,_,zn,ze,_⟩ := extras_data hn hS h
    exact ⟨zp,zn,ze⟩)
  change 1000075670/1000000000 ≤ ∏u∈X,weight u at lo
  rw [←Finset.mul_prod_erase _ _ pm,pair,Finset.prod_pair (Nat.ne_of_lt order)] at lo hi
  have val : weight 19423=19424/19423 := by norm_num [weight]
  rw [val] at lo hi
  apply pair_impossible qdata.1 rdata.1 ql order (by dsimp [L]; linarith) (by dsimp [U]; linarith) floor thin
  · intro c cp c2 div
    have half := Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd qdata.1 qdata.2.1 cp c2 div)
    rcases support hn hS floor fd d194 actual qm ql cp c2 div with h|h|h|h
    · exact Or.inl h
    · omega
    · omega
    · exact Or.inr h
  · intro c cp c2 div
    have half := Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd rdata.1 rdata.2.1 cp c2 div)
    rcases support hn hS floor fd d194 actual rm (by omega) cp c2 div with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · omega
    · exact Or.inr (Or.inr h)

end OMA.Large128.With19423
end

noncomputable section
/- Specific deficit when every remaining simple successor has a different repeated prime divisor. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052

private abbrev scale : ℚ := 50001/500000

private theorem one_kernel {p u : ℕ} (pl : 50000 ≤ p) (positive : 0 < u) (half : 2*u ≤ p+1) :
    weight p ≤ 1+scale*(5/(u:ℚ)) := by
  have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  have up : (0:ℚ)<u := by exact_mod_cast positive
  have linear : 100000*(u:ℚ) ≤ 50001*p := by exact_mod_cast (show 100000*u ≤ 50001*p by omega)
  unfold weight scale
  field_simp
  nlinarith

/-- The product of all simple factors that can be assigned different repeated
successor factors is at most 1.0000200004. -/
theorem injective_kernel_cap {T S : Finset ℕ} (f : ℕ → ℕ)
    (large : ∀p∈T,50000 ≤ p) (assign : ∀p∈T,f p∈S ∧ 0 < f p ∧ 2*f p ≤ p+1)
    (inj : Set.InjOn f (T: Set ℕ)) (thin : ∏u∈S,(1+5/(u:ℚ)) ≤ 5001/5000) :
    ∏p∈T,weight p ≤ 2500050001/2500000000 := by
  let V := T.image f
  let g : ℕ → ℚ := fun u => 1+scale*(5/(u:ℚ))
  have first : ∏p∈T,weight p ≤ ∏p∈T,g (f p) := by
    apply Finset.prod_le_prod (fun p _ => by unfold weight; positivity)
    intro p pm
    exact one_kernel (large p pm) (assign p pm).2.1 (assign p pm).2.2
  have image : ∏u∈V,g u = ∏p∈T,g (f p) := Finset.prod_image (fun x hx y hy eq => inj hx hy eq)
  have subset : V ⊆ S := by
    intro u um
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp um
    exact (assign p pm).1
  have bounds (u : ℕ) : 1 ≤ g u := by
    dsimp [g,scale]
    have pos : 0 ≤ (5:ℚ)/u := by positivity
    linarith
  have second := Finset.prod_le_prod_of_subset_of_one_le (f:=g) subset
    (fun p _ => (by norm_num : (0:ℚ)≤1).trans (bounds p)) (fun p _ _ => bounds p)
  have weighted := product_interpolation (X:=S) (fun i => 5/(i:ℚ)) (t:=scale)
    (by norm_num [scale]) (by norm_num [scale]) (fun i _ => by positivity)
  change ∏u∈S,g u ≤ _ at weighted
  rw [←image] at first
  have result := first.trans (second.trans weighted)
  dsimp only [scale] at result
  linarith

/-- The complete residual set must either have an ordinary-only successor or
two distinct successors sharing a repeated prime. -/
theorem kernel_dilemma {T S : Finset ℕ} (large : ∀p∈T,50000 ≤ p)
    (simple : ∀p∈T,p.Prime) (repeatPrime : ∀u∈S,u.Prime ∧ u≠2)
    (lower : L ≤ ∏p∈T,weight p) (thin : ∏u∈S,(1+5/(u:ℚ)) ≤ 5001/5000) :
    (∃p∈T,∀u∈S,¬u∣p+1) ∨
      (∃p∈T,∃q∈T,p≠q ∧ ∃u∈S,u∣p+1 ∧ u∣q+1) := by
  classical
  by_cases uncovered : ∃p∈T,∀u∈S,¬u∣p+1
  · exact Or.inl uncovered
  right
  by_contra shared
  have cover (p : ℕ) (pm : p∈T) : ∃u∈S,u∣p+1 := by
    by_contra none
    exact uncovered ⟨p,pm,fun u um du => none ⟨u,um,du⟩⟩
  let f : ℕ → ℕ := fun p => if h : p∈T then (cover p h).choose else 0
  have use' (p : ℕ) (pm : p∈T) : f p∈S ∧ f p∣p+1 := by
    simpa only [f,dif_pos pm] using (cover p pm).choose_spec
  have inj : Set.InjOn f (T : Set ℕ) := by
    intro p pm q qm eq
    by_contra ne
    exact shared ⟨p,pm,q,qm,ne,f p,(use' p pm).1,(use' p pm).2,eq.symm ▸ (use' q qm).2⟩
  have cap := injective_kernel_cap f large (fun p pm => by
    obtain ⟨um,dp⟩ := use' p pm
    obtain ⟨up,u2⟩ := repeatPrime _ um
    have base := large p pm
    exact ⟨um,up.pos,Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd (simple p pm) (by omega) up u2 dp)⟩) inj thin
  exact (not_lt_of_ge (lower.trans cap)) (by norm_num [L])

end OMA.Large128.With19423
end

noncomputable section
/- Successor factors of the actual remaining simple primes, including the smallest. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052

theorem remaining_bounds {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n) :
    (∀p∈(extras n S).erase 19423,p.Prime ∧ 50000 ≤ p) ∧
      L ≤ ∏p∈(extras n S).erase 19423,weight p := by
  have nS : 19423∉S := fun m => (by have := floor _ m; omega)
  have pm : 19423∈extras n S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num1,d194,hn.2.ne'⟩⟩,nS⟩,by decide⟩
  constructor
  · intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,p2,pn,pe,nf⟩ := extras_data hn hS mem
    refine ⟨pp,?_⟩
    by_contra! small
    rcases OMA.Large128.LowSupport.simple_below_50000 hn hS floor fd pp p2 pn pe small with mf|eq|eq
    · exact nf mf
    · exact off163 (eq ▸ pn)
    · exact ne eq
  · have lo := lower_extras hn hS floor fd ha thin
    rw [←Finset.mul_prod_erase _ _ pm,show weight 19423=19424/19423 by norm_num [weight]] at lo
    dsimp [L]
    linarith

theorem raw_kernel_dilemma {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n) :
    let T := (extras n S).erase 19423
    (∃p∈T,∀u∈S,¬u∣p+1) ∨ (∃p∈T,∃q∈T,p≠q ∧ ∃u∈S,u∣p+1 ∧ u∣q+1) := by
  obtain ⟨data,low⟩ := remaining_bounds hn hS floor fd ha thin d194 off163
  exact kernel_dilemma (fun r hr => (data r hr).2) (fun r hr => (data r hr).1)
    (fun s m => ⟨((hS s).1 m).1,((hS s).1 m).2.1⟩) low thin

/-- Up to 239044 the least remaining simple prime has only three ordinary
possibilities, or its successor is twice, four times or eight times a repeated prime. -/
theorem raw_least_options {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n) (pm : p∈(extras n S).erase 19423)
    (least : ∀q∈(extras n S).erase 19423,p ≤ q) (low : 50000 ≤ p) (high : p ≤ 239044) :
    (p=126943 ∨ p=131071 ∨ p=155383) ∨ ∃u∈S,p+1=2*u ∨ p+1=4*u ∨ p+1=8*u := by
  have mem := (Finset.mem_erase.mp pm).2
  have pp := (extras_data hn hS mem).1
  have resolved (c : ℕ) (cp : c.Prime) (c2 : c≠2) (dv : c∣p+1) : c∈heads ∨ c∈S := by
    rcases free_successor hn hS floor fd d194 mem low cp c2 dv with h|h|⟨m,h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim ((Nat.not_lt_of_ge (least c m)) h)
  by_cases someKernel : ∃u∈S,u∣p+1
  · right
    obtain ⟨u,um,dv⟩ := someKernel
    obtain ⟨up,u2,_⟩ := (hS u).mp um
    have base := floor _ um
    obtain ⟨k,eq⟩ := twice_dvd pp (by omega) up u2 dv
    have max : k ≤ 4 := by
      by_contra! highk
      have upper := Nat.mul_le_mul_left (2*u) highk
      omega
    refine ⟨u,um,?_⟩
    interval_cases k
    · simp at eq
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · have tri := resolved 3 Nat.prime_three (by decide) ⟨2*u,by omega⟩
      rcases tri with small|kernel
      · exact False.elim ((by decide : 3∉heads) small)
      · have := floor _ kernel
        omega
    · exact Or.inr (Or.inr (by omega))
  · exact Or.inl (pure_options pp low high (fun c cp c2 dc => (resolved c cp c2 dc).resolve_right
      (fun m => someKernel ⟨c,m,dc⟩)))

theorem raw_least_under_100000 {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n) (pm : p∈(extras n S).erase 19423)
    (least : ∀q∈(extras n S).erase 19423,p ≤ q) (low : 50000 ≤ p) (high : p < 100000) :
    (p+1)/2∈S := by
  rcases raw_least_options hn hS floor fd d194 pm least low (by omega) with pure|⟨u,um,shape⟩
  · omega
  · have bound := floor _ um
    have up := ((hS u).mp um).1
    have ne : u≠25000 := fun eq => (by norm_num1 : ¬Nat.Prime 25000) (eq ▸ up)
    have same : (p+1)/2=u := by omega
    exact same ▸ um

end OMA.Large128.With19423
end

noncomputable section
/- With the minimum possible four extra primes, a concrete small repeated prime is forced. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052

theorem raw_four_small_kernel {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n)
    (card : (extras n S).card=4) :
    let T := (extras n S).erase 19423
    ∃p∈T,(∀q∈T,p≤q) ∧ p ≤ 124021 ∧ ∃u∈S,u ≤ 62011 ∧ (p+1=2*u ∨ p+1=4*u) := by
  classical
  let T := (extras n S).erase 19423
  have nS : 19423∉S := fun m => (by have := floor _ m; omega)
  have pm : 19423∈extras n S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num1,d194,hn.2.ne'⟩⟩,nS⟩,by decide⟩
  have count : T.card=3 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem pm,card]
  have nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  let p := T.min' nonempty
  have mem : p∈T := T.min'_mem nonempty
  have least : ∀q∈T,p≤q := fun q qm => T.min'_le q qm
  obtain ⟨data,low⟩ := remaining_bounds hn hS floor fd ha thin d194 off163
  have bound : p ≤ 124053 := by
    by_contra! large
    have point (q : ℕ) (qm : q∈T) : weight q ≤ 124055/124054 := by
      have qbig : (124054:ℚ) ≤ q := by exact_mod_cast (show 124054 ≤ q by have := least q qm; omega)
      have pos : (0:ℚ)<q := by linarith
      unfold weight
      field_simp
      linarith
    have mass := Finset.prod_le_prod (fun q (_ : q∈T) => by unfold weight; positivity) point
    rw [Finset.prod_const,count] at mass
    exact (not_lt_of_ge (low.trans mass)) (by norm_num [L])
  have narrow : p ≤ 124021 := by
    by_contra! bottom
    have noPrime (v : ℕ) (bot : 124022 ≤ v) (top : v ≤ 124053) (vp : v.Prime) : False := by
      interval_cases v <;> norm_num1 at vp
    exact noPrime p (by omega) bound (data p mem).1
  refine ⟨p,mem,least,narrow,?_⟩
  rcases raw_least_options hn hS floor fd d194 mem least (data p mem).2 (by omega) with vals|⟨u,um,forms⟩
  · omega
  · have ul := floor u um
    refine ⟨u,um,by omega,?_⟩
    omega

theorem raw_five_or_small_kernel {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n) :
    5 ≤ (extras n S).card ∨ ∃u∈S,u ≤ 62011 := by
  by_cases five : 5 ≤ (extras n S).card
  · exact Or.inl five
  have four := four_with_19423 hn hS floor fd ha thin d194 off163
  obtain ⟨_,_,_,_,u,um,ub,_⟩ := raw_four_small_kernel hn hS floor fd ha thin d194 off163 (by omega)
  exact Or.inr ⟨u,um,ub⟩

end OMA.Large128.With19423
end

end

noncomputable section

/- A bounded third repeated prime in the 19423 alternative.

If the repeated-prime product is at most 1+1/10^11, the ordinary prime support up to one trillion
is closed under the odd prime divisors of p+1. The finite product certificate and the seven
possible crossings of that threshold bound the full product strictly below two.
Admissibility then forces a third repeated prime between 25000 and 5*10^20.
-/

/- Weighted kernel-leaf and Mersenne path bounds for the H3 hypotheses of reduction 44122.

The dyadic exponent, the repeated-prime product, the finite Mersenne weights,
the Mersenne tail, and the kernel-leaf weights enter independently.
The coefficient of the modular fiber table is a free rational parameter.
-/


/- Weighted kernel leaves and independent Mersenne weights for the 128-modulo-256 branch. -/

namespace OMA.WeightedLeaf128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11

abbrev oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

abbrev FiberData (N : Finset ℕ) (u : ℕ) :=
  u≠0 ∧ u≠1 ∧ ∀r : ℕ, r.Prime → r∣u → r∈N

abbrev KernelLeaf (N : Finset ℕ) (q : ℕ) :=
  2∣q+1 ∧ (q+1)%3=2 ∧ oddPart q≠1 ∧ ∀r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N

abbrev KernelBound (N P : Finset ℕ) (β : ℕ → ℚ) (F : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) → ∏q∈L, β q ≤ F

abbrev MersenneBound (P : Finset ℕ) (β : ℕ → ℚ) (M : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, ∃k : ℕ, q+1=2^k) → ∏q∈L, β q ≤ M

abbrev FiberPoints (u : ℕ) (A : Finset ℕ) :=
  ∀q∈A, (q+1)%3=2 ∧ ∃k : ℕ, 1≤k ∧ q+1=2^k*u

abbrev FiberBound (N P : Finset ℕ) (β x : ℕ → ℚ) :=
  ∀u : ℕ, FiberData N u → 3≤u → u%3≠0 → ∀A : Finset ℕ, A⊆P →
    FiberPoints u A → ∏q∈A, β q ≤ 1+x u

abbrev EdgeBound (N P : Finset ℕ) (β : ℕ → ℚ) :=
  ∀p∈P, ∀c∈P, c∣p+1 →
    (∀d : ℕ, d.Prime → d≠2 → d∉N → d∣p+1 → c≤d) →
    β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p ≤ β c

abbrev Balance (m K K' : ℕ) (P : Finset ℕ) :=
  (2^m+1)*K'*(∏p∈P, (p+1))=2^(m+1)*K*(∏p∈P, p)

theorem fiber_inputs {N : Finset ℕ} (floor : ∀z∈N, 25000≤z) {u : ℕ} (hu : FiberData N u) :
    25001≤u ∧ ¬3∣u ∧ ¬5∣u ∧ ¬7∣u := by
  have le := floor _ (hu.2.2 _ (Nat.minFac_prime hu.2.1) (Nat.minFac_dvd u))
  have upper := Nat.minFac_le (Nat.pos_of_ne_zero hu.1)
  have off {r : ℕ} (rp : r.Prime) (rl : r<25000) : ¬r∣u :=
    fun rd => (not_le_of_gt rl) (floor r (hu.2.2 r rp rd))
  have n2 := off Nat.prime_two (by decide)
  exact ⟨by omega,off Nat.prime_three (by decide),off (by norm_num) (by decide),off (by norm_num) (by decide)⟩

theorem fiber_floor {A : Finset ℕ} {u : ℕ} (ul : 25001≤u) (pts : FiberPoints u A) :
    ∀q∈A,50000≤q := by
  intro q hq
  obtain ⟨_,k,hk,eq⟩ := pts q hq
  have ge : 2^1≤2^k := Nat.pow_le_pow_right (by decide) hk
  have big := Nat.mul_le_mul_right u ge
  omega

theorem product_from_sum {ι : Type*} [DecidableEq ι] (U : Finset ι) (x : ι → ℚ) {D : ℚ}
    (nn : ∀u∈U, 0≤x u) (lt1 : D<1) (mass : ∑u∈U,x u ≤ D) :
    ∏u∈U,(1+x u) ≤ 1/(1-D) := by
  have crude := one_sub_sum_mul_prod_le U x nn
  have pos : 0 ≤ ∏u∈U,(1+x u) := Finset.prod_nonneg fun u hu => by linarith [nn u hu]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1-D≤1-∑u∈U,x u) pos]

/-- An additive bound on the excess of the actual leaf weights gives a direct product bound. -/
theorem nleaf_additive {N P : Finset ℕ} {β : ℕ → ℚ} {D : ℚ} (lt1 : D<1)
    (one : ∀q∈P,1≤β q) (mass : ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) →
      ∑q∈L,(β q-1) ≤ D) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  have h := product_from_sum L (fun q => β q-1)
    (fun q hq => by linarith [one q (sub hq)]) lt1 (mass L sub leaf)
  simpa only [add_sub_cancel] using h

/-- Group the original weights by odd part. A caller may provide a different product
estimate on every fiber or restrict it to the actual simple primes in P. -/
theorem nleaf3 {N P : Finset ℕ} {β x : ℕ → ℚ} {D : ℚ}
    (no3 : 3∉N) (positive : ∀q∈P, 0≤β q) (nn : ∀u, FiberData N u → 0≤x u)
    (lt1 : D<1) (mass : ∀U : Finset ℕ, (∀u∈U, FiberData N u) → ∑u∈U, x u ≤ D)
    (fiber : FiberBound N P β x) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  let U := L.image oddPart
  have data : ∀q∈L, oddPart q≠0 ∧ ¬2∣oddPart q ∧ 1≤(q+1).factorization 2 ∧
      q+1=2^(q+1).factorization 2*oddPart q := by
    intro q hq
    have nz : q+1≠0 := by omega
    exact ⟨(Nat.ordCompl_pos 2 nz).ne',Nat.not_dvd_ordCompl Nat.prime_two nz,
      Nat.prime_two.factorization_pos_of_dvd nz (leaf q hq).1,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have actual : ∀u∈U, FiberData N u ∧ 3≤u ∧ u%3≠0 := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨nz,odd,_,_⟩ := data q hq
    obtain ⟨_,_,ne,smooth⟩ := leaf q hq
    have factors : ∀r : ℕ, r.Prime → r∣oddPart q → r∈N := fun r rp rd =>
      smooth r rp (fun e => odd (e ▸ rd)) (rd.trans (Nat.ordCompl_dvd (q+1) 2))
    exact ⟨⟨nz,ne,factors⟩,by omega,fun d => no3 (factors 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero d))⟩
  rw [←Finset.prod_fiberwise_of_maps_to (g:=oddPart) (t:=U) (fun q hq => Finset.mem_image_of_mem _ hq)]
  refine (Finset.prod_le_prod (g:=fun u : ℕ => 1+x u)
    (fun u _ => Finset.prod_nonneg fun q hq => positive q (sub (Finset.mem_filter.mp hq).1)) ?_).trans
    (product_from_sum U x (fun u hu => nn u (actual u hu).1) lt1 (mass U fun u hu => (actual u hu).1))
  intro u hu
  obtain ⟨du,ul,u3⟩ := actual u hu
  apply fiber u du ul u3 _ (fun q hq => sub (Finset.mem_filter.mp hq).1)
  intro q hq
  obtain ⟨hqL,hqu⟩ := Finset.mem_filter.mp hq
  obtain ⟨_,_,hk,eq⟩ := data q hqL
  exact ⟨(leaf q hqL).2.1,_,hk,by simpa only [hqu] using eq⟩

end OMA.WeightedLeaf128

/- # Products of the simple prime factors in the eightfold dyadic branch -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)



/- Finite sets used to test the ordinary support below one trillion. -/
namespace OMA.Large128.Kernel19423
abbrev T : ℕ := 1000000000000
abbrev w (p : ℕ) : ℚ := 1+1/(p:ℚ)
noncomputable def fixed : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
noncomputable def spent : Finset ℕ := {3,5,7,19,31,607}
noncomputable def free : Finset ℕ := {223,3967,8191,19423}
noncomputable def candidates : Finset ℕ := [
  126943,131071,155383,262111,524221,524287,1048447,
  1048573,1769281,2031103,2096893,4194271,7077127,8662657,
  14154247,16248703,16248823,16777183,17325313,28308493,33554167,
  56616991,67108351,116916223,233803903,259979263,277205023,452936191,
  519962623,536866807,554410111,616408327,636452863,1039917313,1073733343,
  1108813087,1272750343,2079833983,2147205121,2147477503,2147483647,3156397303,
  4159668223,4159700983,5091590143,7246974463,7482616927,8588877823,15454180087,
  16636749061,16636772863,25251176647,25251178423,33277345663,39449568337,57975799807,
  57975824383,59860992511,61816720351,68718952447,70955831677,115951599613,119721977887,
  133110050911,137422045183,137437872127,141911646973,141928988671,231874874353,266186015041,
  266187984991,266218004677,274810540063,274842255487,274842779647,274842779713,274918075441,
  325863244831,449199206593,478830393343,515668616257,532372030081,549686607871,567646652977,
  567712300543,808037652703,834314167327,927606013951,927613313281,957659420671
].toFinset
noncomputable def smallUniverse := fixed ∪ candidates
noncomputable def supportPool := free ∪ candidates
end OMA.Large128.Kernel19423

/- Exact closure of the allowed squarefree odd cofactors below half the cutoff. -/
namespace OMA.Large128.Kernel19423

private noncomputable def co0 : Finset ℕ := [1,223,3967,8191,19423,126943,131071,155383,262111,524221].toFinset
private noncomputable def co1 : Finset ℕ := [524287,884641,1048447,1048573,1769281,1826593,2031103,2096893,4194271,4331329].toFinset
private noncomputable def co2 : Finset ℕ := [7077127,8662657,14154247,16248703,16248823,16777183,17325313,28308289,28308493,29228833].toFinset
private noncomputable def co3 : Finset ℕ := [32493697,33554167,34650409,56616991,58450753,67108351,77051041,116901283,116916001,116916223].toFinset
private noncomputable def co4 : Finset ℕ := [159093793,233803681,233803903,233831779,259979263,277205023,394549663,452935969,452936191,467607139].toFinset
private noncomputable def co5 : Finset ℕ := [503582881,519958657,519962623,536866807,554410111,616404361,616408327,636452863,935322433,1039790113].toFinset
private noncomputable def co6 : Finset ℕ := [1039794337,1039917313,1073602561,1073733343,1108813087,1272742153,1272750343,1578199321,1931772511,2079584707].toFinset
private noncomputable def co7 : Finset ℕ := [2079833983,2079846529,2146951201,2147205121,2147477503,2147483647,2465613889,2545792033,3018004009,3156397081].toFinset
private noncomputable def co8 : Finset ℕ := [3156397303,3623460769,3623487529,3741311809,3863544799,4159189249,4159668223,4159689091,4159700983,4293894211].toFinset
private noncomputable def co9 : Finset ℕ := [4294434817,5090981953,5091590143,6312793939,7018737727,7246094431,7246974463,7482579241,7482616927,8057385601].toFinset
private noncomputable def co10 : Finset ℕ := [8318374531,8587829377,8588861443,8588877823,10181944483,10183226401,12625588993,14492180671,14965162273,15454180087].toFinset
private noncomputable def co11 : Finset ℕ := [16636749061,16636764673,16636772863,16638545953,16638673057,17175650563,17182382143,19724784169,20363986081,20366205193].toFinset
private noncomputable def co12 : Finset ℕ := [20366433379,25251176647,25251178423,26072317729,28074962809,33273156673,33277345663,34355150881,34355273761,34364744863].toFinset
private noncomputable def co13 : Finset ℕ := [34364760319,35477915839,39449568337,39450113569,40727593513,40727952739,52138270369,56149897849,57968747257,57975375649].toFinset
private noncomputable def co14 : Finset ℕ := [57975799807,57975824383,59860992511,61816720129,61816720351,64458604801,64459080841,66546186403,66554564641,66555084961].toFinset
private noncomputable def co15 : Finset ℕ := [68710170691,68718821377,68718952447,68729516671,70955823487,70955831677,81455031643,81465286921,81465325633,101004770593].toFinset
private noncomputable def co16 : Finset ℕ := [112298982463,112299791731,115937437177,115950780511,115951599613,115951664929,119721297961,119721977887,123633454753,133093007521].toFinset
private noncomputable def co17 : Finset ℕ := [133093126273,133094109193,133109002339,133109380489,133110050911,137404090531,137420996737,137421389857,137421905953,137422045183].toFinset
private noncomputable def co18 : Finset ℕ := [137437511683,137437872127,137458172503,137459037721,137459056921,141911638783,141911646973,141928988449,141928988671,162910840201].toFinset
private noncomputable def co19 : Finset ℕ := [162930418459,168254786911,224597837983,224599603297,231873195199,231874137151,231874866163,231874874353,231901429951,231901560799].toFinset
private noncomputable def co20 : Finset ℕ := [239413371103,239442535489,247265318401,257834308129,266185888099,266186015041,266187984991,266218004677,266218701313,266218828417].toFinset
private noncomputable def co21 : Finset ℕ := [274809491617,274810540063,274841862403,274842181897,274842255427,274842255487,274842517603,274842779647,274842779713,274916189623].toFinset
private noncomputable def co22 : Finset ℕ := [274917939481,274918075441,283821500119,283823326489,315598558369,315598877449,315600889129,325821525019,325863225409,325863244831].toFinset
private noncomputable def co23 : Finset ℕ := [336509554399,449199206593,463747389661,463748012191,463749773281,463802978209,463805775967,463806656641,478770117823,478826741983].toFinset
private noncomputable def co24 : Finset ℕ := [478830393343,478887483169,478888853281].toFinset
noncomputable def cofactors : Finset ℕ := co0 ∪ (co1 ∪ (co2 ∪ (co3 ∪ (co4 ∪ (co5 ∪ (co6 ∪ (co7 ∪ (co8 ∪ (co9 ∪ (co10 ∪ (co11 ∪ (co12 ∪ (co13 ∪ (co14 ∪ (co15 ∪ (co16 ∪ (co17 ∪ (co18 ∪ (co19 ∪ (co20 ∪ (co21 ∪ (co22 ∪ (co23 ∪ (co24))))))))))))))))))))))))
private noncomputable def divs0 (v : ℕ) : ℕ × List ℕ :=
  (if v<262111 then (if v<19423 then (if v<3967 then (if v<223 then (21,[7,1,47,1,31,1,7,1,233,1,1,1,7,1,31,1,223,1,7]) else (9,[5,1,13,1,5,1,17,1,5,1,1,1,5,1,13,1,5,1,439,1,5,1,17])) else (if v<8191 then (7,[5,1,1,1,5,1,11,1,5,1,1,1,5,1,353,1,5,1,19,1,5]) else (3,[7,1,1,1,1,1,7,1,1531,1,11,1,7,1,19,1,33601,1,7,1,11,1,23]))) else (if v<131071 then (if v<126943 then (5,[5,1,11,1,5,1,2693,1,5,1,1,1,5,1,27823,1,5,1,6373,1,5]) else (1,[5,1,211,1,5,1,1,1,5,1,1,1,5,1,1,1,5,1,822587,1,5])) else (if v<155383 then (1,[11,1,13,1,1,1,71,1,1,1,11,1,8941,1,13,1,61,1,1,1,11]) else (1,[5,1,89,1,5,1,7,1,5,1,37,1,5,1,1,1,5,1,7,1,5])))) else (if v<1048447 then (if v<524287 then (if v<524221 then (3,[13,1,137,1,761,1,41,1,5197,1,71,1,13,1,131,1,28627]) else (1,[17,1,41,1,1447,1,29,1,17,1,43,1,37,1,73,1,17])) else (if v<884641 then (3,[5,1,1,1,5,1,7,1,5,1,59,1,5,1,20897,1,5]) else (5,[7,1,461,1,1,1,7,1,43,1,11,1,7,1,197]))) else (if v<1769281 then (if v<1048573 then (3,[5,1,29,1,5,1,7,1,5,1,1,1,5,1,1,1,5]) else (1,[5,1,7,1,5,1,13,1,5,1,1,1,5,1,7,1,5,1,13])) else (if v<1826593 then (1,[13,1,1,1,1,1,11,1,2089,1,379,1,13,1,1,1,11,1,131]) else (1,[5,1,37,1,5,1,1,1,5,1,13,1,5,1,11,1,5,1,41])))))

private noncomputable def divs1 (v : ℕ) : ℕ × List ℕ :=
  (if v<16248823 then (if v<7077127 then (if v<4194271 then (if v<2096893 then (1,[5,1,1,1,5,1,7,1,5,1,79,1,5,1,317,1,5]) else (1,[5,1,7,1,5,1,13,1,5,1,21407,1,5,1,7,1,5])) else (if v<4331329 then (1,[7,1,1,1,229,1,7,1,31,1,43,1,7,1,1,1,19]) else (3,[97,1,7,1,1,1,11,1,7,1,19,1,1,1,7]))) else (if v<14154247 then (if v<8662657 then (1,[197,1,5,1,5783,1,5,1,7,1,5,1,1,1,5,1,239]) else (3,[5,1,1,1,5,1,20479,1,5,1,23,1,5])) else (if v<16248703 then (3,[5,1,7,1,5,1,1,1,5,1,26833,1,5]) else (1,[5,1,2239,1,5,1,1,1,5,1,7,1,5,1,3697])))) else (if v<28308493 then (if v<17325313 then (if v<16777183 then (1,[5,1,37,1,5,1,11,1,5,1,68699,1,5,1,17]) else (1,[5,1,19,1,5,1,17,1,5,1,33773,1,5,1,17])) else (if v<28308289 then (1,[5,1,13,1,5,1,29,1,5,1,109,1,5,1,13]) else (1,[59,1,3041,1,7,1,197,1,19,1,7,1,17]))) else (if v<32493697 then (if v<29228833 then (1,[5,1,13,1,5,1,11083,1,5,1,23,1,5,1,13]) else (1,[5,1,11,1,5,1,7,1,5,1,516793,1,5,1,17])) else (if v<33554167 then (1,[149,1,5,1,89,1,5,1,1,1,5,1,71]) else (1,[17,1,5,1,1,1,5,1,17,1,5,1,79])))))

private noncomputable def divs2 (v : ℕ) : ℕ × List ℕ :=
  (if v<159093793 then (if v<77051041 then (if v<58450753 then (if v<56616991 then (1,[23,1,31,1,1,1,19379,1,11,1,19,1,31]) else (1,[7,1,19,1,41,1,7,1,11,1,13,1,7])) else (if v<67108351 then (1,[5,1,3347,1,5,1,7,1,5,1,4903,1,5]) else (1,[31,1,1,1,7,1,761,1,11,1,7,1,18583]))) else (if v<116916001 then (if v<116901283 then (1,[7,1,1,1,101,1,7,1,19,1,13,1,7]) else (1,[5,1,13,1,5,1,41,1,5,1,7,1,5])) else (if v<116916223 then (1,[13,1,113,1,107,1,73,1,1,1,19,1,13]) else (1,[5,1,17,1,5,1,7,1,5,1,11,1,5])))) else (if v<259979263 then (if v<233803903 then (if v<233803681 then (1,[5,1,1,1,5,1,240997,1,5,1,22441]) else (1,[13,1,23593,1,43,1,41,1,29,1,16553])) else (if v<233831779 then (1,[5,1,47,1,5,1,7,1,5]) else (1,[17,1,6917,1,1,1,73,1,17,1,19]))) else (if v<394549663 then (if v<277205023 then (1,[5,1,4021,1,5,1,1,1,5,1,55381]) else (1,[5,1,11,1,5,1,7,1,5,1,31])) else (if v<452935969 then (1,[5,1,1,1,5,1,7,1,5,1,19]) else (1,[47,1,13,1,701,1,191,1,11,1,2377769])))))

private noncomputable def divs3 (v : ℕ) : ℕ × List ℕ :=
  (if v<616408327 then (if v<519962623 then (if v<503582881 then (if v<467607139 then (1,[79,1,7,1,29,1,13,1,7,1,271]) else (1,[269,1,43,1,11,1,31,1,23])) else (if v<519958657 then (1,[7,1,83,1,11,1,7,1,31]) else (3,[5,1,233,1,5,1,7]))) else (if v<554410111 then (if v<536866807 then (1,[5,1,1,1,5,1,67,1,5]) else (1,[29,1,5,1,59,1,5,1,7])) else (if v<616404361 then (1,[19,1,31,1,17,1,73,1,11]) else (1,[277,1,421,1,431,1,19,1,26591])))) else (if v<1039794337 then (if v<935322433 then (if v<636452863 then (1,[19,1,5,1,199,1,5,1,331]) else (1,[5,1,3623,1,5,1,7,1,5])) else (if v<1039790113 then (1,[5,1,383,1,5,1,13,1,5]) else (1,[5,1,53,1,5,1,1439,1,5]))) else (if v<1073602561 then (if v<1039917313 then (1,[25463,1,5,1,11,1,5,1,7]) else (1,[5,1,7,1,5,1,13,1,5])) else (if v<1073733343 then (3,[13,1,53,1,619,1,19]) else (1,[5,1,17,1,5,1,7,1,5])))))

private noncomputable def divs4 (v : ℕ) : ℕ × List ℕ :=
  (if v<2146951201 then (if v<1931772511 then (if v<1272750343 then (if v<1272742153 then (1,[7,1,5,1,28201,1,5]) else (1,[5,1,227,1,5,1,7,1,5])) else (if v<1578199321 then (1,[5,1,11,1,5,1,7,1,5]) else (1,[11,1,373,1,19,1,1091,1,173]))) else (if v<2079833983 then (if v<2079584707 then (1,[7,1,1,1,1,1,7,1,23]) else (1,[7,1,5,1,41,1,5])) else (if v<2079846529 then (1,[5,1,11,1,5,1,13]) else (1,[13,1,1009,1,17,1,19])))) else (if v<2465613889 then (if v<2147477503 then (if v<2147205121 then (1,[199,1,13,1,11,1,17]) else (1,[11,1,67,1,373])) else (if v<2147483647 then (1,[5,1,29,1,5,1,1511]) else (1,[9241,1,5,1,17,1,5]))) else (if v<3018004009 then (if v<2545792033 then (1,[7,1,1433,1,13,1,7]) else (1,[5,1,7,1,5,1,109])) else (if v<3156397081 then (1,[13,1,41,1,31,1,449]) else (1,[17,1,1,1,19,1,13])))))

private noncomputable def divs5 (v : ℕ) : ℕ × List ℕ :=
  (if v<4159700983 then (if v<3863544799 then (if v<3623487529 then (if v<3623460769 then (1,[5,1,1,1,5,1,1847]) else (1,[19,1,51361,1,563,1,13])) else (if v<3741311809 then (1,[7,1,37,1,23057,1,7]) else (1,[7,1,37,1,1,1,7]))) else (if v<4159668223 then (if v<4159189249 then (1,[30241,1,181,1,7,1,17]) else (1,[11,1,31,1,41,1,17])) else (if v<4159689091 then (1,[5,1,11,1,5,1,7]) else (1,[101,1,220543,1,1,1,11])))) else (if v<5091590143 then (if v<4294434817 then (if v<4293894211 then (1,[5,1,26597,1,5,1,7]) else (1,[151,1,61,1,19,1,7649])) else (if v<5090981953 then (1,[1447,1,5,1,7817,1,5]) else (1,[5,1,7,1,5,1,2411]))) else (if v<7018737727 then (if v<6312793939 then (1,[5,1,281,1,5,1,137]) else (1,[7,1,41,1,233,1,7])) else (if v<7246094431 then (1,[67,1,5,1,163,1,5]) else (1,[41,1,17,1,7,1,43])))))

private noncomputable def divs6 (v : ℕ) : ℕ × List ℕ :=
  (if v<10181944483 then (if v<8318374531 then (if v<7482616927 then (if v<7482579241 then (1,[5,1,7,1,5,1,239]) else (1,[7,1,37,1,1601,1,7])) else (if v<8057385601 then (1,[19,1,5,1,7,1,5]) else (1,[163,1,13,1,73]))) else (if v<8588861443 then (if v<8587829377 then (3,[17]) else (1,[11,1,5])) else (if v<8588877823 then (1,[5,1,7,1,5]) else (1,[5,1,7,1,5])))) else (if v<14965162273 then (if v<12625588993 then (if v<10183226401 then (1,[5,1,11,1,5]) else (1,[47,1,11])) else (if v<14492180671 then (1,[5,1,73,1,5]) else (1,[13,1,643,1,23]))) else (if v<16636749061 then (if v<15454180087 then (1,[5,1,19,1,5]) else (1,[24733,1,5,1,43])) else (if v<16636764673 then (1,[37,1,19,1,7]) else (1,[5,1,1889,1,5])))))

private noncomputable def divs7 (v : ℕ) : ℕ × List ℕ :=
  (if v<20366433379 then (if v<17182382143 then (if v<16638673057 then (if v<16638545953 then (1,[5,1,11,1,5]) else (1,[5,1,7,1,5])) else (if v<17175650563 then (1,[11,1,5,1,9439]) else (1,[5,1,7,1,5]))) else (if v<20363986081 then (if v<19724784169 then (1,[5,1,172199,1,5]) else (3,[11903,1,29])) else (if v<20366205193 then (1,[175211,1,109,1,11]) else (1,[5,1,83903,1,5])))) else (if v<28074962809 then (if v<25251178423 then (if v<25251176647 then (1,[11,1,17,1,2797]) else (1,[7,1,5])) else (if v<26072317729 then (1,[5,1,89,1,5]) else (1,[41,1,11]))) else (if v<33277345663 then (if v<33273156673 then (1,[17,1,673,1,67]) else (1,[5,1,7])) else (if v<34355150881 then (1,[5,1,47]) else (1,[151,1,11])))))

private noncomputable def divs8 (v : ℕ) : ℕ × List ℕ :=
  (if v<52138270369 then (if v<39449568337 then (if v<34364760319 then (if v<34364744863 then (1,[7,1,347]) else (1,[5,1,7])) else (if v<35477915839 then (1,[139,1,7]) else (3,[353]))) else (if v<40727593513 then (if v<39450113569 then (1,[7,1,5]) else (1,[127,1,827])) else (if v<40727952739 then (1,[5,1,17]) else (1,[89,1,61])))) else (if v<57975799807 then (if v<57968747257 then (if v<56149897849 then (1,[17,1,13997]) else (1,[19,1,113])) else (if v<57975375649 then (1,[23,1,5]) else (1,[211,1,283]))) else (if v<59860992511 then (if v<57975824383 then (3,[5]) else (1,[5,1,7])) else (if v<61816720129 then (1,[883,1,440717]) else (1,[251,1,331])))))

private noncomputable def divs9 (v : ℕ) : ℕ × List ℕ :=
  (if v<68718952447 then (if v<66554564641 then (if v<64459080841 then (if v<64458604801 then (1,[23,1,7]) else (1,[907,1,29])) else (if v<66546186403 then (1,[331,1,7]) else (1,[5,1,15101]))) else (if v<68710170691 then (if v<66555084961 then (1,[23,1,461]) else (1,[43,1,7])) else (if v<68718821377 then (1,[17,1,7]) else (1,[89,1,5])))) else (if v<81455031643 then (if v<70955823487 then (if v<68729516671 then (1,[31,1,5]) else (1,[7,1,2927])) else (if v<70955831677 then (3,[5]) else (1,[281,1,5]))) else (if v<81465325633 then (if v<81465286921 then (1,[5,1,11]) else (1,[7,1,11])) else (if v<101004770593 then (1,[5,1,2251]) else (1,[5,1,107])))))

private noncomputable def divs10 (v : ℕ) : ℕ × List ℕ :=
  (if v<123633454753 then (if v<115951599613 then (if v<115937437177 then (if v<112299791731 then (1,[5,1,13]) else (1,[11,1,7])) else (if v<115950780511 then (3,[5]) else (1,[13,1,133447]))) else (if v<119721297961 then (if v<115951664929 then (1,[5,1,13]) else (1,[41,1,274223])) else (if v<119721977887 then (1,[1511,1,13]) else (1,[11,1,5])))) else (if v<133109002339 then (if v<133093126273 then (if v<133093007521 then (1,[5,1,71]) else (0,[])) else (if v<133094109193 then (1,[5]) else (1,[5]))) else (if v<133110050911 then (if v<133109380489 then (0,[]) else (1,[13])) else (if v<137404090531 then (1,[1161757]) else (1,[251])))))

private noncomputable def divs11 (v : ℕ) : ℕ × List ℕ :=
  (if v<137459056921 then (if v<137437511683 then (if v<137421905953 then (if v<137421389857 then (1,[4507]) else (0,[])) else (if v<137422045183 then (1,[5]) else (1,[5]))) else (if v<137458172503 then (if v<137437872127 then (1,[5]) else (1,[11])) else (if v<137459037721 then (1,[5]) else (0,[])))) else (if v<141928988671 then (if v<141911646973 then (if v<141911638783 then (1,[7]) else (1,[5])) else (if v<141928988449 then (1,[5]) else (1,[11]))) else (if v<162930418459 then (if v<162910840201 then (1,[41]) else (1,[7])) else (if v<168254786911 then (1,[7]) else (1,[17])))))

private noncomputable def divs12 (v : ℕ) : ℕ × List ℕ :=
  (if v<239413371103 then (if v<231874866163 then (if v<231873195199 then (if v<224599603297 then (1,[5]) else (0,[])) else (if v<231874137151 then (1,[23]) else (1,[13]))) else (if v<231901429951 then (if v<231874874353 then (1,[5]) else (1,[5])) else (if v<231901560799 then (1,[5813]) else (1,[2297])))) else (if v<266185888099 then (if v<247265318401 then (if v<239442535489 then (1,[5]) else (1,[107])) else (if v<257834308129 then (1,[89]) else (0,[]))) else (if v<266187984991 then (if v<266186015041 then (1,[79]) else (0,[])) else (if v<266218004677 then (1,[1453]) else (1,[23])))))

private noncomputable def divs13 (v : ℕ) : ℕ × List ℕ :=
  (if v<274842517603 then (if v<274841862403 then (if v<274809491617 then (if v<266218828417 then (1,[5]) else (1,[41])) else (if v<274810540063 then (1,[19]) else (1,[5]))) else (if v<274842255427 then (if v<274842181897 then (1,[5]) else (1,[1109])) else (if v<274842255487 then (1,[1451]) else (1,[13])))) else (if v<274917939481 then (if v<274842779713 then (if v<274842779647 then (1,[5]) else (1,[13])) else (if v<274916189623 then (1,[5]) else (1,[5]))) else (if v<283821500119 then (if v<274918075441 then (1,[127481]) else (1,[17])) else (if v<283823326489 then (1,[11467]) else (0,[])))))

private noncomputable def divs14 (v : ℕ) : ℕ × List ℕ :=
  (if v<463747389661 then (if v<325863225409 then (if v<315600889129 then (if v<315598877449 then (1,[11]) else (1,[37])) else (if v<325821525019 then (1,[101]) else (1,[7]))) else (if v<336509554399 then (if v<325863244831 then (1,[13]) else (1,[13])) else (if v<449199206593 then (1,[7]) else (1,[5])))) else (if v<463805775967 then (if v<463749773281 then (if v<463748012191 then (1,[11]) else (1,[839])) else (if v<463802978209 then (1,[7]) else (1,[7]))) else (if v<478770117823 then (if v<463806656641 then (1,[11]) else (0,[])) else (if v<478826741983 then (1,[5]) else (1,[5])))))

private noncomputable def divs15 (v : ℕ) : ℕ × List ℕ :=
  (if v<478887483169 then (1,[5]) else (if v<478888853281 then (1,[7]) else (1,[13])))

private noncomputable def divisor (v k : ℕ) : ℕ :=
  let t := (if v<34355273761 then (if v<1108813087 then (if v<34650409 then (if v<2031103 then divs0 v else divs1 v) else (if v<452936191 then divs2 v else divs3 v)) else (if v<7246974463 then (if v<3156397303 then divs4 v else divs5 v) else (if v<16636772863 then divs6 v else divs7 v))) else (if v<224597837983 then (if v<112298982463 then (if v<61816720351 then divs8 v else divs9 v) else (if v<137420996737 then divs10 v else divs11 v)) else (if v<315598558369 then (if v<266218701313 then divs12 v else divs13 v) else (if v<478830393343 then divs14 v else divs15 v))))
  t.2.getD (k-t.1) 1

private abbrev Grow (v : ℕ) := ∀c∈supportPool, ¬c∣v → v*c≤T/2 → v*c∈cofactors

private inductive SearchNode where
  | empty
  | fork (key : ℕ) (left right : SearchNode)
  deriving Inhabited

private noncomputable def SearchNode.keys : SearchNode → List ℕ
  | .empty => []
  | .fork v l r => v :: (l.keys++r.keys)

private noncomputable def SearchNode.find (n : ℕ) : SearchNode → Bool
  | .empty => false
  | .fork v l r => if n=v then true else if n< v then l.find n else r.find n

private theorem SearchNode.sound {n : ℕ} (t : SearchNode) (m : t.find n=true) :
    n∈t.keys := by
  induction t with
  | empty => simp [SearchNode.find] at m
  | fork v l r il ir =>
    by_cases eq : n=v
    · simp [SearchNode.keys,eq]
    · by_cases lt : n< v
      · have sub := il (by simpa [SearchNode.find,eq,lt] using m)
        simp [SearchNode.keys,sub]
      · have sub := ir (by simpa [SearchNode.find,eq,lt] using m)
        simp [SearchNode.keys,sub]

private noncomputable def coIndex : SearchNode :=
  (.fork 25251176647 (.fork 1039794337 (.fork 32493697 (.fork 1826593 (.fork 155383 (.fork 8191 (.fork 223 (.fork 1 .empty .empty) (.fork 3967 .empty .empty)) (.fork 126943 (.fork 19423 .empty .empty) (.fork 131071 .empty .empty))) (.fork 884641 (.fork 524221 (.fork 262111 .empty .empty) (.fork 524287 .empty .empty)) (.fork 1048573 (.fork 1048447 .empty .empty) (.fork 1769281 .empty .empty)))) (.fork 16248703 (.fork 4331329 (.fork 2096893 (.fork 2031103 .empty .empty) (.fork 4194271 .empty .empty)) (.fork 8662657 (.fork 7077127 .empty .empty) (.fork 14154247 .empty .empty))) (.fork 28308289 (.fork 16777183 (.fork 16248823 .empty .empty) (.fork 17325313 .empty .empty)) (.fork 29228833 (.fork 28308493 .empty .empty) .empty)))) (.fork 277205023 (.fork 116916001 (.fork 58450753 (.fork 34650409 (.fork 33554167 .empty .empty) (.fork 56616991 .empty .empty)) (.fork 77051041 (.fork 67108351 .empty .empty) (.fork 116901283 .empty .empty))) (.fork 233803903 (.fork 159093793 (.fork 116916223 .empty .empty) (.fork 233803681 .empty .empty)) (.fork 259979263 (.fork 233831779 .empty .empty) .empty))) (.fork 536866807 (.fork 467607139 (.fork 452935969 (.fork 394549663 .empty .empty) (.fork 452936191 .empty .empty)) (.fork 519958657 (.fork 503582881 .empty .empty) (.fork 519962623 .empty .empty))) (.fork 636452863 (.fork 616404361 (.fork 554410111 .empty .empty) (.fork 616408327 .empty .empty)) (.fork 1039790113 (.fork 935322433 .empty .empty) .empty))))) (.fork 5090981953 (.fork 2465613889 (.fork 1931772511 (.fork 1108813087 (.fork 1073602561 (.fork 1039917313 .empty .empty) (.fork 1073733343 .empty .empty)) (.fork 1272750343 (.fork 1272742153 .empty .empty) (.fork 1578199321 .empty .empty))) (.fork 2146951201 (.fork 2079833983 (.fork 2079584707 .empty .empty) (.fork 2079846529 .empty .empty)) (.fork 2147477503 (.fork 2147205121 .empty .empty) (.fork 2147483647 .empty .empty)))) (.fork 3863544799 (.fork 3156397303 (.fork 3018004009 (.fork 2545792033 .empty .empty) (.fork 3156397081 .empty .empty)) (.fork 3623487529 (.fork 3623460769 .empty .empty) (.fork 3741311809 .empty .empty))) (.fork 4159700983 (.fork 4159668223 (.fork 4159189249 .empty .empty) (.fork 4159689091 .empty .empty)) (.fork 4294434817 (.fork 4293894211 .empty .empty) .empty)))) (.fork 12625588993 (.fork 8057385601 (.fork 7246094431 (.fork 6312793939 (.fork 5091590143 .empty .empty) (.fork 7018737727 .empty .empty)) (.fork 7482579241 (.fork 7246974463 .empty .empty) (.fork 7482616927 .empty .empty))) (.fork 8588877823 (.fork 8587829377 (.fork 8318374531 .empty .empty) (.fork 8588861443 .empty .empty)) (.fork 10183226401 (.fork 10181944483 .empty .empty) .empty))) (.fork 16638673057 (.fork 16636749061 (.fork 14965162273 (.fork 14492180671 .empty .empty) (.fork 15454180087 .empty .empty)) (.fork 16636772863 (.fork 16636764673 .empty .empty) (.fork 16638545953 .empty .empty))) (.fork 20363986081 (.fork 17182382143 (.fork 17175650563 .empty .empty) (.fork 19724784169 .empty .empty)) (.fork 20366433379 (.fork 20366205193 .empty .empty) .empty)))))) (.fork 137458172503 (.fork 68718952447 (.fork 56149897849 (.fork 34364744863 (.fork 33273156673 (.fork 26072317729 (.fork 25251178423 .empty .empty) (.fork 28074962809 .empty .empty)) (.fork 34355150881 (.fork 33277345663 .empty .empty) (.fork 34355273761 .empty .empty))) (.fork 39450113569 (.fork 35477915839 (.fork 34364760319 .empty .empty) (.fork 39449568337 .empty .empty)) (.fork 40727952739 (.fork 40727593513 .empty .empty) (.fork 52138270369 .empty .empty)))) (.fork 64458604801 (.fork 57975824383 (.fork 57975375649 (.fork 57968747257 .empty .empty) (.fork 57975799807 .empty .empty)) (.fork 61816720129 (.fork 59860992511 .empty .empty) (.fork 61816720351 .empty .empty))) (.fork 66555084961 (.fork 66546186403 (.fork 64459080841 .empty .empty) (.fork 66554564641 .empty .empty)) (.fork 68718821377 (.fork 68710170691 .empty .empty) .empty)))) (.fork 119721977887 (.fork 112298982463 (.fork 81455031643 (.fork 70955823487 (.fork 68729516671 .empty .empty) (.fork 70955831677 .empty .empty)) (.fork 81465325633 (.fork 81465286921 .empty .empty) (.fork 101004770593 .empty .empty))) (.fork 115951599613 (.fork 115937437177 (.fork 112299791731 .empty .empty) (.fork 115950780511 .empty .empty)) (.fork 119721297961 (.fork 115951664929 .empty .empty) .empty))) (.fork 137404090531 (.fork 133094109193 (.fork 133093007521 (.fork 123633454753 .empty .empty) (.fork 133093126273 .empty .empty)) (.fork 133109380489 (.fork 133109002339 .empty .empty) (.fork 133110050911 .empty .empty))) (.fork 137422045183 (.fork 137421389857 (.fork 137420996737 .empty .empty) (.fork 137421905953 .empty .empty)) (.fork 137437872127 (.fork 137437511683 .empty .empty) .empty))))) (.fork 274842181897 (.fork 231901429951 (.fork 162930418459 (.fork 141911646973 (.fork 137459056921 (.fork 137459037721 .empty .empty) (.fork 141911638783 .empty .empty)) (.fork 141928988671 (.fork 141928988449 .empty .empty) (.fork 162910840201 .empty .empty))) (.fork 231873195199 (.fork 224597837983 (.fork 168254786911 .empty .empty) (.fork 224599603297 .empty .empty)) (.fork 231874866163 (.fork 231874137151 .empty .empty) (.fork 231874874353 .empty .empty)))) (.fork 266187984991 (.fork 247265318401 (.fork 239413371103 (.fork 231901560799 .empty .empty) (.fork 239442535489 .empty .empty)) (.fork 266185888099 (.fork 257834308129 .empty .empty) (.fork 266186015041 .empty .empty))) (.fork 274809491617 (.fork 266218701313 (.fork 266218004677 .empty .empty) (.fork 266218828417 .empty .empty)) (.fork 274841862403 (.fork 274810540063 .empty .empty) .empty)))) (.fork 325863225409 (.fork 274918075441 (.fork 274842779647 (.fork 274842255487 (.fork 274842255427 .empty .empty) (.fork 274842517603 .empty .empty)) (.fork 274916189623 (.fork 274842779713 .empty .empty) (.fork 274917939481 .empty .empty))) (.fork 315598877449 (.fork 283823326489 (.fork 283821500119 .empty .empty) (.fork 315598558369 .empty .empty)) (.fork 325821525019 (.fork 315600889129 .empty .empty) .empty))) (.fork 463805775967 (.fork 463747389661 (.fork 336509554399 (.fork 325863244831 .empty .empty) (.fork 449199206593 .empty .empty)) (.fork 463749773281 (.fork 463748012191 .empty .empty) (.fork 463802978209 .empty .empty))) (.fork 478830393343 (.fork 478770117823 (.fork 463806656641 .empty .empty) (.fork 478826741983 .empty .empty)) (.fork 478888853281 (.fork 478887483169 .empty .empty) .empty)))))))

private noncomputable def poolList : List ℕ := [223,3967,8191,19423,126943,131071,155383,262111,524221,524287,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8662657,14154247,16248703,16248823,16777183,17325313,28308493,33554167,56616991,67108351,116916223,233803903,259979263,277205023,452936191,519962623,536866807,554410111,616408327,636452863,1039917313,1073733343,1108813087,1272750343,2079833983,2147205121,2147477503,2147483647,3156397303,4159668223,4159700983,5091590143,7246974463,7482616927,8588877823,15454180087,16636749061,16636772863,25251176647,25251178423,33277345663,39449568337,57975799807,57975824383,59860992511,61816720351,68718952447,70955831677,115951599613,119721977887,133110050911,137422045183,137437872127,141911646973,141928988671,231874874353,266186015041,266187984991,266218004677,274810540063,274842255487,274842779647,274842779713,274918075441,325863244831,449199206593,478830393343,515668616257,532372030081,549686607871,567646652977,567712300543,808037652703,834314167327,927606013951,927613313281,957659420671]

set_option maxRecDepth 8192 in
private theorem keys_ok : coIndex.keys.toFinset=cofactors := by decide +kernel

set_option maxRecDepth 8192 in
private theorem pool_ok : poolList.toFinset=supportPool := by decide +kernel

private noncomputable def growthCheck (v : ℕ) :=
  poolList.all fun c => decide (T/2< v*c) || decide (c∣ v) || coIndex.find (v*c)

private theorem growth_sound {v : ℕ} (good : growthCheck v=true) : Grow v := by
  intro c mem no small
  have inside : c∈poolList := List.mem_toFinset.mp (pool_ok.symm ▸ mem)
  have row := List.all_eq_true.mp good c inside
  have picked : coIndex.find (v*c)=true := by
    simpa only [not_lt_of_ge small,decide_false,no,Bool.false_or] using row
  rw [←keys_ok]
  exact List.mem_toFinset.mpr (SearchNode.sound _ picked)

private abbrev Row (v : ℕ) := ∀k : Fin 40, let p := 2^k.val*v-1
  50000≤p → p≤T → p%3=1 → (1< divisor v k.val ∧ divisor v k.val< p ∧ divisor v k.val∣ p) ∨ p∈candidates


set_option maxRecDepth 8192 in
private theorem partGrow0 : ∀v∈co0, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow0 : ∀v∈co0, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow1 : ∀v∈co1, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow1 : ∀v∈co1, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow2 : ∀v∈co2, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow2 : ∀v∈co2, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow3 : ∀v∈co3, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow3 : ∀v∈co3, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow4 : ∀v∈co4, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow4 : ∀v∈co4, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow5 : ∀v∈co5, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow5 : ∀v∈co5, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow6 : ∀v∈co6, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow6 : ∀v∈co6, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow7 : ∀v∈co7, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow7 : ∀v∈co7, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow8 : ∀v∈co8, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow8 : ∀v∈co8, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow9 : ∀v∈co9, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow9 : ∀v∈co9, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow10 : ∀v∈co10, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow10 : ∀v∈co10, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow11 : ∀v∈co11, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow11 : ∀v∈co11, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow12 : ∀v∈co12, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow12 : ∀v∈co12, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow13 : ∀v∈co13, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow13 : ∀v∈co13, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow14 : ∀v∈co14, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow14 : ∀v∈co14, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow15 : ∀v∈co15, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow15 : ∀v∈co15, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow16 : ∀v∈co16, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow16 : ∀v∈co16, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow17 : ∀v∈co17, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow17 : ∀v∈co17, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow18 : ∀v∈co18, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow18 : ∀v∈co18, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow19 : ∀v∈co19, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow19 : ∀v∈co19, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow20 : ∀v∈co20, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow20 : ∀v∈co20, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow21 : ∀v∈co21, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow21 : ∀v∈co21, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow22 : ∀v∈co22, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow22 : ∀v∈co22, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow23 : ∀v∈co23, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow23 : ∀v∈co23, Row v := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partGrow24 : ∀v∈co24, growthCheck v=true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem partRow24 : ∀v∈co24, Row v := by decide +kernel

set_option maxRecDepth 8192 in
theorem grow {v : ℕ} (m : v∈cofactors) : Grow v := by
  simp only [cofactors,Finset.mem_union] at m
  rcases m with m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m
  · exact growth_sound (partGrow0 v m)
  · exact growth_sound (partGrow1 v m)
  · exact growth_sound (partGrow2 v m)
  · exact growth_sound (partGrow3 v m)
  · exact growth_sound (partGrow4 v m)
  · exact growth_sound (partGrow5 v m)
  · exact growth_sound (partGrow6 v m)
  · exact growth_sound (partGrow7 v m)
  · exact growth_sound (partGrow8 v m)
  · exact growth_sound (partGrow9 v m)
  · exact growth_sound (partGrow10 v m)
  · exact growth_sound (partGrow11 v m)
  · exact growth_sound (partGrow12 v m)
  · exact growth_sound (partGrow13 v m)
  · exact growth_sound (partGrow14 v m)
  · exact growth_sound (partGrow15 v m)
  · exact growth_sound (partGrow16 v m)
  · exact growth_sound (partGrow17 v m)
  · exact growth_sound (partGrow18 v m)
  · exact growth_sound (partGrow19 v m)
  · exact growth_sound (partGrow20 v m)
  · exact growth_sound (partGrow21 v m)
  · exact growth_sound (partGrow22 v m)
  · exact growth_sound (partGrow23 v m)
  · exact growth_sound (partGrow24 v m)

set_option maxRecDepth 8192 in
theorem rows {v : ℕ} (m : v∈cofactors) : Row v := by
  simp only [cofactors,Finset.mem_union] at m
  rcases m with m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m
  · exact partRow0 v m
  · exact partRow1 v m
  · exact partRow2 v m
  · exact partRow3 v m
  · exact partRow4 v m
  · exact partRow5 v m
  · exact partRow6 v m
  · exact partRow7 v m
  · exact partRow8 v m
  · exact partRow9 v m
  · exact partRow10 v m
  · exact partRow11 v m
  · exact partRow12 v m
  · exact partRow13 v m
  · exact partRow14 v m
  · exact partRow15 v m
  · exact partRow16 v m
  · exact partRow17 v m
  · exact partRow18 v m
  · exact partRow19 v m
  · exact partRow20 v m
  · exact partRow21 v m
  · exact partRow22 v m
  · exact partRow23 v m
  · exact partRow24 v m

set_option maxRecDepth 8192 in
theorem co_one : 1∈cofactors := by decide +kernel
end OMA.Large128.Kernel19423

/- All ordinary primes up to the cutoff belong to the finite support table. -/
namespace OMA.Large128.Kernel19423

structure Forest (N P : Finset ℕ) : Prop where
  primes : ∀p∈P,p.Prime ∧ p≠2
  inside : fixed⊆P
  small : ∀p∈P,p<50000 → p∈fixed
  floor : ∀z∈N, 500000000000≤z
  child : ∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,c∣p+1 → c∈P
  unique : ∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,∀q∈P,c∣p+1 → c∣q+1 → p=q
  square : ∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,¬c*c∣p+1

private theorem smooth_cofactor {u : ℕ} (pos : 0<u) (bound : u≤T/2)
    (allowed : ∀r : ℕ,r.Prime → r∣u → r∈supportPool ∧ ¬r*r∣u) : u∈cofactors := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases one : u=1
    · exact one ▸ co_one
    obtain ⟨p,pp,k,eq⟩ := Nat.exists_prime_and_dvd one
    have kpos : 0<k := by
      by_contra! nz
      have zero : k=0 := by omega
      simp only [zero,Nat.mul_zero] at eq
      omega
    have kl : k<u := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt kpos
    have pk : p∣u := ⟨k,eq⟩
    have ku : k∣u := ⟨p,by rw [eq,mul_comm]⟩
    have permitted := allowed p pp pk
    have nor : ¬p∣k := fun d => permitted.2 (eq ▸ Nat.mul_dvd_mul_left p d)
    have m := ih k kl kpos (by omega) (fun r rp rd =>
      ⟨(allowed r rp (rd.trans ku)).1,fun rr => (allowed r rp (rd.trans ku)).2 (rr.trans ku)⟩)
    have e : k*p=u := by rw [eq,mul_comm]
    simpa only [e] using (grow m p permitted.1 nor (e ▸ bound))

private theorem unspent {N P : Finset ℕ} (F : Forest N P) {p c : ℕ}
    (pm : p∈P) (above : 50000≤p) (pr : c.Prime) (odd : c≠2) (off : c∉N) (dvd : c∣p+1) :
    c∉spent := by
  intro cm
  have cert : ∀r∈spent,∃s∈fixed,r∣s+1 ∧ s<50000 := by decide +kernel
  obtain ⟨s,sm,sd,sl⟩ := cert c cm
  have eq := F.unique c pr odd off p pm s (F.inside sm) dvd sd
  omega

theorem small_covered {N P : Finset ℕ} (F : Forest N P) (p : ℕ) (pm : p∈P) (cap : p≤T) :
    p∈smallUniverse := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases low : p<50000
    · exact Finset.mem_union_left _ (F.small p pm low)
    have above : 50000≤p := by omega
    obtain ⟨pp,p2⟩ := F.primes p pm
    obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1≠0)
    have up : 0<u := by
      have parity := Nat.odd_iff.mp odd
      omega
    have kp : 0<k := by
      by_contra! bad
      have zero : k=0 := by omega
      rw [zero,pow_zero,one_mul] at eq
      have := Nat.odd_iff.mp odd
      have := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
      omega
    have le2 : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) kp)
    have doubled := Nat.mul_le_mul_right u le2
    have ul : u≤T/2 := by change p≤1000000000000 at cap; change u≤500000000000; omega
    have du : u∣p+1 := ⟨2^k,by rw [eq,mul_comm]⟩
    have ordfac (r : ℕ) (pr : r.Prime) (rd : r∣u) :
        r∈supportPool ∧ ¬r*r∣u := by
      have r2 : r≠2 := fun h => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (h ▸ rd))
      have rl := Nat.le_of_dvd up rd
      have exclude : r∉N := by
        intro rm
        have hi := F.floor r rm
        change u≤500000000000 at ul
        have e : r=500000000000 := by omega
        have parity := Nat.odd_iff.mp (pr.odd_of_ne_two r2)
        omega
      have step := rd.trans du
      have mem := F.child r pr r2 exclude p pm step
      have small := ih r (by omega) mem (by omega)
      have spentOut := unspent F pm above pr r2 exclude step
      have supp : r∈supportPool := by
        rcases Finset.mem_union.mp small with base|more
        · exact Finset.mem_union_left _ ((by decide : ∀q∈fixed,q∉spent → q∈free) r base spentOut)
        · exact Finset.mem_union_right _ more
      exact ⟨supp, fun rr => F.square r pr r2 exclude p pm (rr.trans du)⟩
    have uok := smooth_cofactor up ul ordfac
    have ksmall : k<40 := by
      by_contra! high
      have hpow := Nat.pow_le_pow_right (n:=2) (by decide) high
      have hmul := Nat.mul_le_mul_left (2^k) (by omega : 1≤u)
      norm_num at hpow
      change p≤1000000000000 at cap
      omega
    have res : p%3=1 := by
      have notplus : ¬3∣p+1 := fun d => unspent F pm above Nat.prime_three (by decide) (by
        intro yes; have := F.floor 3 yes; omega) d (by decide)
      have notp : ¬3∣p := fun d => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
        omega
      omega
    have row := rows uok ⟨k,ksmall⟩
    have back : 2^k*u-1=p := by omega
    change 50000≤2^k*u-1 → 2^k*u-1≤T → (2^k*u-1)%3=1 →
      _ ∨ 2^k*u-1∈candidates at row
    rw [back] at row
    rcases row above cap res with ⟨gt,lt,dv⟩|mem
    · rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
    · exact Finset.mem_union_right _ mem

end OMA.Large128.Kernel19423

/- An injective ordinary parent map has at most one escaping path per finite root. -/
namespace OMA.Large128.Kernel19423

theorem crossing_card (A C : Finset ℕ) (g : ℕ → ℕ) (separate : Disjoint C A)
    (cross : ∀p∈C,g p∈A)
    (unique : ∀p∈C∪A,∀q∈C∪A,g p∈A → g p=g q → p=q) :
    C.card ≤ (A.filter (fun p => g p∉A)).card := by
  let I := A.filter fun p => g p∈A
  have maps : Set.MapsTo g (C∪I : Finset ℕ) A := by
    intro p hp
    rcases Finset.mem_union.mp hp with c|i
    · exact cross p c
    · exact (Finset.mem_filter.mp i).2
  have sub : C∪I⊆C∪A := by
    intro p hp
    rcases Finset.mem_union.mp hp with c|i
    · exact Finset.mem_union_left _ c
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp i).1
  have inj : ((C∪I : Finset ℕ) : Set ℕ).InjOn g := fun p hp q hq e =>
    unique p (sub hp) q (sub hq) (maps hp) e
  have bound := Finset.card_le_card_of_injOn g maps inj
  have dj : Disjoint C I := separate.mono_right (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint dj] at bound
  have split := Finset.card_filter_add_card_filter_not (s:=A) (fun p => g p∈A)
  change I.card+(A.filter (fun p => g p∉A)).card=A.card at split
  omega

noncomputable def mersenneRoots : Finset ℕ := {3,7,31,8191,131071,524287,2147483647}

private noncomputable def obstacle (k : ℕ) : ℕ :=
  if 2∣k then 3 else if 3∣k then 7 else if 5∣k then 31 else if 7∣k then 127
  else if k=11 then 23 else if k=23 then 47 else if k=29 then 233 else 223

private theorem finite : ∀k : Fin 40, 2^(k:ℕ)-1∈insert 127 mersenneRoots ∨ 2^(k:ℕ)-1<2 ∨
    (1<obstacle k ∧ obstacle k<2^(k:ℕ)-1 ∧ obstacle k∣2^(k:ℕ)-1) := by decide +kernel

theorem small_mersenne {p k : ℕ} (pp : p.Prime) (cut : p≤T) (off : p≠127) (eq : p+1=2^k) :
    p∈mersenneRoots := by
  have kl : k<40 := by
    by_contra! high
    have big := Nat.pow_le_pow_right (n:=2) (by decide) high
    norm_num at big
    change p≤1000000000000 at cut
    omega
  have e : 2^k-1=p := by omega
  have row := finite ⟨k,kl⟩
  change 2^k-1∈insert 127 mersenneRoots ∨ 2^k-1<2 ∨ (1<obstacle k ∧ obstacle k<2^k-1 ∧ obstacle k∣2^k-1) at row
  rw [e] at row
  rcases row with mem|lo|⟨lb,ub,dv⟩
  · exact (Finset.mem_insert.mp mem).resolve_left off
  · exact (not_lt_of_ge pp.two_le lo).elim
  · rcases (Nat.dvd_prime pp).mp dv with one|self <;> omega

end OMA.Large128.Kernel19423

/- The selected ordinary child map and the seven roots below the cutoff. -/
namespace OMA.Large128.Kernel19423
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le)

abbrev Chosen (N : Finset ℕ) (g : ℕ → ℕ) :=
  ∀p : ℕ, g p∣p+1 ∧
    (g p=1 → ∀c : ℕ,c.Prime → c≠2 → c∣p+1 → c∈N) ∧
    (g p≠1 → (g p).Prime ∧ g p≠2 ∧ g p∉N) ∧
    (∀c : ℕ,c.Prime → c≠2 → c∉N → c∣p+1 → g p≤c)

abbrev smallPart (P : Finset ℕ) := P.filter (fun p => p≤T)
abbrev largePart (P : Finset ℕ) := P.filter (fun p => ¬p≤T)

theorem off_small_factor {N P : Finset ℕ} (F : Forest N P) {p r : ℕ} (pm : p∈P) (cut : p≤T)
    (rp : r.Prime) (r2 : r≠2) (step : r∣p+1) : r∉N := by
  have lim := two_mul_le rp r2 (F.primes p pm).1 (F.primes p pm).2 step
  intro rm
  have big := F.floor r rm
  change p≤1000000000000 at cut
  have er : r=500000000000 := by omega
  have parity := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  omega

theorem chosen_ne_one {N P : Finset ℕ} (F : Forest N P) {u : ℕ} (m : u∈P) : u≠1 := by
  rintro rfl
  exact Nat.not_prime_one (F.primes _ m).1

theorem cap_child {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g) {p : ℕ}
    (pm : p∈P) (cp : g p∈P) : g p<p := by
  obtain ⟨pr,odd,_⟩ := (hg p).2.2.1 (chosen_ne_one F cp)
  have le := two_mul_le pr odd (F.primes p pm).1 (F.primes p pm).2 (hg p).1
  have pos := pr.two_le
  omega

theorem distinct_children {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g)
    {p q : ℕ} (pm : p∈P) (qm : q∈P) (cp : g p∈P) (eq : g p=g q) : p=q := by
  obtain ⟨pr,odd,out⟩ := (hg p).2.2.1 (chosen_ne_one F cp)
  exact F.unique _ pr odd out p pm q qm (hg p).1 (eq ▸ (hg q).1)

theorem kernel_factors {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g) {p : ℕ}
    (pm : p∈P) (root : g p∉P) : ∀r : ℕ,r.Prime → r≠2 → r∣p+1 → r∈N := by
  by_cases one : g p=1
  · exact (hg p).2.1 one
  obtain ⟨pr,odd,out⟩ := (hg p).2.2.1 one
  exact (root (F.child _ pr odd out p pm (hg p).1)).elim

theorem root_below {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g) {p : ℕ}
    (m : p∈smallPart P) (stop : g p∉smallPart P) : p∈mersenneRoots := by
  obtain ⟨pm,cut⟩ := Finset.mem_filter.mp m
  have no : g p∉P := fun cp => stop (Finset.mem_filter.mpr ⟨cp,(cap_child F hg pm cp).le.trans cut⟩)
  have only := kernel_factors F hg pm no
  obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1≠0)
  have one : u=1 := by
    by_contra ne
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd ne
    have r2 : r≠2 := fun e => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (e ▸ rd))
    have step : r∣p+1 := rd.trans ⟨2^k,by rw [eq,mul_comm]⟩
    exact off_small_factor F pm cut rp r2 step (only r rp r2 step)
  have np : p≠127 := fun eq => (by decide : 127∉fixed) (eq ▸ F.small p pm (by omega))
  apply small_mersenne (F.primes p pm).1 cut np (k:=k)
  simpa only [one,mul_one] using eq

theorem at_most_seven_crossings {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g)
    {C : Finset ℕ} (large : C⊆largePart P) (touch : ∀p∈C,g p∈smallPart P) : C.card≤7 := by
  have outside : Disjoint C (smallPart P) := Finset.disjoint_left.mpr (fun _ hC hs =>
    (Finset.mem_filter.mp (large hC)).2 (Finset.mem_filter.mp hs).2)
  have inP : C∪smallPart P⊆P := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact (Finset.mem_filter.mp (large h)).1
    · exact (Finset.mem_filter.mp h).1
  have bound := crossing_card (smallPart P) C g outside touch
    (fun _ hp _ hq cp eq => distinct_children F hg (inP hp) (inP hq) (Finset.mem_filter.mp cp).1 eq)
  have span : (smallPart P).filter (fun q => g q∉smallPart P) ⊆ mersenneRoots := fun p hp =>
    root_below F hg (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  exact bound.trans ((Finset.card_le_card span).trans (by decide : mersenneRoots.card≤7))

end OMA.Large128.Kernel19423

/- Quantitative effects of a kernel product at most one plus one hundred-billionth. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
theorem ratio_tiny {N Z : Finset ℕ} (hZ : Z⊆N) (hNb : ∀z∈N, 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) :
    ∏z∈Z,(1+1/(z:ℚ)^2) ≤ 1+1/12500000000000000 := by
  have h1 : ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) := by
    calc ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ Z, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => by
            have hq : (25000 : ℚ) ≤ z := by exact_mod_cast hNb z (hZ hz)
            have hw : 1 / (z : ℚ) ≤ 1 / 25000 := one_div_le_one_div_of_le (by norm_num) hq
            have e1 : 1 / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
            have e2 : (1 : ℚ) / 125000 * (5 / (z : ℚ)) = 1 / 25000 * (1 / (z : ℚ)) := by ring
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
            linarith)
      _ ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod_of_subset_of_one_le hZ (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / 125000 * (5 / (z : ℚ)) := by positivity
              linarith)
  have h2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 125000) (by norm_num) (by norm_num)
    (fun z _ => by positivity)
  have h3 := h1.trans h2
  nlinarith

theorem smooth_tiny {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY5 : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,1/(u:ℚ) ≤ 1/5*(25000/24999)*(1/100000000000) := by
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le
          omega)⟩
      · obtain ⟨h0, _, hr⟩ := hU u hu'
        exact ⟨h0, hr⟩)
  rw [Finset.sum_insert h1U] at hs
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      ∏ z ∈ N, (1 + 1 / 5 * (25000 / 24999) * (5 / (z : ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      exact div_nonneg (by linarith) (by linarith)
    · have h : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      have e : (1 : ℚ) / 5 * (25000 / 24999) * (5 / (z : ℚ)) = 25000 / (24999 * (z : ℚ)) := by
        field_simp
      rw [e, div_le_iff₀ (by linarith)]
      have : (1 + 25000 / (24999 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 25000 / 24999 -
          25000 / (24999 * (z : ℚ)) := by
        field_simp
        ring
      rw [this]
      have : 25000 / (24999 * (z : ℚ)) ≤ 1 / 24999 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (25000 / 24999))
    (by norm_num) (by norm_num)
    (fun z hz => by
      have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      positivity)
  simp only [Nat.cast_one, div_one] at hs
  have hfin := hs.trans (hprod.trans hL2)
  have h0 : (0 : ℚ) ≤ 1 / 5 * (25000 / 24999) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 100000000001 / 100000000000 - 1 by
    linarith) h0]

/-- The constant C is free, so a new modular fiber table can be substituted directly. -/
theorem weighted_tiny {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) {C : ℚ} (C0 : 0≤C)
    (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,C/((u:ℚ)-1) ≤ C*(25000/24999)^2/500000000000 := by
  calc
    ∑u∈U,C/((u:ℚ)-1) ≤ ∑u∈U,(C*(25000/24999))*(1/(u:ℚ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have floor := (fiber_inputs (fun z hz => (hN z hz).2) (hU u hu)).1
      have uq : (25001:ℚ)≤u := by exact_mod_cast floor
      have frac : 1/((u:ℚ)-1) ≤ 25000/(24999*(u:ℚ)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      calc C/((u:ℚ)-1) = C*(1/((u:ℚ)-1)) := by ring
           _ ≤ C*(25000/(24999*(u:ℚ))) := mul_le_mul_of_nonneg_left frac C0
           _ = (C*(25000/24999))*(1/(u:ℚ)) := by ring
    _ = (C*(25000/24999))*(∑u∈U,1/(u:ℚ)) := (Finset.mul_sum ..).symm
    _ ≤ (C*(25000/24999))*(1/5*(25000/24999)*(1/100000000000)) :=
      mul_le_mul_of_nonneg_left (smooth_tiny hN hY U hU) (by positivity)
    _ = C*(25000/24999)^2/500000000000 := by ring

/-- Assemble the table and the thin-kernel hypothesis into one leaf certificate. -/
theorem nleaf_tiny {N P : Finset ℕ} {β : ℕ → ℚ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) (positive : ∀q∈P, 0≤β q)
    {C : ℚ} (C0 : 0≤C) (lt1 : C*(25000/24999)^2/500000000000<1)
    (fiber : FiberBound N P β (fun u => C/((u:ℚ)-1))) :
    KernelBound N P β (1/(1-C*(25000/24999)^2/500000000000)) := by
  apply nleaf3 (fun h => by have := (hN 3 h).2; omega) positive _ lt1 (weighted_tiny hN hY C0) fiber
  intro u hu
  have u0 : (25001:ℚ)≤u := by exact_mod_cast (fiber_inputs (fun z hz => (hN z hz).2) hu).1
  exact div_nonneg C0 (by linarith)




abbrev epsBound : ℚ := 100000000001/100000000000
abbrev leafCap : ℚ := 1/(1-2*(25000/24999)^2/500000000000)
abbrev kernelCap : ℚ := 1+1/12500000000000000
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

theorem kernel_leaf_bound {N P : Finset ℕ} (pr : ∀z∈N,z.Prime ∧ 25000≤z)
    (pp : ∀p∈P,2≤p) (thin : ∏z∈N,(1+5/(z:ℚ))≤epsBound) :
    KernelBound N P B leafCap := by
  apply nleaf_tiny pr thin (fun p hp => by
    have lb : (2:ℚ)≤p := by exact_mod_cast pp p hp
    exact div_nonneg (by linarith) (by linarith)) (by norm_num : (0:ℚ)≤2) (by norm_num)
  intro u _ ul u3 Q _ pts
  have upper := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11.fiber3 ul u3 Q pts
  refine upper.trans ?_
  have uq : (3:ℚ)≤u := by exact_mod_cast ul
  split_ifs
  · have h : 4/(3*(u:ℚ)-4)≤2/((u:ℚ)-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  · have h : 2/(3*(u:ℚ)-2)≤2/((u:ℚ)-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith

theorem very_large {N : Finset ℕ} (positive : ∀z∈N,0<z)
    (thin : ∏z∈N,(1+5/(z:ℚ))≤epsBound) : ∀z∈N, 500000000000≤z := by
  intro z hz
  have qz : (0:ℚ)<z := by exact_mod_cast positive z hz
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=fun t : ℕ => 1+5/(t:ℚ))
    (Finset.singleton_subset_iff.mpr hz) (fun t _ => by positivity)
    (fun t _ _ => by
      have : (0:ℚ)≤5/(t:ℚ) := by positivity
      linarith)
  rw [Finset.prod_singleton] at cmp
  change _≤100000000001/100000000000 at thin
  have frac : 5/(z:ℚ)≤1/100000000000 := by linarith [cmp.trans thin]
  rw [div_le_iff₀ qz] at frac
  exact_mod_cast (by linarith : (500000000000:ℚ)≤z)

end OMA.Large128.Kernel19423

/- The full tail beyond one trillion, including paths crossing from the ordinary small set. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128 (oddPart)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_child path_bound tail_bound B_step B_anti two_mul_le one_add_le_B)

abbrev mersenneCap : ℚ := ((T:ℚ)+1)/((T:ℚ)-3)
abbrev tailCap : ℚ := B T^7*(leafCap*mersenneCap)

theorem large_product {N P : Finset ℕ} (F : Forest N P) (pr : ∀z∈N,z.Prime)
    (thin : ∏z∈N,(1+5/(z:ℚ)) ≤ epsBound) : ∏p∈largePart P,w p ≤ tailCap := by
  obtain ⟨g,hg⟩ := exists_child N
  change Chosen N g at hg
  let R := largePart P
  let Z := R.filter fun q => g q∉R
  let C := Z.filter fun q => g q∈P
  let L := Z.filter fun q => g q∉P
  have rp : R⊆P := Finset.filter_subset _ _
  have zr : Z⊆R := Finset.filter_subset _ _
  have zl : L⊆Z := Finset.filter_subset _ _
  have zc : C⊆Z := Finset.filter_subset _ _
  have nn : ∀p∈P,0≤B p := by
    intro p hp
    have p2 : (2:ℚ)≤p := by exact_mod_cast (F.primes p hp).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have path : ∏p∈R,w p ≤ ∏q∈Z,B q := path_bound g B R.card R rfl
    (fun p hp => (F.primes p (rp hp)).1.pos)
    (fun _ hp cp => cap_child F hg (rp hp) (rp cp))
    (fun _ hp _ hq cp eq => distinct_children F hg (rp hp) (rp hq) (rp cp) eq)
    (fun p hp => one_add_le_B (F.primes p (rp hp)).1.two_le)
    (fun p hp cp => B_step (F.primes (g p) (rp cp)).1.two_le
      (two_mul_le (F.primes _ (rp cp)).1 (F.primes _ (rp cp)).2 (F.primes _ (rp hp)).1
        (F.primes _ (rp hp)).2 (hg p).1))
  have seven : C.card≤7 := at_most_seven_crossings F hg (Finset.Subset.trans zc zr) (fun p hp => by
    have cm := (Finset.mem_filter.mp hp).2
    have outside := (Finset.mem_filter.mp (zc hp)).2
    exact Finset.mem_filter.mpr ⟨cm,by
      by_contra cut
      exact outside (Finset.mem_filter.mpr ⟨cm,cut⟩)⟩)
  have cross : ∏p∈C,B p ≤ B T^7 := by
    calc ∏p∈C,B p ≤ ∏_p∈C,B T :=
           Finset.prod_le_prod (fun p hp => nn p (rp (zr (zc hp)))) (fun p hp => by
             have no := (Finset.mem_filter.mp (zr (zc hp))).2
             exact B_anti (by decide : 2≤T) (by omega))
         _ = B T^C.card := Finset.prod_const _
         _ ≤ B T^7 := pow_le_pow_right₀ (by norm_num [B,T]) seven
  have kernel := kernel_leaf_bound (fun z hz => ⟨pr z hz, by have := F.floor z hz; omega⟩)
    (fun p hp => (F.primes p hp).1.two_le) thin
  let H := L.filter fun q => oddPart q≠1
  let M := L.filter fun q => ¬oddPart q≠1
  have hr : ∏q∈H,B q ≤ leafCap := by
    apply kernel _ (fun q hq => rp (zr (zl (Finset.mem_filter.mp hq).1)))
    intro q hq
    obtain ⟨lq,ne⟩ := Finset.mem_filter.mp hq
    have qm := rp (zr (zl lq))
    have only := kernel_factors F hg qm (Finset.mem_filter.mp lq).2
    obtain ⟨qpr,q2⟩ := F.primes q qm
    have even : 2∣q+1 := by have := Nat.odd_iff.mp (qpr.odd_of_ne_two q2); omega
    have div : ¬3∣q+1 := fun d => by have := F.floor 3 (only 3 Nat.prime_three (by decide) d); omega
    have no : ¬3∣q := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qpr).mp dv
      have limit := (Finset.mem_filter.mp (zr (zl lq))).2
      change ¬q≤1000000000000 at limit
      omega
    exact ⟨even,by omega,ne,only⟩
  have mrep : ∀q∈M,∃k : ℕ,q+1=2^k := by
    intro q hq
    have one : oddPart q=1 := not_not.mp (Finset.mem_filter.mp hq).2
    have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^(q+1).factorization 2*oddPart q=q+1 at eq
    exact ⟨_,by simpa only [one,mul_one] using eq.symm⟩
  have mr : ∏q∈M,B q ≤ mersenneCap := by
    apply tail_bound M.card M T rfl (by decide)
    · intro q hq
      have no := (Finset.mem_filter.mp (zr (zl (Finset.mem_filter.mp hq).1))).2
      omega
    · intro q hq p hp lt
      obtain ⟨k,e⟩ := mrep q hq
      obtain ⟨j,d⟩ := mrep p hp
      have step : k<j := by
        by_contra! no
        have := Nat.pow_le_pow_right (n:=2) (by decide) no
        omega
      have powlim := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤j by omega)
      rw [pow_succ] at powlim
      omega
  have lprod : ∏q∈L,B q ≤ leafCap*mersenneCap := by
    rw [←Finset.prod_filter_mul_prod_filter_not L (fun q => oddPart q≠1) B]
    exact mul_le_mul hr mr
      (Finset.prod_nonneg fun q hq => nn q (rp (zr (zl (Finset.mem_filter.mp hq).1))))
      (by norm_num [leafCap])
  apply path.trans
  rw [←Finset.prod_filter_mul_prod_filter_not Z (fun q => g q∈P) B]
  exact mul_le_mul cross lprod (Finset.prod_nonneg fun q hq => nn q (rp (zr (zl hq))))
    (by norm_num [B,T])

end OMA.Large128.Kernel19423

/- Quantitative cardinality and third-prime consequences of admissibility. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem bounded_third {N : Finset ℕ} (gap : ∀z∈N,N.card+3≤z)
    (admissible : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (mass : epsBound < ∏z∈N,(1+5/(z:ℚ))) (first : 59649589127497217∈N) :
    N.card≤954000000 ∧ ∃z∈N,z≠59649589127497217 ∧ z<500000000000000000000 := by
  change (100000000001:ℚ)/100000000000 < _ at mass
  let g := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))-1
  have identity : ∀z∈N, g z=((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ)) := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    have nonzero : (z:ℚ)-2-(N.card:ℚ)≠0 := by linarith
    dsimp [g]
    field_simp
    ring
  have nn : ∀z∈N,0≤g z := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    rw [identity z hz]
    exact div_nonneg (by positivity) (by linarith)
  have card : N.card≤954000000 := by
    by_contra! many
    have big : (954000001:ℚ)≤N.card := by exact_mod_cast many
    have cmp : ∏z∈N,(1+5/(z:ℚ)) ≤ ∏z∈N,(1+(5/954000004)*g z) := by
      apply Finset.prod_le_prod (fun z _ => by positivity)
      intro z hz
      have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
      rw [identity z hz]
      have fac : 1≤(5/954000004:ℚ)*((N.card:ℚ)+3)/5 := by linarith
      have den : 0<(z:ℚ)-2-(N.card:ℚ) := by linarith
      have z0 : 0<(z:ℚ) := by linarith
      have lo : 5/(z:ℚ) ≤ 5/((z:ℚ)-2-(N.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) den (by linarith)
      have prod := mul_le_mul_of_nonneg_right fac (div_nonneg (by norm_num : (0:ℚ)≤5) den.le)
      rw [one_mul] at prod
      calc 1+5/(z:ℚ) ≤ 1+(5/954000004)*((N.card:ℚ)+3)/5*(5/((z:ℚ)-2-(N.card:ℚ))) := by linarith
           _ = 1+5/954000004*(((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ))) := by ring
    have limit := cmp.trans (prod_one_add_mul_le N g (5/954000004) (by norm_num) (by norm_num) nn)
    have raw : ∏z∈N,(1+g z) = ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) :=
      Finset.prod_congr rfl fun z _ => by dsimp [g]; ring
    rw [raw] at limit
    linarith
  refine ⟨card,?_⟩
  by_contra! high
  let E := N.erase 59649589127497217
  have remain : ∑z∈E,5/(z:ℚ) ≤ 954000000*(5/500000000000000000000) := by
    calc ∑z∈E,5/(z:ℚ) ≤ ∑_z∈E,(5/500000000000000000000 : ℚ) := by
           apply Finset.sum_le_sum
           intro z hz
           obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
           exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast high z mem ne)
         _ = (E.card:ℚ)*(5/500000000000000000000) := by simp
         _ ≤ 954000000*(5/500000000000000000000) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le.trans card) (by norm_num)
  have sum : ∑z∈N,5/(z:ℚ) ≤ 5/(59649589127497217:ℚ) + 954000000*(5/500000000000000000000) := by
    rw [←Finset.add_sum_erase N (fun z => 5/(z:ℚ)) first]
    exact add_le_add le_rfl remain
  have up := product_from_sum N (fun z => 5/(z:ℚ)) (fun _ _ => by positivity) (by norm_num) sum
  exact (not_lt_of_ge (up.trans (by norm_num))) mass

end OMA.Large128.Kernel19423

/- Finite ordinary-support bound in the 19423 branch.
The search uses the increasing list in Candidates19423.lean. At each row,
a missing odd prime divisor of p+1 forbids p. Two rows may not use the same
divisor. Retained rows increase the two rational enclosures of the product;
all 20-place roundings and all numerical leaf bounds are checked by the kernel.
-/


namespace OMA.Large128.Kernel19423
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private abbrev scale (n : ℕ) : ℚ := n / 100000000000000000000
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private abbrev cap : ℚ := 2 / (1 + 28 / 1000000000000)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private abbrev total (A : Finset ℕ) : ℚ := ∏ p ∈ A, w p
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private noncomputable def picked (A : Finset ℕ) (xs : List ℕ) : ℚ :=
  (xs.map fun p => if p ∈ A then w p else 1).prod

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem picked_step (A : Finset ℕ) (p : ℕ) (xs : List ℕ) :
    picked A (p :: xs) = (if p ∈ A then w p else 1) * picked A xs := by
  simp [picked]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem one_w (p : ℕ) : 1 ≤ w p := by
  have h : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
  dsimp [w]
  linarith

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem one_picked (A : Finset ℕ) (xs : List ℕ) : 1 ≤ picked A xs := by
  induction xs with
  | nil => simp [picked]
  | cons p xs ih =>
    rw [picked_step]
    apply one_le_mul_of_one_le_of_one_le _ ih
    split <;> first | exact one_w _ | rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem picked_upper {A : Finset ℕ} {p H H' : ℕ} {xs : List ℕ}
    (tail : picked A xs ≤ scale H) (rounded : w p * scale H ≤ scale H') :
    picked A (p :: xs) ≤ scale H' := by
  rw [picked_step]
  refine (mul_le_mul ?_ tail (by linarith [one_picked A xs]) (by linarith [one_w p])).trans rounded
  split <;> first | rfl | exact one_w p

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private noncomputable def box (A : Finset ℕ) (xs : List ℕ) (lo hi : ℕ) : Prop :=
  scale lo * picked A xs ≤ total A ∧ total A ≤ scale hi * picked A xs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem drop_row {A : Finset ℕ} {p lo hi : ℕ} {xs : List ℕ}
    (h : box A (p :: xs) lo hi) (hm : p ∉ A) : box A xs lo hi := by
  simpa only [box, picked_step, if_neg hm, one_mul] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem take_row {A : Finset ℕ} {p lo hi lo' hi' : ℕ} {xs : List ℕ}
    (h : box A (p :: xs) lo hi) (hm : p ∈ A)
    (low : scale lo' ≤ scale lo * w p) (high : scale hi * w p ≤ scale hi') :
    box A xs lo' hi' := by
  have ht : 0 ≤ picked A xs := le_trans (by decide : (0:ℚ) ≤ 1) (one_picked A xs)
  simp only [box, picked_step, if_pos hm, ← mul_assoc] at h
  exact ⟨(mul_le_mul_of_nonneg_right low ht).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right high ht)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem below_cap {A : Finset ℕ} {lo hi H : ℕ} {xs : List ℕ}
    (h : box A xs lo hi) (tail : picked A xs ≤ scale H)
    (bound : scale hi * scale H ≤ cap) : total A ≤ cap :=
  h.2.trans ((mul_le_mul_of_nonneg_left tail (by dsimp [scale]; positivity)).trans bound)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem over_budget {A : Finset ℕ} {lo hi : ℕ} {xs : List ℕ}
    (h : box A xs lo hi) (budget : total A ≤ 2) (excess : 2 < scale lo) : total A ≤ cap := by
  have hmin := le_mul_of_one_le_right (show 0 ≤ scale lo by dsimp [scale]; positivity) (one_picked A xs)
  exact (not_lt_of_ge budget (excess.trans_le (hmin.trans h.1))).elim

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private structure Input (A : Finset ℕ) : Prop where
  base : fixed ⊆ A
  inside : A ⊆ smallUniverse
  budget : total A ≤ 2
  closure : ∀p∈A, ∀c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈A
  unique : ∀c∈A, ∀p∈A, ∀q∈A, c∣p+1 → c∣q+1 → p=q

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem absent_parent {A : Finset ℕ} (h : Input A) {p c : ℕ}
    (hm : c ∉ A) (pr : c.Prime) (odd : c ≠ 2) (dv : c ∣ p+1) : p ∉ A :=
  fun hp => hm (h.closure p hp c pr odd dv)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem double_supply {A : Finset ℕ} (h : Input A) {p c q : ℕ}
    (hc : c∈A) (hq : q∈A) (ne : p≠q) (dp : c∣p+1) (dq : c∣q+1) : p∉A :=
  fun hp => ne (h.unique c hc p hp q hq dp dq)


/- Binary exponentiation and Lucas certificates adapted from the Erdős 1052
   prime-index certificates OMA.Eleven47Pow and OMA.Eleven47Pratt. -/
namespace FiniteCapPratt
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
noncomputable def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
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



end FiniteCapPratt


set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime97 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime103 : Nat.Prime 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime137 : Nat.Prime 137 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime157 : Nat.Prime 157 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime167 : Nat.Prime 167 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime179 : Nat.Prime 179 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime191 : Nat.Prime 191 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime223 : Nat.Prime 223 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime239 : Nat.Prime 239 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime241 : Nat.Prime 241 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime269 : Nat.Prime 269 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime337 : Nat.Prime 337 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime419 : Nat.Prime 419 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime433 : Nat.Prime 433 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime643 : Nat.Prime 643 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime653 : Nat.Prime 653 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime661 : Nat.Prime 661 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime743 : Nat.Prime 743 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime823 : Nat.Prime 823 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1009 : Nat.Prime 1009 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1103 : Nat.Prime 1103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1217 : Nat.Prime 1217 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1297 : Nat.Prime 1297 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1327 : Nat.Prime 1327 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1567 : Nat.Prime 1567 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1607 : Nat.Prime 1607 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime3499 : Nat.Prime 3499 := by
  apply FiniteCapPratt.certify 3499 2 12 [2,3,11,53]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,11,53] : List ℕ), r = 2 ∨ r = 3 ∨ r = 11 ∨ r = 53 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime53
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime3761 : Nat.Prime 3761 := by
  apply FiniteCapPratt.certify 3761 3 12 [2,2,2,2,5,47]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,5,47] : List ℕ), r = 2 ∨ r = 5 ∨ r = 47 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime47
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime3919 : Nat.Prime 3919 := by
  apply FiniteCapPratt.certify 3919 3 12 [2,3,653]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,653] : List ℕ), r = 2 ∨ r = 3 ∨ r = 653 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime653
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime5849 : Nat.Prime 5849 := by
  apply FiniteCapPratt.certify 5849 3 13 [2,2,2,17,43]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,17,43] : List ℕ), r = 2 ∨ r = 17 ∨ r = 43 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime43
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime6269 : Nat.Prime 6269 := by
  apply FiniteCapPratt.certify 6269 2 13 [2,2,1567]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,1567] : List ℕ), r = 2 ∨ r = 1567 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime1567
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime8737 : Nat.Prime 8737 := by
  apply FiniteCapPratt.certify 8737 5 14 [2,2,2,2,2,3,7,13]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,3,7,13] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 13 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime13
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime11699 : Nat.Prime 11699 := by
  apply FiniteCapPratt.certify 11699 2 14 [2,5849]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,5849] : List ℕ), r = 2 ∨ r = 5849 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime5849
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime12539 : Nat.Prime 12539 := by
  apply FiniteCapPratt.certify 12539 2 14 [2,6269]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,6269] : List ℕ), r = 2 ∨ r = 6269 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime6269
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime13997 : Nat.Prime 13997 := by
  apply FiniteCapPratt.certify 13997 2 14 [2,2,3499]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3499] : List ℕ), r = 2 ∨ r = 3499 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime3499
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime23399 : Nat.Prime 23399 := by
  apply FiniteCapPratt.certify 23399 17 15 [2,11699]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,11699] : List ℕ), r = 2 ∨ r = 11699 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime11699
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime26317 : Nat.Prime 26317 := by
  apply FiniteCapPratt.certify 26317 6 15 [2,2,3,3,17,43]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,3,17,43] : List ℕ), r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 43 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime43
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime54983 : Nat.Prime 54983 := by
  apply FiniteCapPratt.certify 54983 5 16 [2,37,743]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,37,743] : List ℕ), r = 2 ∨ r = 37 ∨ r = 743 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime37
    · exact prime743
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime85331 : Nat.Prime 85331 := by
  apply FiniteCapPratt.certify 85331 2 17 [2,5,7,23,53]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,5,7,23,53] : List ℕ), r = 2 ∨ r = 5 ∨ r = 7 ∨ r = 23 ∨ r = 53 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime23
    · exact prime53
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime100069 : Nat.Prime 100069 := by
  apply FiniteCapPratt.certify 100069 10 17 [2,2,3,31,269]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,31,269] : List ℕ), r = 2 ∨ r = 3 ∨ r = 31 ∨ r = 269 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime269
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime262111 : Nat.Prime 262111 := by
  apply FiniteCapPratt.certify 262111 13 18 [2,3,5,8737]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,5,8737] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 8737 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime8737
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime329899 : Nat.Prime 329899 := by
  apply FiniteCapPratt.certify 329899 2 19 [2,3,54983]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,54983] : List ℕ), r = 2 ∨ r = 3 ∨ r = 54983 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime54983
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime335893 : Nat.Prime 335893 := by
  apply FiniteCapPratt.certify 335893 2 19 [2,2,3,23,1217]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,23,1217] : List ℕ), r = 2 ∨ r = 3 ∨ r = 23 ∨ r = 1217 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime1217
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime524221 : Nat.Prime 524221 := by
  apply FiniteCapPratt.certify 524221 2 19 [2,2,3,5,8737]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,5,8737] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 8737 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime8737
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime524287 : Nat.Prime 524287 := by
  apply FiniteCapPratt.certify 524287 3 19 [2,3,3,3,7,19,73]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,3,7,19,73] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 19 ∨ r = 73 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
    · exact prime73
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime847219 : Nat.Prime 847219 := by
  apply FiniteCapPratt.certify 847219 2 20 [2,3,337,419]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,337,419] : List ℕ), r = 2 ∨ r = 3 ∨ r = 337 ∨ r = 419 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime337
    · exact prime419
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1023973 : Nat.Prime 1023973 := by
  apply FiniteCapPratt.certify 1023973 6 20 [2,2,3,85331]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,85331] : List ℕ), r = 2 ∨ r = 3 ∨ r = 85331 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime85331
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1048447 : Nat.Prime 1048447 := by
  apply FiniteCapPratt.certify 1048447 5 20 [2,3,3,7,53,157]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,7,53,157] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 53 ∨ r = 157 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime53
    · exact prime157
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1048573 : Nat.Prime 1048573 := by
  apply FiniteCapPratt.certify 1048573 2 20 [2,2,3,3,3,7,19,73]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,3,3,7,19,73] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 19 ∨ r = 73 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
    · exact prime73
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1769281 : Nat.Prime 1769281 := by
  apply FiniteCapPratt.certify 1769281 7 21 [2,2,2,2,2,2,3,5,19,97]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,2,3,5,19,97] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 19 ∨ r = 97 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime19
    · exact prime97
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime2015359 : Nat.Prime 2015359 := by
  apply FiniteCapPratt.certify 2015359 3 21 [2,3,335893]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,335893] : List ℕ), r = 2 ∨ r = 3 ∨ r = 335893 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime335893
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime2031103 : Nat.Prime 2031103 := by
  apply FiniteCapPratt.certify 2031103 3 21 [2,3,3,3,29,1297]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,3,29,1297] : List ℕ), r = 2 ∨ r = 3 ∨ r = 29 ∨ r = 1297 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime1297
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime2096893 : Nat.Prime 2096893 := by
  apply FiniteCapPratt.certify 2096893 2 21 [2,2,3,3,7,53,157]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,3,7,53,157] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 53 ∨ r = 157 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime53
    · exact prime157
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime4194271 : Nat.Prime 4194271 := by
  apply FiniteCapPratt.certify 4194271 6 22 [2,3,3,5,29,1607]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,5,29,1607] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 29 ∨ r = 1607 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime29
    · exact prime1607
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime5107439 : Nat.Prime 5107439 := by
  apply FiniteCapPratt.certify 5107439 14 23 [2,7,97,3761]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,7,97,3761] : List ℕ), r = 2 ∨ r = 7 ∨ r = 97 ∨ r = 3761 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime97
    · exact prime3761
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime7077127 : Nat.Prime 7077127 := by
  apply FiniteCapPratt.certify 7077127 3 23 [2,3,7,167,1009]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,7,167,1009] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 167 ∨ r = 1009 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime167
    · exact prime1009
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime8662657 : Nat.Prime 8662657 := by
  apply FiniteCapPratt.certify 8662657 7 24 [2,2,2,2,2,2,2,3,17,1327]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,2,2,3,17,1327] : List ℕ), r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 1327 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime1327
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime10239731 : Nat.Prime 10239731 := by
  apply FiniteCapPratt.certify 10239731 2 24 [2,5,1023973]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,5,1023973] : List ℕ), r = 2 ∨ r = 5 ∨ r = 1023973 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime1023973
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime14154247 : Nat.Prime 14154247 := by
  apply FiniteCapPratt.certify 14154247 3 24 [2,3,3,23,179,191]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,23,179,191] : List ℕ), r = 2 ∨ r = 3 ∨ r = 23 ∨ r = 179 ∨ r = 191 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime179
    · exact prime191
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime16248703 : Nat.Prime 16248703 := by
  apply FiniteCapPratt.certify 16248703 3 24 [2,3,17,241,661]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,17,241,661] : List ℕ), r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 241 ∨ r = 661 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime241
    · exact prime661
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime16777183 : Nat.Prime 16777183 := by
  apply FiniteCapPratt.certify 16777183 3 24 [2,3,223,12539]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,223,12539] : List ℕ), r = 2 ∨ r = 3 ∨ r = 223 ∨ r = 12539 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime223
    · exact prime12539
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime25207009 : Nat.Prime 25207009 := by
  apply FiniteCapPratt.certify 25207009 19 25 [2,2,2,2,2,3,67,3919]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,3,67,3919] : List ℕ), r = 2 ∨ r = 3 ∨ r = 67 ∨ r = 3919 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime67
    · exact prime3919
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime31577233 : Nat.Prime 31577233 := by
  apply FiniteCapPratt.certify 31577233 11 25 [2,2,2,2,3,47,13997]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,3,47,13997] : List ℕ), r = 2 ∨ r = 3 ∨ r = 47 ∨ r = 13997 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime47
    · exact prime13997
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime33554167 : Nat.Prime 33554167 := by
  apply FiniteCapPratt.certify 33554167 3 25 [2,3,239,23399]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,239,23399] : List ℕ), r = 2 ∨ r = 3 ∨ r = 239 ∨ r = 23399 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime239
    · exact prime23399
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime56616991 : Nat.Prime 56616991 := by
  apply FiniteCapPratt.certify 56616991 3 26 [2,3,5,29,59,1103]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,5,29,59,1103] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 29 ∨ r = 59 ∨ r = 1103 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime29
    · exact prime59
    · exact prime1103
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime67108351 : Nat.Prime 67108351 := by
  apply FiniteCapPratt.certify 67108351 6 26 [2,3,5,5,17,26317]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,5,5,17,26317] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 17 ∨ r = 26317 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime17
    · exact prime26317
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime116916223 : Nat.Prime 116916223 := by
  apply FiniteCapPratt.certify 116916223 6 27 [2,3,23,847219]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,23,847219] : List ℕ), r = 2 ∨ r = 3 ∨ r = 23 ∨ r = 847219 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime847219
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime259979263 : Nat.Prime 259979263 := by
  apply FiniteCapPratt.certify 259979263 3 28 [2,3,433,100069]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,433,100069] : List ℕ), r = 2 ∨ r = 3 ∨ r = 433 ∨ r = 100069 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime433
    · exact prime100069
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime519962623 : Nat.Prime 519962623 := by
  apply FiniteCapPratt.certify 519962623 3 29 [2,3,43,2015359]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,43,2015359] : List ℕ), r = 2 ∨ r = 3 ∨ r = 43 ∨ r = 2015359 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime2015359
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1108813087 : Nat.Prime 1108813087 := by
  apply FiniteCapPratt.certify 1108813087 3 31 [2,3,3,29,29,89,823]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,29,29,89,823] : List ℕ), r = 2 ∨ r = 3 ∨ r = 29 ∨ r = 89 ∨ r = 823 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime89
    · exact prime823
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime1272750343 : Nat.Prime 1272750343 := by
  apply FiniteCapPratt.certify 1272750343 3 31 [2,3,643,329899]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,643,329899] : List ℕ), r = 2 ∨ r = 3 ∨ r = 643 ∨ r = 329899 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime643
    · exact prime329899
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime2147205121 : Nat.Prime 2147205121 := by
  apply FiniteCapPratt.certify 2147205121 7 31 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,8737]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,8737] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 8737 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime8737
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime3156397303 : Nat.Prime 3156397303 := by
  apply FiniteCapPratt.certify 3156397303 3 32 [2,3,103,5107439]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,103,5107439] : List ℕ), r = 2 ∨ r = 3 ∨ r = 103 ∨ r = 5107439 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime103
    · exact prime5107439
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime3220877767 : Nat.Prime 3220877767 := by
  apply FiniteCapPratt.certify 3220877767 3 32 [2,3,17,31577233]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,17,31577233] : List ℕ), r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 31577233 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime31577233
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime25251176647 : Nat.Prime 25251176647 := by
  apply FiniteCapPratt.certify 25251176647 3 35 [2,3,3,137,10239731]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,137,10239731] : List ℕ), r = 2 ∨ r = 3 ∨ r = 137 ∨ r = 10239731 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime137
    · exact prime10239731
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime57975799807 : Nat.Prime 57975799807 := by
  apply FiniteCapPratt.certify 57975799807 7 36 [2,3,3,3220877767]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,3220877767] : List ℕ), r = 2 ∨ r = 3 ∨ r = 3220877767 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime3220877767
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem prime266186015041 : Nat.Prime 266186015041 := by
  apply FiniteCapPratt.certify 266186015041 13 38 [2,2,2,2,2,2,3,5,11,25207009]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,2,3,5,11,25207009] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 11 ∨ r = 25207009 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime11
    · exact prime25207009
  · decide +kernel

private noncomputable def suffix90 : List ℕ := []

private noncomputable def suffix89 : List ℕ := 957659420671 :: suffix90

private noncomputable def suffix88 : List ℕ := 927613313281 :: suffix89

private noncomputable def suffix87 : List ℕ := 927606013951 :: suffix88

private noncomputable def suffix86 : List ℕ := 834314167327 :: suffix87

private noncomputable def suffix85 : List ℕ := 808037652703 :: suffix86

private noncomputable def suffix84 : List ℕ := 567712300543 :: suffix85

private noncomputable def suffix83 : List ℕ := 567646652977 :: suffix84

private noncomputable def suffix82 : List ℕ := 549686607871 :: suffix83

private noncomputable def suffix81 : List ℕ := 532372030081 :: suffix82

private noncomputable def suffix80 : List ℕ := 515668616257 :: suffix81

private noncomputable def suffix79 : List ℕ := 478830393343 :: suffix80

private noncomputable def suffix78 : List ℕ := 449199206593 :: suffix79

private noncomputable def suffix77 : List ℕ := 325863244831 :: suffix78

private noncomputable def suffix76 : List ℕ := 274918075441 :: suffix77

private noncomputable def suffix75 : List ℕ := 274842779713 :: suffix76

private noncomputable def suffix74 : List ℕ := 274842779647 :: suffix75

private noncomputable def suffix73 : List ℕ := 274842255487 :: suffix74

private noncomputable def suffix72 : List ℕ := 274810540063 :: suffix73

private noncomputable def suffix71 : List ℕ := 266218004677 :: suffix72

private noncomputable def suffix70 : List ℕ := 266187984991 :: suffix71

private noncomputable def suffix69 : List ℕ := 266186015041 :: suffix70

private noncomputable def suffix68 : List ℕ := 231874874353 :: suffix69

private noncomputable def suffix67 : List ℕ := 141928988671 :: suffix68

private noncomputable def suffix66 : List ℕ := 141911646973 :: suffix67

private noncomputable def suffix65 : List ℕ := 137437872127 :: suffix66

private noncomputable def suffix64 : List ℕ := 137422045183 :: suffix65

private noncomputable def suffix63 : List ℕ := 133110050911 :: suffix64

private noncomputable def suffix62 : List ℕ := 119721977887 :: suffix63

private noncomputable def suffix61 : List ℕ := 115951599613 :: suffix62

private noncomputable def suffix60 : List ℕ := 70955831677 :: suffix61

private noncomputable def suffix59 : List ℕ := 68718952447 :: suffix60

private noncomputable def suffix58 : List ℕ := 61816720351 :: suffix59

private noncomputable def suffix57 : List ℕ := 59860992511 :: suffix58

private noncomputable def suffix56 : List ℕ := 57975824383 :: suffix57

private noncomputable def suffix55 : List ℕ := 57975799807 :: suffix56

private noncomputable def suffix54 : List ℕ := 39449568337 :: suffix55

private noncomputable def suffix53 : List ℕ := 33277345663 :: suffix54

private noncomputable def suffix52 : List ℕ := 25251178423 :: suffix53

private noncomputable def suffix51 : List ℕ := 25251176647 :: suffix52

private noncomputable def suffix50 : List ℕ := 16636772863 :: suffix51

private noncomputable def suffix49 : List ℕ := 16636749061 :: suffix50

private noncomputable def suffix48 : List ℕ := 15454180087 :: suffix49

private noncomputable def suffix47 : List ℕ := 8588877823 :: suffix48

private noncomputable def suffix46 : List ℕ := 7482616927 :: suffix47

private noncomputable def suffix45 : List ℕ := 7246974463 :: suffix46

private noncomputable def suffix44 : List ℕ := 5091590143 :: suffix45

private noncomputable def suffix43 : List ℕ := 4159700983 :: suffix44

private noncomputable def suffix42 : List ℕ := 4159668223 :: suffix43

private noncomputable def suffix41 : List ℕ := 3156397303 :: suffix42

private noncomputable def suffix40 : List ℕ := 2147483647 :: suffix41

private noncomputable def suffix39 : List ℕ := 2147477503 :: suffix40

private noncomputable def suffix38 : List ℕ := 2147205121 :: suffix39

private noncomputable def suffix37 : List ℕ := 2079833983 :: suffix38

private noncomputable def suffix36 : List ℕ := 1272750343 :: suffix37

private noncomputable def suffix35 : List ℕ := 1108813087 :: suffix36

private noncomputable def suffix34 : List ℕ := 1073733343 :: suffix35

private noncomputable def suffix33 : List ℕ := 1039917313 :: suffix34

private noncomputable def suffix32 : List ℕ := 636452863 :: suffix33

private noncomputable def suffix31 : List ℕ := 616408327 :: suffix32

private noncomputable def suffix30 : List ℕ := 554410111 :: suffix31

private noncomputable def suffix29 : List ℕ := 536866807 :: suffix30

private noncomputable def suffix28 : List ℕ := 519962623 :: suffix29

private noncomputable def suffix27 : List ℕ := 452936191 :: suffix28

private noncomputable def suffix26 : List ℕ := 277205023 :: suffix27

private noncomputable def suffix25 : List ℕ := 259979263 :: suffix26

private noncomputable def suffix24 : List ℕ := 233803903 :: suffix25

private noncomputable def suffix23 : List ℕ := 116916223 :: suffix24

private noncomputable def suffix22 : List ℕ := 67108351 :: suffix23

private noncomputable def suffix21 : List ℕ := 56616991 :: suffix22

private noncomputable def suffix20 : List ℕ := 33554167 :: suffix21

private noncomputable def suffix19 : List ℕ := 28308493 :: suffix20

private noncomputable def suffix18 : List ℕ := 17325313 :: suffix19

private noncomputable def suffix17 : List ℕ := 16777183 :: suffix18

private noncomputable def suffix16 : List ℕ := 16248823 :: suffix17

private noncomputable def suffix15 : List ℕ := 16248703 :: suffix16

private noncomputable def suffix14 : List ℕ := 14154247 :: suffix15

private noncomputable def suffix13 : List ℕ := 8662657 :: suffix14

private noncomputable def suffix12 : List ℕ := 7077127 :: suffix13

private noncomputable def suffix11 : List ℕ := 4194271 :: suffix12

private noncomputable def suffix10 : List ℕ := 2096893 :: suffix11

private noncomputable def suffix9 : List ℕ := 2031103 :: suffix10

private noncomputable def suffix8 : List ℕ := 1769281 :: suffix9

private noncomputable def suffix7 : List ℕ := 1048573 :: suffix8

private noncomputable def suffix6 : List ℕ := 1048447 :: suffix7

private noncomputable def suffix5 : List ℕ := 524287 :: suffix6

private noncomputable def suffix4 : List ℕ := 524221 :: suffix5

private noncomputable def suffix3 : List ℕ := 262111 :: suffix4

private noncomputable def suffix2 : List ℕ := 155383 :: suffix3

private noncomputable def suffix1 : List ℕ := 131071 :: suffix2

private noncomputable def suffix0 : List ℕ := 126943 :: suffix1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail90 (A : Finset ℕ) : picked A suffix90 ≤ scale 100000000000000000000 := by
  norm_num [picked,suffix90,scale]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail89 (A : Finset ℕ) : picked A suffix89 ≤ scale 100000000000104421257 :=
  picked_upper (tail90 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail88 (A : Finset ℕ) : picked A suffix88 ≤ scale 100000000000212224799 :=
  picked_upper (tail89 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail87 (A : Finset ℕ) : picked A suffix87 ≤ scale 100000000000320029189 :=
  picked_upper (tail88 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail86 (A : Finset ℕ) : picked A suffix86 ≤ scale 100000000000439888115 :=
  picked_upper (tail87 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail85 (A : Finset ℕ) : picked A suffix85 ≤ scale 100000000000563644725 :=
  picked_upper (tail86 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail84 (A : Finset ℕ) : picked A suffix84 ≤ scale 100000000000739790284 :=
  picked_upper (tail85 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail83 (A : Finset ℕ) : picked A suffix83 ≤ scale 100000000000915956214 :=
  picked_upper (tail84 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail82 (A : Finset ℕ) : picked A suffix82 ≤ scale 100000000001097878056 :=
  picked_upper (tail83 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail81 (A : Finset ℕ) : picked A suffix81 ≤ scale 100000000001285716625 :=
  picked_upper (tail82 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail80 (A : Finset ℕ) : picked A suffix80 ≤ scale 100000000001479639616 :=
  picked_upper (tail81 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail79 (A : Finset ℕ) : picked A suffix79 ≤ scale 100000000001688481832 :=
  picked_upper (tail80 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail78 (A : Finset ℕ) : picked A suffix78 ≤ scale 100000000001911100213 :=
  picked_upper (tail79 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail77 (A : Finset ℕ) : picked A suffix77 ≤ scale 100000000002217977413 :=
  picked_upper (tail78 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail76 (A : Finset ℕ) : picked A suffix76 ≤ scale 100000000002581722139 :=
  picked_upper (tail77 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail75 (A : Finset ℕ) : picked A suffix75 ≤ scale 100000000002945566517 :=
  picked_upper (tail76 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail74 (A : Finset ℕ) : picked A suffix74 ≤ scale 100000000003309410895 :=
  picked_upper (tail75 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail73 (A : Finset ℕ) : picked A suffix73 ≤ scale 100000000003673255967 :=
  picked_upper (tail74 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail72 (A : Finset ℕ) : picked A suffix72 ≤ scale 100000000004037143029 :=
  picked_upper (tail73 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail71 (A : Finset ℕ) : picked A suffix71 ≤ scale 100000000004412775024 :=
  picked_upper (tail72 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail70 (A : Finset ℕ) : picked A suffix70 ≤ scale 100000000004788449381 :=
  picked_upper (tail71 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail69 (A : Finset ℕ) : picked A suffix69 ≤ scale 100000000005164126518 :=
  picked_upper (tail70 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail68 (A : Finset ℕ) : picked A suffix68 ≤ scale 100000000005595393599 :=
  picked_upper (tail69 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail67 (A : Finset ℕ) : picked A suffix67 ≤ scale 100000000006299971297 :=
  picked_upper (tail68 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail66 (A : Finset ℕ) : picked A suffix66 ≤ scale 100000000007004635095 :=
  picked_upper (tail67 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail65 (A : Finset ℕ) : picked A suffix65 ≤ scale 100000000007732236582 :=
  picked_upper (tail66 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail64 (A : Finset ℕ) : picked A suffix64 ≤ scale 100000000008459921867 :=
  picked_upper (tail65 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail63 (A : Finset ℕ) : picked A suffix63 ≤ scale 100000000009211179938 :=
  picked_upper (tail64 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail62 (A : Finset ℕ) : picked A suffix62 ≤ scale 100000000010046448465 :=
  picked_upper (tail63 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail61 (A : Finset ℕ) : picked A suffix61 ≤ scale 100000000010908877275 :=
  picked_upper (tail62 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail60 (A : Finset ℕ) : picked A suffix60 ≤ scale 100000000012318204707 :=
  picked_upper (tail61 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail59 (A : Finset ℕ) : picked A suffix59 ≤ scale 100000000013773407333 :=
  picked_upper (tail60 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail58 (A : Finset ℕ) : picked A suffix58 ≤ scale 100000000015391092637 :=
  picked_upper (tail59 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail57 (A : Finset ℕ) : picked A suffix57 ≤ scale 100000000017061629590 :=
  picked_upper (tail58 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail56 (A : Finset ℕ) : picked A suffix56 ≤ scale 100000000018786486478 :=
  picked_upper (tail57 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail55 (A : Finset ℕ) : picked A suffix55 ≤ scale 100000000020511344098 :=
  picked_upper (tail56 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail54 (A : Finset ℕ) : picked A suffix54 ≤ scale 100000000023046226082 :=
  picked_upper (tail55 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail53 (A : Finset ℕ) : picked A suffix53 ≤ scale 100000000026051273451 :=
  picked_upper (tail54 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail52 (A : Finset ℕ) : picked A suffix52 ≤ scale 100000000030011484668 :=
  picked_upper (tail53 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail51 (A : Finset ℕ) : picked A suffix51 ≤ scale 100000000033971696164 :=
  picked_upper (tail52 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail50 (A : Finset ℕ) : picked A suffix50 ≤ scale 100000000039982477273 :=
  picked_upper (tail51 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail49 (A : Finset ℕ) : picked A suffix49 ≤ scale 100000000045993266982 :=
  picked_upper (tail50 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail48 (A : Finset ℕ) : picked A suffix48 ≤ scale 100000000052464008198 :=
  picked_upper (tail49 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail47 (A : Finset ℕ) : picked A suffix47 ≤ scale 100000000064106972753 :=
  picked_upper (tail48 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail46 (A : Finset ℕ) : picked A suffix46 ≤ scale 100000000077471281128 :=
  picked_upper (tail47 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail45 (A : Finset ℕ) : picked A suffix45 ≤ scale 100000000091270143066 :=
  picked_upper (tail46 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail44 (A : Finset ℕ) : picked A suffix44 ≤ scale 100000000110910372795 :=
  picked_upper (tail45 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail43 (A : Finset ℕ) : picked A suffix43 ≤ scale 100000000134950562347 :=
  picked_upper (tail44 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail42 (A : Finset ℕ) : picked A suffix42 ≤ scale 100000000158990941237 :=
  picked_upper (tail43 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail41 (A : Finset ℕ) : picked A suffix41 ≤ scale 100000000190672631012 :=
  picked_upper (tail42 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail40 (A : Finset ℕ) : picked A suffix40 ≤ scale 100000000237238759854 :=
  picked_upper (tail41 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail39 (A : Finset ℕ) : picked A suffix39 ≤ scale 100000000283805021945 :=
  picked_upper (tail40 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail38 (A : Finset ℕ) : picked A suffix38 ≤ scale 100000000330377191183 :=
  picked_upper (tail39 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail37 (A : Finset ℕ) : picked A suffix37 ≤ scale 100000000378457952027 :=
  picked_upper (tail38 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail36 (A : Finset ℕ) : picked A suffix36 ≤ scale 100000000457027956686 :=
  picked_upper (tail37 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail35 (A : Finset ℕ) : picked A suffix35 ≤ scale 100000000547214482828 :=
  picked_upper (tail36 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail34 (A : Finset ℕ) : picked A suffix34 ≤ scale 100000000640347476415 :=
  picked_upper (tail35 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail33 (A : Finset ℕ) : picked A suffix33 ≤ scale 100000000736508968671 :=
  picked_upper (tail34 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail32 (A : Finset ℕ) : picked A suffix32 ≤ scale 100000000893629796544 :=
  picked_upper (tail33 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail31 (A : Finset ℕ) : picked A suffix31 ≤ scale 100000001055859923091 :=
  picked_upper (tail32 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail30 (A : Finset ℕ) : picked A suffix30 ≤ scale 100000001236231815797 :=
  picked_upper (tail31 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail29 (A : Finset ℕ) : picked A suffix29 ≤ scale 100000001422497757242 :=
  picked_upper (tail30 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail28 (A : Finset ℕ) : picked A suffix28 ≤ scale 100000001614819276135 :=
  picked_upper (tail29 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail27 (A : Finset ℕ) : picked A suffix27 ≤ scale 100000001835600930598 :=
  picked_upper (tail28 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail26 (A : Finset ℕ) : picked A suffix26 ≤ scale 100000002196344761116 :=
  picked_upper (tail27 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail25 (A : Finset ℕ) : picked A suffix25 ≤ scale 100000002580990832662 :=
  picked_upper (tail26 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail24 (A : Finset ℕ) : picked A suffix24 ≤ scale 100000003008699700213 :=
  picked_upper (tail25 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail23 (A : Finset ℕ) : picked A suffix23 ≤ scale 100000003864013021520 :=
  picked_upper (tail24 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail22 (A : Finset ℕ) : picked A suffix22 ≤ scale 100000005354140589459 :=
  picked_upper (tail23 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail21 (A : Finset ℕ) : picked A suffix21 ≤ scale 100000007120394916789 :=
  picked_upper (tail22 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail20 (A : Finset ℕ) : picked A suffix20 ≤ scale 100000010100650904679 :=
  picked_upper (tail21 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail19 (A : Finset ℕ) : picked A suffix19 ≤ scale 100000013633160038975 :=
  picked_upper (tail20 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail18 (A : Finset ℕ) : picked A suffix18 ≤ scale 100000019405062320519 :=
  picked_upper (tail19 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail17 (A : Finset ℕ) : picked A suffix17 ≤ scale 100000025365539678671 :=
  picked_upper (tail18 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail16 (A : Finset ℕ) : picked A suffix16 ≤ scale 100000031519833153684 :=
  picked_upper (tail17 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail15 (A : Finset ℕ) : picked A suffix15 ≤ scale 100000037674172458171 :=
  picked_upper (tail16 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail14 (A : Finset ℕ) : picked A suffix14 ≤ scale 100000044739192425265 :=
  picked_upper (tail15 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail13 (A : Finset ℕ) : picked A suffix13 ≤ scale 100000056282999912875 :=
  picked_upper (tail14 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail12 (A : Finset ℕ) : picked A suffix12 ≤ scale 100000070413035488470 :=
  picked_upper (tail13 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail11 (A : Finset ℕ) : picked A suffix11 ≤ scale 100000094255097771293 :=
  picked_upper (tail12 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail10 (A : Finset ℕ) : picked A suffix10 ≤ scale 100000141944748247068 :=
  picked_upper (tail11 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail9 (A : Finset ℕ) : picked A suffix9 ≤ scale 100000191179150414141 :=
  picked_upper (tail10 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail8 (A : Finset ℕ) : picked A suffix8 ≤ scale 100000247699392918950 :=
  picked_upper (tail9 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail7 (A : Finset ℕ) : picked A suffix7 ≤ scale 100000343067333633992 :=
  picked_upper (tail8 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail6 (A : Finset ℕ) : picked A suffix6 ≤ scale 100000438446826414585 :=
  picked_upper (tail7 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail5 (A : Finset ℕ) : picked A suffix5 ≤ scale 100000629182889766960 :=
  picked_upper (tail6 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail4 (A : Finset ℕ) : picked A suffix4 ≤ scale 100000819943330845990 :=
  picked_upper (tail5 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail3 (A : Finset ℕ) : picked A suffix3 ≤ scale 100001201464213004049 :=
  picked_upper (tail4 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail2 (A : Finset ℕ) : picked A suffix2 ≤ scale 100001845042992305601 :=
  picked_upper (tail3 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail1 (A : Finset ℕ) : picked A suffix1 ≤ scale 100002608002342909414 :=
  picked_upper (tail2 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem tail0 (A : Finset ℕ) : picked A suffix0 ≤ scale 100003395778021775858 :=
  picked_upper (tail1 A) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case13 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999692779542904782 199999692779542904789) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  by_cases m8 : 1769281 ∈ A
  · exact (fun (state : box A suffix9 199999805819638163558 199999805819638163566) (m6 : 1048447 ∉ A) (m8 : 1769281 ∈ A) => show total A ≤ cap by
      have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m8 (by decide : 2031103 ≠ 1769281) ⟨512, rfl⟩ ⟨446, rfl⟩
      exact (fun (state : box A suffix10 199999805819638163558 199999805819638163566) (m6 : 1048447 ∉ A) => show total A ≤ cap by
          have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
          exact (fun (state : box A suffix11 199999805819638163558 199999805819638163566) => show total A ≤ cap by
              exact below_cap state (tail11 A) (by decide +kernel)) (drop_row state m10)) (drop_row state m9) m6) (take_row state m8 (by decide +kernel) (by decide +kernel)) m6 m8
  · exact (fun (state : box A suffix9 199999692779542904782 199999692779542904789) (m6 : 1048447 ∉ A) => show total A ≤ cap by
      by_cases m9 : 2031103 ∈ A
      · exact (fun (state : box A suffix10 199999791248056209889 199999791248056209897) (m6 : 1048447 ∉ A) => show total A ≤ cap by
          have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
          exact (fun (state : box A suffix11 199999791248056209889 199999791248056209897) => show total A ≤ cap by
              exact below_cap state (tail11 A) (by decide +kernel)) (drop_row state m10)) (take_row state m9 (by decide +kernel) (by decide +kernel)) m6
      · exact (fun (state : box A suffix10 199999692779542904782 199999692779542904789) => show total A ≤ cap by
          exact below_cap state (tail10 A) (by decide +kernel)) (drop_row state m9)) (drop_row state m8) m6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case17 {A : Finset ℕ} (h : Input A)
    (state : box A suffix4 199998739059755676799 199998739059755676803) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m4 : 524221 ∈ A
  · exact (fun (state : box A suffix5 199999120575832025811 199999120575832025816) (m3 : 262111 ∈ A) => show total A ≤ cap by
      by_cases m5 : 524287 ∈ A
      · exact (fun (state : box A suffix6 199999502044608813776 199999502044608813782) (m3 : 262111 ∈ A) => show total A ≤ cap by
          have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix7 199999502044608813776 199999502044608813782) (m6 : 1048447 ∉ A) => show total A ≤ cap by
              by_cases m7 : 1048573 ∈ A
              · exact case13 h (take_row state m7 (by decide +kernel) (by decide +kernel)) m6
              · exact (fun (state : box A suffix8 199999502044608813776 199999502044608813782) => show total A ≤ cap by
                  exact below_cap state (tail8 A) (by decide +kernel)) (drop_row state m7)) (drop_row state m6) m6) (take_row state m5 (by decide +kernel) (by decide +kernel)) m3
      · exact (fun (state : box A suffix6 199999120575832025811 199999120575832025816) => show total A ≤ cap by
          exact below_cap state (tail6 A) (by decide +kernel)) (drop_row state m5)) (take_row state m4 (by decide +kernel) (by decide +kernel)) m3
  · exact (fun (state : box A suffix5 199998739059755676799 199998739059755676803) => show total A ≤ cap by
      exact below_cap state (tail5 A) (by decide +kernel)) (drop_row state m4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case35 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999551663827221430 199999551663827221436) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  by_cases m7 : 1048573 ∈ A
  · exact (fun (state : box A suffix8 199999742398808633145 199999742398808633152) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) => show total A ≤ cap by
      have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix9 199999742398808633145 199999742398808633152) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) => show total A ≤ cap by
          have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix10 199999742398808633145 199999742398808633152) (m6 : 1048447 ∉ A) => show total A ≤ cap by
              have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
              exact (fun (state : box A suffix11 199999742398808633145 199999742398808633152) => show total A ≤ cap by
                  exact below_cap state (tail11 A) (by decide +kernel)) (drop_row state m10)) (drop_row state m9) m6) (drop_row state m8) m0 m6) (take_row state m7 (by decide +kernel) (by decide +kernel)) m0 m6
  · exact (fun (state : box A suffix8 199999551663827221430 199999551663827221436) (m0 : 126943 ∈ A) => show total A ≤ cap by
      have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix9 199999551663827221430 199999551663827221436) => show total A ≤ cap by
          exact below_cap state (tail9 A) (by decide +kernel)) (drop_row state m8)) (drop_row state m7) m0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case38 {A : Finset ℕ} (h : Input A)
    (state : box A suffix4 199998788678784790422 199998788678784790426) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m4 : 524221 ∈ A
  · exact (fun (state : box A suffix5 199999170194955792317 199999170194955792322) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) => show total A ≤ cap by
      by_cases m5 : 524287 ∈ A
      · exact (fun (state : box A suffix6 199999551663827221430 199999551663827221436) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) => show total A ≤ cap by
          have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
          exact case35 h (drop_row state m6) m0 m6) (take_row state m5 (by decide +kernel) (by decide +kernel)) m0 m3
      · exact (fun (state : box A suffix6 199999170194955792317 199999170194955792322) (m3 : 262111 ∈ A) => show total A ≤ cap by
          have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix7 199999170194955792317 199999170194955792322) => show total A ≤ cap by
              exact below_cap state (tail7 A) (by decide +kernel)) (drop_row state m6)) (drop_row state m5) m3) (take_row state m4 (by decide +kernel) (by decide +kernel)) m0 m3
  · exact (fun (state : box A suffix5 199998788678784790422 199998788678784790426) (m3 : 262111 ∈ A) => show total A ≤ cap by
      by_cases m5 : 524287 ∈ A
      · exact (fun (state : box A suffix6 199999170146928533800 199999170146928533805) (m3 : 262111 ∈ A) => show total A ≤ cap by
          have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix7 199999170146928533800 199999170146928533805) => show total A ≤ cap by
              exact below_cap state (tail7 A) (by decide +kernel)) (drop_row state m6)) (take_row state m5 (by decide +kernel) (by decide +kernel)) m3
      · exact (fun (state : box A suffix6 199998788678784790422 199998788678784790426) => show total A ≤ cap by
          exact below_cap state (tail6 A) (by decide +kernel)) (drop_row state m5)) (drop_row state m4) m3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case48 {A : Finset ℕ} (h : Input A)
    (state : box A suffix5 199999027424256107885 199999027424256107889) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m5 : 524287 ∈ A
  · exact (fun (state : box A suffix6 199999408892855222980 199999408892855222985) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) => show total A ≤ cap by
      have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix7 199999408892855222980 199999408892855222985) (m0 : 126943 ∈ A) => show total A ≤ cap by
          by_cases m7 : 1048573 ∈ A
          · exact (fun (state : box A suffix8 199999599627700477297 199999599627700477303) (m0 : 126943 ∈ A) => show total A ≤ cap by
              have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix9 199999599627700477297 199999599627700477303) => show total A ≤ cap by
                  exact below_cap state (tail9 A) (by decide +kernel)) (drop_row state m8)) (take_row state m7 (by decide +kernel) (by decide +kernel)) m0
          · exact (fun (state : box A suffix8 199999408892855222980 199999408892855222985) => show total A ≤ cap by
              exact below_cap state (tail8 A) (by decide +kernel)) (drop_row state m7)) (drop_row state m6) m0) (take_row state m5 (by decide +kernel) (by decide +kernel)) m0 m3
  · exact (fun (state : box A suffix6 199999027424256107885 199999027424256107889) => show total A ≤ cap by
      exact below_cap state (tail6 A) (by decide +kernel)) (drop_row state m5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case81 {A : Finset ℕ} (h : Input A)
    (state : box A suffix30 199999998517505366765 199999998517505366776) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 554410111 ≠ 116916223) ⟨2486144, rfl⟩ ⟨524288, rfl⟩
  exact (fun (state : box A suffix31 199999998517505366765 199999998517505366776) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) => show total A ≤ cap by
      have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix32 199999998517505366765 199999998517505366776) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) => show total A ≤ cap by
          by_cases m32 : 636452863 ∈ A
          · exact (fun (state : box A suffix33 199999998831747017866 199999998831747017878) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) => show total A ≤ cap by
              have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix34 199999998831747017866 199999998831747017878) (m20 : 33554167 ∉ A) => show total A ≤ cap by
                  have m34 : 1073733343 ∉ A := absent_parent h m20 prime33554167 (by decide) ⟨32, rfl⟩
                  exact (fun (state : box A suffix35 199999998831747017866 199999998831747017878) => show total A ≤ cap by
                      exact below_cap state (tail35 A) (by decide +kernel)) (drop_row state m34)) (drop_row state m33) m20) (take_row state m32 (by decide +kernel) (by decide +kernel)) m0 m20
          · exact (fun (state : box A suffix33 199999998517505366765 199999998517505366776) => show total A ≤ cap by
              exact below_cap state (tail33 A) (by decide +kernel)) (drop_row state m32)) (drop_row state m31) m0 m20) (drop_row state m30) m0 m20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case85 {A : Finset ℕ} (h : Input A)
    (state : box A suffix26 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
  exact (fun (state : box A suffix27 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) => show total A ≤ cap by
      have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 452936191 ≠ 116916223) ⟨2031104, rfl⟩ ⟨524288, rfl⟩
      exact (fun (state : box A suffix28 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) => show total A ≤ cap by
          have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix29 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) => show total A ≤ cap by
              by_cases m29 : 536866807 ∈ A
              · exact case81 h (take_row state m29 (by decide +kernel) (by decide +kernel)) m0 m20 m23
              · exact (fun (state : box A suffix30 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m23 : 116916223 ∈ A) => show total A ≤ cap by
                  have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 554410111 ≠ 116916223) ⟨2486144, rfl⟩ ⟨524288, rfl⟩
                  exact (fun (state : box A suffix31 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) => show total A ≤ cap by
                      have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
                      exact (fun (state : box A suffix32 199999998144973491937 199999998144973491947) => show total A ≤ cap by
                          exact below_cap state (tail32 A) (by decide +kernel)) (drop_row state m31)) (drop_row state m30) m0) (drop_row state m29) m0 m23) (drop_row state m28) m0 m20 m23) (drop_row state m27) m0 m20 m23) (drop_row state m26) m0 m20 m23

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case88 {A : Finset ℕ} (h : Input A)
    (state : box A suffix23 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) : total A ≤ cap := by
  by_cases m23 : 116916223 ∈ A
  · exact (fun (state : box A suffix24 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) => show total A ≤ cap by
      have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 233803903 ≠ 116916223) ⟨1048448, rfl⟩ ⟨524288, rfl⟩
      exact (fun (state : box A suffix25 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) => show total A ≤ cap by
          have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
          exact case85 h (drop_row state m25) m0 m13 m20 m23) (drop_row state m24) m0 m13 m15 m20 m23) (take_row state m23 (by decide +kernel) (by decide +kernel)) m0 m13 m15 m20 m23
  · exact (fun (state : box A suffix24 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
      have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 233803903 ≠ 262111) ⟨28544, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix25 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
          have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
          exact (fun (state : box A suffix26 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) => show total A ≤ cap by
              have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
              exact (fun (state : box A suffix27 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) => show total A ≤ cap by
                  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 452936191 ≠ 126943) ⟨114176, rfl⟩ ⟨32, rfl⟩
                  exact (fun (state : box A suffix28 199999996434346931290 199999996434346931299) => show total A ≤ cap by
                      exact below_cap state (tail28 A) (by decide +kernel)) (drop_row state m27)) (drop_row state m26) m0) (drop_row state m25) m0 m13) (drop_row state m24) m0 m13 m15) (drop_row state m23) m0 m3 m13 m15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case90 {A : Finset ℕ} (h : Input A)
    (state : box A suffix21 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m8 : 1769281 ∉ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) : total A ≤ cap := by
  have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
  exact (fun (state : box A suffix22 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) => show total A ≤ cap by
      by_cases m22 : 67108351 ∈ A
      · exact case88 h (take_row state m22 (by decide +kernel) (by decide +kernel)) m0 m3 m13 m15 m20
      · exact (fun (state : box A suffix23 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
          by_cases m23 : 116916223 ∈ A
          · exact (fun (state : box A suffix24 199999995164718543269 199999995164718543278) (m0 : 126943 ∈ A) (m15 : 16248703 ∈ A) (m23 : 116916223 ∈ A) => show total A ≤ cap by
              have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 233803903 ≠ 116916223) ⟨1048448, rfl⟩ ⟨524288, rfl⟩
              exact (fun (state : box A suffix25 199999995164718543269 199999995164718543278) (m0 : 126943 ∈ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
                  have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
                  exact (fun (state : box A suffix26 199999995164718543269 199999995164718543278) => show total A ≤ cap by
                      exact below_cap state (tail26 A) (by decide +kernel)) (drop_row state m25)) (drop_row state m24) m0 m15) (take_row state m23 (by decide +kernel) (by decide +kernel)) m0 m15 m23
          · exact (fun (state : box A suffix24 199999993454092008113 199999993454092008121) => show total A ≤ cap by
              exact below_cap state (tail24 A) (by decide +kernel)) (drop_row state m23)) (drop_row state m22) m0 m15) (drop_row state m21) m0 m3 m13 m15 m20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case96 {A : Finset ℕ} (h : Input A)
    (state : box A suffix15 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  by_cases m15 : 16248703 ∈ A
  · exact (fun (state : box A suffix16 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
      have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
      exact (fun (state : box A suffix17 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
          have m17 : 16777183 ∉ A := double_supply h m5 m7 (by decide : 16777183 ≠ 1048573) ⟨32, rfl⟩ ⟨2, rfl⟩
          exact (fun (state : box A suffix18 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
              have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
              exact (fun (state : box A suffix19 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
                  have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
                  exact (fun (state : box A suffix20 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
                      have m20 : 33554167 ∉ A := absent_parent h m11 prime4194271 (by decide) ⟨8, rfl⟩
                      exact case90 h (drop_row state m20) m0 m3 m8 m13 m15 m20) (drop_row state m19) m0 m3 m8 m11 m13 m15) (drop_row state m18) m0 m3 m8 m11 m13 m14 m15) (drop_row state m17) m0 m3 m8 m11 m13 m14 m15) (drop_row state m16) m0 m3 m5 m7 m8 m11 m13 m14 m15) (take_row state m15 (by decide +kernel) (by decide +kernel)) m0 m3 m5 m7 m8 m9 m11 m13 m14 m15
  · exact (fun (state : box A suffix16 199999981145418439188 199999981145418439195) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
      have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
      exact (fun (state : box A suffix17 199999981145418439188 199999981145418439195) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
          have m17 : 16777183 ∉ A := double_supply h m5 m7 (by decide : 16777183 ≠ 1048573) ⟨32, rfl⟩ ⟨2, rfl⟩
          exact (fun (state : box A suffix18 199999981145418439188 199999981145418439195) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
              have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
              exact (fun (state : box A suffix19 199999981145418439188 199999981145418439195) (m11 : 4194271 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
                  have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
                  exact (fun (state : box A suffix20 199999981145418439188 199999981145418439195) (m11 : 4194271 ∉ A) => show total A ≤ cap by
                      have m20 : 33554167 ∉ A := absent_parent h m11 prime4194271 (by decide) ⟨8, rfl⟩
                      exact (fun (state : box A suffix21 199999981145418439188 199999981145418439195) => show total A ≤ cap by
                          exact below_cap state (tail21 A) (by decide +kernel)) (drop_row state m20)) (drop_row state m19) m11) (drop_row state m18) m11 m14) (drop_row state m17) m11 m13 m14) (drop_row state m16) m5 m7 m11 m13 m14) (drop_row state m15) m5 m7 m9 m11 m13 m14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case103 {A : Finset ℕ} (h : Input A)
    (state : box A suffix10 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
  exact (fun (state : box A suffix11 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) => show total A ≤ cap by
      by_cases m11 : 4194271 ∈ A
      · exact (fun (state : box A suffix12 200000028829504933698 200000028829504933706) => show total A ≤ cap by
          exact over_budget state h.budget (by decide +kernel)) (take_row state m11 (by decide +kernel) (by decide +kernel))
      · exact (fun (state : box A suffix12 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) => show total A ≤ cap by
          have m12 : 7077127 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 7077127 ≠ 126943) ⟨1784, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix13 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) => show total A ≤ cap by
              by_cases m13 : 8662657 ∈ A
              · exact (fun (state : box A suffix14 200000004233020908663 200000004233020908671) => show total A ≤ cap by
                  exact over_budget state h.budget (by decide +kernel)) (take_row state m13 (by decide +kernel) (by decide +kernel))
              · exact (fun (state : box A suffix14 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) => show total A ≤ cap by
                  have m14 : 14154247 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨8, rfl⟩
                  exact case96 h (drop_row state m14) m0 m3 m5 m7 m8 m9 m11 m13 m14) (drop_row state m13) m0 m3 m5 m7 m8 m9 m11 m13) (drop_row state m12) m0 m3 m5 m7 m8 m9 m11) (drop_row state m11) m0 m3 m5 m7 m8 m9 m11) (drop_row state m10) m0 m3 m5 m7 m8 m9

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case106 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999790410209340528 199999790410209340534) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  by_cases m7 : 1048573 ∈ A
  · exact (fun (state : box A suffix8 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∈ A) => show total A ≤ cap by
      have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix9 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) => show total A ≤ cap by
          have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
          exact case103 h (drop_row state m9) m0 m3 m5 m6 m7 m8 m9) (drop_row state m8) m0 m3 m5 m6 m7 m8) (take_row state m7 (by decide +kernel) (by decide +kernel)) m0 m3 m5 m6 m7
  · exact (fun (state : box A suffix8 199999790410209340528 199999790410209340534) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) => show total A ≤ cap by
      have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix9 199999790410209340528 199999790410209340534) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) => show total A ≤ cap by
          have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix10 199999790410209340528 199999790410209340534) (m6 : 1048447 ∉ A) => show total A ≤ cap by
              have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
              exact (fun (state : box A suffix11 199999790410209340528 199999790410209340534) => show total A ≤ cap by
                  exact below_cap state (tail11 A) (by decide +kernel)) (drop_row state m10)) (drop_row state m9) m6) (drop_row state m8) m0 m6) (drop_row state m7) m0 m6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case110 {A : Finset ℕ} (h : Input A)
    (state : box A suffix3 199998264395369890329 199998264395369890332) (m0 : 126943 ∈ A) : total A ≤ cap := by
  by_cases m3 : 262111 ∈ A
  · exact (fun (state : box A suffix4 199999027424256107885 199999027424256107889) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) => show total A ≤ cap by
      by_cases m4 : 524221 ∈ A
      · exact (fun (state : box A suffix5 199999408940882538829 199999408940882538834) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) => show total A ≤ cap by
          by_cases m5 : 524287 ∈ A
          · exact (fun (state : box A suffix6 199999790410209340528 199999790410209340534) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) => show total A ≤ cap by
              have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
              exact case106 h (drop_row state m6) m0 m3 m5 m6) (take_row state m5 (by decide +kernel) (by decide +kernel)) m0 m3 m5
          · exact (fun (state : box A suffix6 199999408940882538829 199999408940882538834) (m3 : 262111 ∈ A) (m5 : 524287 ∉ A) => show total A ≤ cap by
              have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix7 199999408940882538829 199999408940882538834) (m5 : 524287 ∉ A) => show total A ≤ cap by
                  have m7 : 1048573 ∉ A := absent_parent h m5 prime524287 (by decide) ⟨2, rfl⟩
                  exact (fun (state : box A suffix8 199999408940882538829 199999408940882538834) => show total A ≤ cap by
                      exact below_cap state (tail8 A) (by decide +kernel)) (drop_row state m7)) (drop_row state m6) m5) (drop_row state m5) m3 m5) (take_row state m4 (by decide +kernel) (by decide +kernel)) m0 m3
      · exact case48 h (drop_row state m4) m0 m3) (take_row state m3 (by decide +kernel) (by decide +kernel)) m0 m3
  · exact (fun (state : box A suffix4 199998264395369890329 199998264395369890332) => show total A ≤ cap by
      exact below_cap state (tail4 A) (by decide +kernel)) (drop_row state m3)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case120 {A : Finset ℕ} (h : Input A)
    (state : box A suffix9 199999742284197474096 199999742284197474101) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact (fun (state : box A suffix10 199999742284197474096 199999742284197474101) (m0 : 126943 ∈ A) => show total A ≤ cap by
      by_cases m10 : 2096893 ∈ A
      · exact (fun (state : box A suffix11 199999837663285622226 199999837663285622232) (m0 : 126943 ∈ A) => show total A ≤ cap by
          by_cases m11 : 4194271 ∈ A
          · exact (fun (state : box A suffix12 199999885347337907661 199999885347337907668) (m0 : 126943 ∈ A) => show total A ≤ cap by
              have m12 : 7077127 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 7077127 ≠ 126943) ⟨1784, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix13 199999885347337907661 199999885347337907668) => show total A ≤ cap by
                  exact below_cap state (tail13 A) (by decide +kernel)) (drop_row state m12)) (take_row state m11 (by decide +kernel) (by decide +kernel)) m0
          · exact (fun (state : box A suffix12 199999837663285622226 199999837663285622232) => show total A ≤ cap by
              exact below_cap state (tail12 A) (by decide +kernel)) (drop_row state m11)) (take_row state m10 (by decide +kernel) (by decide +kernel)) m0
      · exact (fun (state : box A suffix11 199999742284197474096 199999742284197474101) => show total A ≤ cap by
          exact below_cap state (tail11 A) (by decide +kernel)) (drop_row state m10)) (drop_row state m9) m0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case130 {A : Finset ℕ} (h : Input A)
    (state : box A suffix12 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  have m12 : 7077127 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 7077127 ≠ 126943) ⟨1784, rfl⟩ ⟨32, rfl⟩
  exact (fun (state : box A suffix13 199999932995892855218 199999932995892855223) (m2 : 155383 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) => show total A ≤ cap by
      have m13 : 8662657 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 8662657 ≠ 155383) ⟨446, rfl⟩ ⟨8, rfl⟩
      exact (fun (state : box A suffix14 199999932995892855218 199999932995892855223) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) => show total A ≤ cap by
          have m14 : 14154247 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨8, rfl⟩
          exact (fun (state : box A suffix15 199999932995892855218 199999932995892855223) (m9 : 2031103 ∉ A) => show total A ≤ cap by
              by_cases m15 : 16248703 ∈ A
              · exact (fun (state : box A suffix16 199999945304563460859 199999945304563460865) (m9 : 2031103 ∉ A) => show total A ≤ cap by
                  have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
                  exact (fun (state : box A suffix17 199999945304563460859 199999945304563460865) => show total A ≤ cap by
                      exact below_cap state (tail17 A) (by decide +kernel)) (drop_row state m16)) (take_row state m15 (by decide +kernel) (by decide +kernel)) m9
              · exact (fun (state : box A suffix16 199999932995892855218 199999932995892855223) => show total A ≤ cap by
                  exact below_cap state (tail16 A) (by decide +kernel)) (drop_row state m15)) (drop_row state m14) m9) (drop_row state m13) m8 m9) (drop_row state m12) m2 m8 m9

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case149 {A : Finset ℕ} (h : Input A)
    (state : box A suffix28 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
  exact (fun (state : box A suffix29 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
      have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
      exact (fun (state : box A suffix30 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) => show total A ≤ cap by
          have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 554410111 ≠ 155383) ⟨28544, rfl⟩ ⟨8, rfl⟩
          exact (fun (state : box A suffix31 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) => show total A ≤ cap by
              have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix32 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) => show total A ≤ cap by
                  have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
                  exact (fun (state : box A suffix33 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) => show total A ≤ cap by
                      have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
                      exact (fun (state : box A suffix34 199999998561430452220 199999998561430452228) => show total A ≤ cap by
                          exact below_cap state (tail34 A) (by decide +kernel)) (drop_row state m33)) (drop_row state m32) m0) (drop_row state m31) m0 m2) (drop_row state m30) m0 m2) (drop_row state m29) m0 m2) (drop_row state m28) m0 m2 m22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case160 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999330722572882 199999999330722572891) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  by_cases m35 : 1108813087 ∈ A
  · exact (fun (state : box A suffix36 199999999511095623737 199999999511095623747) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
      have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
      exact (fun (state : box A suffix37 199999999511095623737 199999999511095623747) (m1 : 131071 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
          have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
          exact (fun (state : box A suffix38 199999999511095623737 199999999511095623747) (m1 : 131071 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
              have m38 : 2147205121 ∉ A := double_supply h m1 m11 (by decide : 2147205121 ≠ 4194271) ⟨16382, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix39 199999999511095623737 199999999511095623747) (m7 : 1048573 ∉ A) => show total A ≤ cap by
                  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
                  exact (fun (state : box A suffix40 199999999511095623737 199999999511095623747) => show total A ≤ cap by
                      exact below_cap state (tail40 A) (by decide +kernel)) (drop_row state m39)) (drop_row state m38) m7) (drop_row state m37) m1 m7 m11) (drop_row state m36) m1 m7 m11 m15) (take_row state m35 (by decide +kernel) (by decide +kernel)) m1 m2 m7 m11 m15
  · exact (fun (state : box A suffix36 199999999330722572882 199999999330722572891) (m2 : 155383 ∈ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
      have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
      exact (fun (state : box A suffix37 199999999330722572882 199999999330722572891) (m15 : 16248703 ∉ A) => show total A ≤ cap by
          have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
          exact (fun (state : box A suffix38 199999999330722572882 199999999330722572891) => show total A ≤ cap by
              exact below_cap state (tail38 A) (by decide +kernel)) (drop_row state m37)) (drop_row state m36) m15) (drop_row state m35) m2 m15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case174 {A : Finset ℕ} (h : Input A)
    (state : box A suffix40 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m8 : 1769281 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  by_cases m40 : 2147483647 ∈ A
  · exact (fun (state : box A suffix41 199999999790493866798 199999999790493866810) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m8 : 1769281 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) => show total A ≤ cap by
      have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
      exact (fun (state : box A suffix42 199999999790493866798 199999999790493866810) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) => show total A ≤ cap by
          have m42 : 4159668223 ∉ A := double_supply h m0 m25 (by decide : 4159668223 ≠ 259979263) ⟨32768, rfl⟩ ⟨2048, rfl⟩
          exact (fun (state : box A suffix43 199999999790493866798 199999999790493866810) (m2 : 155383 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) => show total A ≤ cap by
              have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
              exact (fun (state : box A suffix44 199999999790493866798 199999999790493866810) (m2 : 155383 ∈ A) (m35 : 1108813087 ∈ A) => show total A ≤ cap by
                  have m44 : 5091590143 ∉ A := double_supply h m2 m35 (by decide : 5091590143 ≠ 1108813087) ⟨32768, rfl⟩ ⟨7136, rfl⟩
                  exact (fun (state : box A suffix45 199999999790493866798 199999999790493866810) => show total A ≤ cap by
                      exact below_cap state (tail45 A) (by decide +kernel)) (drop_row state m44)) (drop_row state m43) m2 m35) (drop_row state m42) m2 m28 m35) (drop_row state m41) m0 m2 m25 m28 m35) (take_row state m40 (by decide +kernel) (by decide +kernel)) m0 m2 m8 m25 m28 m35
  · exact (fun (state : box A suffix41 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m8 : 1769281 ∉ A) (m25 : 259979263 ∈ A) => show total A ≤ cap by
      have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
      exact (fun (state : box A suffix42 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m25 : 259979263 ∈ A) => show total A ≤ cap by
          have m42 : 4159668223 ∉ A := double_supply h m0 m25 (by decide : 4159668223 ≠ 259979263) ⟨32768, rfl⟩ ⟨2048, rfl⟩
          exact (fun (state : box A suffix43 199999999697361609435 199999999697361609446) => show total A ≤ cap by
              exact below_cap state (tail43 A) (by decide +kernel)) (drop_row state m42)) (drop_row state m41) m0 m25) (drop_row state m40) m0 m8 m25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case179 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999516988558412 199999999516988558422) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m35 : 1108813087 ∈ A
  · exact (fun (state : box A suffix36 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) => show total A ≤ cap by
      have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
      exact (fun (state : box A suffix37 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) => show total A ≤ cap by
          have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
          exact (fun (state : box A suffix38 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) => show total A ≤ cap by
              have m38 : 2147205121 ∉ A := double_supply h m1 m11 (by decide : 2147205121 ≠ 4194271) ⟨16382, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix39 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) => show total A ≤ cap by
                  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
                  exact case174 h (drop_row state m39) m0 m2 m8 m25 m28 m35) (drop_row state m38) m0 m2 m7 m8 m25 m28 m35) (drop_row state m37) m0 m1 m2 m7 m8 m11 m25 m28 m35) (drop_row state m36) m0 m1 m2 m7 m8 m11 m15 m25 m28 m35) (take_row state m35 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m15 m25 m28 m35
  · exact (fun (state : box A suffix36 199999999516988558412 199999999516988558422) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
      have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
      exact (fun (state : box A suffix37 199999999516988558412 199999999516988558422) (m1 : 131071 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
          have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
          exact (fun (state : box A suffix38 199999999516988558412 199999999516988558422) (m1 : 131071 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
              have m38 : 2147205121 ∉ A := double_supply h m1 m11 (by decide : 2147205121 ≠ 4194271) ⟨16382, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix39 199999999516988558412 199999999516988558422) (m7 : 1048573 ∉ A) => show total A ≤ cap by
                  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
                  exact (fun (state : box A suffix40 199999999516988558412 199999999516988558422) => show total A ≤ cap by
                      exact below_cap state (tail40 A) (by decide +kernel)) (drop_row state m39)) (drop_row state m38) m7) (drop_row state m37) m1 m7 m11) (drop_row state m36) m1 m7 m11 m15) (drop_row state m35) m1 m2 m7 m11 m15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case186 {A : Finset ℕ} (h : Input A)
    (state : box A suffix28 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m25 : 259979263 ∈ A) : total A ≤ cap := by
  have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
  exact (fun (state : box A suffix29 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
      have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
      exact (fun (state : box A suffix30 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
          have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 554410111 ≠ 155383) ⟨28544, rfl⟩ ⟨8, rfl⟩
          exact (fun (state : box A suffix31 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
              have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix32 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                  have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
                  exact (fun (state : box A suffix33 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                      have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
                      exact (fun (state : box A suffix34 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                          by_cases m34 : 1073733343 ∈ A
                          · exact case179 h (take_row state m34 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m15 m25 m28
                          · exact case160 h (drop_row state m34) m1 m2 m7 m11 m15) (drop_row state m33) m0 m1 m2 m7 m8 m11 m15 m25 m28) (drop_row state m32) m0 m1 m2 m7 m8 m11 m15 m25 m28) (drop_row state m31) m0 m1 m2 m7 m8 m11 m15 m25 m28) (drop_row state m30) m0 m1 m2 m7 m8 m11 m15 m25 m28) (drop_row state m29) m0 m1 m2 m7 m8 m11 m15 m25 m28) (drop_row state m28) m0 m1 m2 m7 m8 m11 m15 m22 m25 m28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case201 {A : Finset ℕ} (h : Input A)
    (state : box A suffix40 199999999603114144699 199999999603114144709) (m8 : 1769281 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m40 : 2147483647 ∈ A
  · exact (fun (state : box A suffix41 199999999696246402019 199999999696246402030) (m8 : 1769281 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
      have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
      exact (fun (state : box A suffix42 199999999696246402019 199999999696246402030) (m28 : 519962623 ∉ A) => show total A ≤ cap by
          by_cases m42 : 4159668223 ∈ A
          · exact (fun (state : box A suffix43 199999999744327159659 199999999744327159671) (m28 : 519962623 ∉ A) => show total A ≤ cap by
              have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
              exact (fun (state : box A suffix44 199999999744327159659 199999999744327159671) => show total A ≤ cap by
                  exact below_cap state (tail44 A) (by decide +kernel)) (drop_row state m43)) (take_row state m42 (by decide +kernel) (by decide +kernel)) m28
          · exact (fun (state : box A suffix43 199999999696246402019 199999999696246402030) => show total A ≤ cap by
              exact below_cap state (tail43 A) (by decide +kernel)) (drop_row state m42)) (drop_row state m41) m28) (take_row state m40 (by decide +kernel) (by decide +kernel)) m8 m28
  · exact (fun (state : box A suffix41 199999999603114144699 199999999603114144709) => show total A ≤ cap by
      exact below_cap state (tail41 A) (by decide +kernel)) (drop_row state m40)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case207 {A : Finset ℕ} (h : Input A)
    (state : box A suffix34 199999999416848159089 199999999416848159098) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m34 : 1073733343 ∈ A
  · exact (fun (state : box A suffix35 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
      have m35 : 1108813087 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 1108813087 ≠ 233803903) ⟨4972256, rfl⟩ ⟨1048448, rfl⟩
      exact (fun (state : box A suffix36 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
          have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 1272750343 ≠ 233803903) ⟨155384, rfl⟩ ⟨28544, rfl⟩
          exact (fun (state : box A suffix37 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
              have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
              exact (fun (state : box A suffix38 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
                  exact (fun (state : box A suffix39 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                      have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
                      exact case201 h (drop_row state m39) m8 m28) (drop_row state m38) m7 m8 m28) (drop_row state m37) m7 m8 m24 m28) (drop_row state m36) m7 m8 m15 m24 m28) (drop_row state m35) m7 m8 m15 m24 m28) (take_row state m34 (by decide +kernel) (by decide +kernel)) m7 m8 m15 m24 m28
  · exact (fun (state : box A suffix35 199999999416848159089 199999999416848159098) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
      have m35 : 1108813087 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 1108813087 ≠ 233803903) ⟨4972256, rfl⟩ ⟨1048448, rfl⟩
      exact (fun (state : box A suffix36 199999999416848159089 199999999416848159098) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
          have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 1272750343 ≠ 233803903) ⟨155384, rfl⟩ ⟨28544, rfl⟩
          exact (fun (state : box A suffix37 199999999416848159089 199999999416848159098) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
              have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
              exact (fun (state : box A suffix38 199999999416848159089 199999999416848159098) (m24 : 233803903 ∈ A) => show total A ≤ cap by
                  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
                  exact (fun (state : box A suffix39 199999999416848159089 199999999416848159098) => show total A ≤ cap by
                      exact below_cap state (tail39 A) (by decide +kernel)) (drop_row state m38)) (drop_row state m37) m24) (drop_row state m36) m15 m24) (drop_row state m35) m15 m24) (drop_row state m34) m15 m24

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case214 {A : Finset ℕ} (h : Input A)
    (state : box A suffix27 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 452936191 ≠ 233803903) ⟨2031104, rfl⟩ ⟨1048448, rfl⟩
  exact (fun (state : box A suffix28 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
      have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix29 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
          have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
          exact (fun (state : box A suffix30 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
              have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 554410111 ≠ 233803903) ⟨2486144, rfl⟩ ⟨1048448, rfl⟩
              exact (fun (state : box A suffix31 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                  have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
                  exact (fun (state : box A suffix32 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                      have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
                      exact (fun (state : box A suffix33 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                          have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
                          exact case207 h (drop_row state m33) m7 m8 m15 m24 m28) (drop_row state m32) m0 m7 m8 m15 m24 m28) (drop_row state m31) m0 m2 m7 m8 m15 m24 m28) (drop_row state m30) m0 m2 m7 m8 m15 m24 m28) (drop_row state m29) m0 m2 m7 m8 m15 m24 m28) (drop_row state m28) m0 m2 m7 m8 m15 m22 m24 m28) (drop_row state m27) m0 m2 m7 m8 m15 m22 m24

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case218 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  by_cases m24 : 233803903 ∈ A
  · exact (fun (state : box A suffix25 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
      by_cases m25 : 259979263 ∈ A
      · exact (fun (state : box A suffix26 200000000186140283041 200000000186140283051) => show total A ≤ cap by
          exact over_budget state h.budget (by decide +kernel)) (take_row state m25 (by decide +kernel) (by decide +kernel))
      · exact (fun (state : box A suffix26 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
          have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
          exact case214 h (drop_row state m26) m0 m2 m7 m8 m15 m22 m24) (drop_row state m25) m0 m2 m7 m8 m13 m15 m22 m24) (take_row state m24 (by decide +kernel) (by decide +kernel)) m0 m2 m7 m8 m13 m15 m22 m24
  · exact (fun (state : box A suffix25 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
      by_cases m25 : 259979263 ∈ A
      · exact (fun (state : box A suffix26 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m25 : 259979263 ∈ A) => show total A ≤ cap by
          have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
          exact (fun (state : box A suffix27 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m25 : 259979263 ∈ A) => show total A ≤ cap by
              have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 452936191 ≠ 126943) ⟨114176, rfl⟩ ⟨32, rfl⟩
              exact case186 h (drop_row state m27) m0 m1 m2 m7 m8 m11 m15 m22 m25) (drop_row state m26) m0 m1 m2 m7 m8 m11 m15 m22 m25) (take_row state m25 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m13 m15 m22 m25
      · exact (fun (state : box A suffix26 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m13 : 8662657 ∉ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
          have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
          exact (fun (state : box A suffix27 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
              have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 452936191 ≠ 126943) ⟨114176, rfl⟩ ⟨32, rfl⟩
              exact case149 h (drop_row state m27) m0 m2 m22) (drop_row state m26) m0 m2 m22) (drop_row state m25) m0 m2 m13 m22) (drop_row state m24) m0 m1 m2 m7 m8 m11 m13 m15 m22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case223 {A : Finset ℕ} (h : Input A)
    (state : box A suffix20 199999992600919121365 199999992600919121372) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  by_cases m20 : 33554167 ∈ A
  · exact (fun (state : box A suffix21 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
      have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
      exact (fun (state : box A suffix22 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
          have m22 : 67108351 ∉ A := double_supply h m1 m11 (by decide : 67108351 ≠ 4194271) ⟨512, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix23 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
              by_cases m23 : 116916223 ∈ A
              · exact (fun (state : box A suffix24 200000000272057031060 200000000272057031069) => show total A ≤ cap by
                  exact over_budget state h.budget (by decide +kernel)) (take_row state m23 (by decide +kernel) (by decide +kernel))
              · exact case218 h (drop_row state m23) m0 m1 m2 m7 m8 m11 m13 m15 m22) (drop_row state m22) m0 m1 m2 m7 m8 m11 m13 m15 m22) (drop_row state m21) m0 m1 m2 m7 m8 m11 m13 m15) (take_row state m20 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m13 m15
  · exact (fun (state : box A suffix21 199999992600919121365 199999992600919121372) (m1 : 131071 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
      have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
      exact (fun (state : box A suffix22 199999992600919121365 199999992600919121372) (m1 : 131071 ∈ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
          have m22 : 67108351 ∉ A := double_supply h m1 m11 (by decide : 67108351 ≠ 4194271) ⟨512, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix23 199999992600919121365 199999992600919121372) => show total A ≤ cap by
              by_cases m23 : 116916223 ∈ A
              · exact (fun (state : box A suffix24 199999994311545649224 199999994311545649232) (m23 : 116916223 ∈ A) => show total A ≤ cap by
                  have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 233803903 ≠ 116916223) ⟨1048448, rfl⟩ ⟨524288, rfl⟩
                  exact (fun (state : box A suffix25 199999994311545649224 199999994311545649232) => show total A ≤ cap by
                      exact below_cap state (tail25 A) (by decide +kernel)) (drop_row state m24)) (take_row state m23 (by decide +kernel) (by decide +kernel)) m23
              · exact (fun (state : box A suffix24 199999992600919121365 199999992600919121372) => show total A ≤ cap by
                  exact below_cap state (tail24 A) (by decide +kernel)) (drop_row state m23)) (drop_row state m22)) (drop_row state m21) m1 m11) (drop_row state m20) m1 m8 m11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case226 {A : Finset ℕ} (h : Input A)
    (state : box A suffix17 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  by_cases m17 : 16777183 ∈ A
  · exact (fun (state : box A suffix18 199999992600919121365 199999992600919121372) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
      have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
      exact (fun (state : box A suffix19 199999992600919121365 199999992600919121372) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
          have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
          exact case223 h (drop_row state m19) m0 m1 m2 m7 m8 m11 m13 m15) (drop_row state m18) m0 m1 m2 m7 m8 m11 m13 m14 m15) (take_row state m17 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m13 m14 m15
  · exact (fun (state : box A suffix18 199999980679967869897 199999980679967869903) (m8 : 1769281 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
      have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
      exact (fun (state : box A suffix19 199999980679967869897 199999980679967869903) (m8 : 1769281 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
          have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
          exact (fun (state : box A suffix20 199999980679967869897 199999980679967869903) (m8 : 1769281 ∉ A) => show total A ≤ cap by
              by_cases m20 : 33554167 ∈ A
              · exact (fun (state : box A suffix21 199999986640478845477 199999986640478845484) (m8 : 1769281 ∉ A) => show total A ≤ cap by
                  have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
                  exact (fun (state : box A suffix22 199999986640478845477 199999986640478845484) => show total A ≤ cap by
                      exact below_cap state (tail22 A) (by decide +kernel)) (drop_row state m21)) (take_row state m20 (by decide +kernel) (by decide +kernel)) m8
              · exact (fun (state : box A suffix21 199999980679967869897 199999980679967869903) => show total A ≤ cap by
                  exact below_cap state (tail21 A) (by decide +kernel)) (drop_row state m20)) (drop_row state m19) m8) (drop_row state m18) m8 m14) (drop_row state m17) m8 m13 m14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case245 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999135418737761 199999999135418737770) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  by_cases m35 : 1108813087 ∈ A
  · exact (fun (state : box A suffix36 199999999315791788440 199999999315791788450) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
      have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
      exact (fun (state : box A suffix37 199999999315791788440 199999999315791788450) (m1 : 131071 ∈ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
          by_cases m37 : 2079833983 ∈ A
          · exact (fun (state : box A suffix38 199999999411953309479 199999999411953309490) (m1 : 131071 ∈ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
              have m38 : 2147205121 ∉ A := double_supply h m1 m11 (by decide : 2147205121 ≠ 4194271) ⟨16382, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix39 199999999411953309479 199999999411953309490) => show total A ≤ cap by
                  exact below_cap state (tail39 A) (by decide +kernel)) (drop_row state m38)) (take_row state m37 (by decide +kernel) (by decide +kernel)) m1 m11
          · exact (fun (state : box A suffix38 199999999315791788440 199999999315791788450) => show total A ≤ cap by
              exact below_cap state (tail38 A) (by decide +kernel)) (drop_row state m37)) (drop_row state m36) m1 m11) (take_row state m35 (by decide +kernel) (by decide +kernel)) m1 m2 m11
  · exact (fun (state : box A suffix36 199999999135418737761 199999999135418737770) (m2 : 155383 ∈ A) => show total A ≤ cap by
      have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
      exact (fun (state : box A suffix37 199999999135418737761 199999999135418737770) => show total A ≤ cap by
          exact below_cap state (tail37 A) (by decide +kernel)) (drop_row state m36)) (drop_row state m35) m2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case248 {A : Finset ℕ} (h : Input A)
    (state : box A suffix32 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
  exact (fun (state : box A suffix33 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
      have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix34 199999998949152752586 199999998949152752594) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
          by_cases m34 : 1073733343 ∈ A
          · exact case245 h (take_row state m34 (by decide +kernel) (by decide +kernel)) m1 m2 m11
          · exact (fun (state : box A suffix35 199999998949152752586 199999998949152752594) (m2 : 155383 ∈ A) => show total A ≤ cap by
              by_cases m35 : 1108813087 ∈ A
              · exact (fun (state : box A suffix36 199999999129525803097 199999999129525803106) (m2 : 155383 ∈ A) => show total A ≤ cap by
                  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
                  exact (fun (state : box A suffix37 199999999129525803097 199999999129525803106) => show total A ≤ cap by
                      exact below_cap state (tail37 A) (by decide +kernel)) (drop_row state m36)) (take_row state m35 (by decide +kernel) (by decide +kernel)) m2
              · exact (fun (state : box A suffix36 199999998949152752586 199999998949152752594) => show total A ≤ cap by
                  exact below_cap state (tail36 A) (by decide +kernel)) (drop_row state m35)) (drop_row state m34) m2) (drop_row state m33) m1 m2 m11) (drop_row state m32) m0 m1 m2 m11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case255 {A : Finset ℕ} (h : Input A)
    (state : box A suffix25 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
  exact (fun (state : box A suffix26 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
      have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
      exact (fun (state : box A suffix27 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
          have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 452936191 ≠ 126943) ⟨114176, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix28 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
              have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix29 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
                  have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
                  exact (fun (state : box A suffix30 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
                      have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 554410111 ≠ 155383) ⟨28544, rfl⟩ ⟨8, rfl⟩
                      exact (fun (state : box A suffix31 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
                          have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
                          exact case248 h (drop_row state m31) m0 m1 m2 m11) (drop_row state m30) m0 m1 m2 m11) (drop_row state m29) m0 m1 m2 m11) (drop_row state m28) m0 m1 m2 m11 m22) (drop_row state m27) m0 m1 m2 m11 m22) (drop_row state m26) m0 m1 m2 m11 m22) (drop_row state m25) m0 m1 m2 m11 m13 m22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case262 {A : Finset ℕ} (h : Input A)
    (state : box A suffix42 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m7 : 1048573 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
  exact (fun (state : box A suffix43 199999999804570461113 199999999804570461122) (m7 : 1048573 ∉ A) (m14 : 14154247 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
      have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
      exact (fun (state : box A suffix44 199999999804570461113 199999999804570461122) (m7 : 1048573 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
          by_cases m44 : 5091590143 ∈ A
          · exact (fun (state : box A suffix45 199999999843850920495 199999999843850920505) (m7 : 1048573 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
              have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
              exact (fun (state : box A suffix46 199999999843850920495 199999999843850920505) (m7 : 1048573 ∉ A) => show total A ≤ cap by
                  have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
                  exact (fun (state : box A suffix47 199999999843850920495 199999999843850920505) => show total A ≤ cap by
                      exact below_cap state (tail47 A) (by decide +kernel)) (drop_row state m46)) (drop_row state m45) m7) (take_row state m44 (by decide +kernel) (by decide +kernel)) m7 m14
          · exact (fun (state : box A suffix45 199999999804570461113 199999999804570461122) => show total A ≤ cap by
              exact below_cap state (tail45 A) (by decide +kernel)) (drop_row state m44)) (drop_row state m43) m7 m14) (drop_row state m42) m7 m14 m28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case275 {A : Finset ℕ} (h : Input A)
    (state : box A suffix47 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
  exact (fun (state : box A suffix48 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
      have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
      exact (fun (state : box A suffix49 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m10 : 2096893 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
          have m49 : 16636749061 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨7934, rfl⟩
          exact (fun (state : box A suffix50 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
              have m50 : 16636772863 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 16636772863 ≠ 126943) ⟨4193792, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix51 199999999936983177926 199999999936983177937) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                  have m51 : 25251176647 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨1784, rfl⟩
                  exact (fun (state : box A suffix52 199999999936983177926 199999999936983177937) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                      have m52 : 25251178423 ∉ A := absent_parent h m41 prime3156397303 (by decide) ⟨8, rfl⟩
                      exact (fun (state : box A suffix53 199999999936983177926 199999999936983177937) => show total A ≤ cap by
                          exact below_cap state (tail53 A) (by decide +kernel)) (drop_row state m52)) (drop_row state m51) m41) (drop_row state m50) m14 m41) (drop_row state m49) m0 m14 m41) (drop_row state m48) m0 m10 m14 m41) (drop_row state m47) m0 m10 m13 m14 m41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case278 {A : Finset ℕ} (h : Input A)
    (state : box A suffix44 199999999897702718526 199999999897702718536) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  by_cases m44 : 5091590143 ∈ A
  · exact (fun (state : box A suffix45 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
      have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
      exact (fun (state : box A suffix46 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
          have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
          exact case275 h (drop_row state m46) m0 m6 m10 m13 m14 m41) (drop_row state m45) m0 m6 m7 m10 m13 m14 m41) (take_row state m44 (by decide +kernel) (by decide +kernel)) m0 m6 m7 m10 m13 m14 m41
  · exact (fun (state : box A suffix45 199999999897702718526 199999999897702718536) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
      have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
      exact (fun (state : box A suffix46 199999999897702718526 199999999897702718536) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m13 : 8662657 ∉ A) => show total A ≤ cap by
          have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
          exact (fun (state : box A suffix47 199999999897702718526 199999999897702718536) (m6 : 1048447 ∉ A) (m13 : 8662657 ∉ A) => show total A ≤ cap by
              have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
              exact (fun (state : box A suffix48 199999999897702718526 199999999897702718536) (m13 : 8662657 ∉ A) => show total A ≤ cap by
                  have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
                  exact (fun (state : box A suffix49 199999999897702718526 199999999897702718536) => show total A ≤ cap by
                      exact below_cap state (tail49 A) (by decide +kernel)) (drop_row state m48)) (drop_row state m47) m13) (drop_row state m46) m6 m13) (drop_row state m45) m6 m7 m13) (drop_row state m44) m6 m7 m13 m14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case284 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
  exact (fun (state : box A suffix39 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
      have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
      exact (fun (state : box A suffix40 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
          by_cases m40 : 2147483647 ∈ A
          · exact (fun (state : box A suffix41 199999999897702718526 199999999897702718536) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
              have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
              exact (fun (state : box A suffix42 199999999897702718526 199999999897702718536) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                  have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
                  exact (fun (state : box A suffix43 199999999897702718526 199999999897702718536) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m28 : 519962623 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                      have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
                      exact case278 h (drop_row state m43) m0 m6 m7 m10 m13 m14 m41) (drop_row state m42) m0 m6 m7 m10 m13 m14 m28 m41) (drop_row state m41) m0 m6 m7 m10 m13 m14 m15 m28 m41) (take_row state m40 (by decide +kernel) (by decide +kernel)) m0 m6 m7 m8 m10 m13 m14 m15 m28
          · exact (fun (state : box A suffix41 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
              have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
              exact case262 h (drop_row state m41) m0 m7 m14 m15 m28) (drop_row state m40) m0 m7 m8 m14 m15 m28) (drop_row state m39) m0 m6 m7 m8 m10 m13 m14 m15 m28) (drop_row state m38) m0 m6 m7 m8 m10 m13 m14 m15 m28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case296 {A : Finset ℕ} (h : Input A)
    (state : box A suffix47 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
  exact (fun (state : box A suffix48 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
      have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
      exact (fun (state : box A suffix49 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m10 : 2096893 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
          have m49 : 16636749061 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨7934, rfl⟩
          exact (fun (state : box A suffix50 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
              have m50 : 16636772863 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 16636772863 ≠ 126943) ⟨4193792, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix51 199999999940012441788 199999999940012441799) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                  have m51 : 25251176647 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨1784, rfl⟩
                  exact (fun (state : box A suffix52 199999999940012441788 199999999940012441799) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                      have m52 : 25251178423 ∉ A := absent_parent h m41 prime3156397303 (by decide) ⟨8, rfl⟩
                      exact (fun (state : box A suffix53 199999999940012441788 199999999940012441799) => show total A ≤ cap by
                          exact below_cap state (tail53 A) (by decide +kernel)) (drop_row state m52)) (drop_row state m51) m41) (drop_row state m50) m14 m41) (drop_row state m49) m0 m14 m41) (drop_row state m48) m0 m10 m14 m41) (drop_row state m47) m0 m10 m13 m14 m41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case299 {A : Finset ℕ} (h : Input A)
    (state : box A suffix44 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  by_cases m44 : 5091590143 ∈ A
  · exact (fun (state : box A suffix45 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
      have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
      exact (fun (state : box A suffix46 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
          have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
          exact case296 h (drop_row state m46) m0 m6 m10 m13 m14 m41) (drop_row state m45) m0 m6 m7 m10 m13 m14 m41) (take_row state m44 (by decide +kernel) (by decide +kernel)) m0 m6 m7 m10 m13 m14 m41
  · exact (fun (state : box A suffix45 199999999900731982387 199999999900731982397) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) => show total A ≤ cap by
      have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
      exact (fun (state : box A suffix46 199999999900731982387 199999999900731982397) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m13 : 8662657 ∉ A) => show total A ≤ cap by
          have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
          exact (fun (state : box A suffix47 199999999900731982387 199999999900731982397) (m6 : 1048447 ∉ A) (m13 : 8662657 ∉ A) => show total A ≤ cap by
              have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
              exact (fun (state : box A suffix48 199999999900731982387 199999999900731982397) (m13 : 8662657 ∉ A) => show total A ≤ cap by
                  have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
                  exact (fun (state : box A suffix49 199999999900731982387 199999999900731982397) => show total A ≤ cap by
                      exact below_cap state (tail49 A) (by decide +kernel)) (drop_row state m48)) (drop_row state m47) m13) (drop_row state m46) m6 m13) (drop_row state m45) m6 m7 m13) (drop_row state m44) m6 m7 m13 m14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case309 {A : Finset ℕ} (h : Input A)
    (state : box A suffix82 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m82 : 549686607871 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨2097152, rfl⟩
  exact (fun (state : box A suffix83 199999999993864239845 199999999993864239856) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
      have m83 : 567646652977 ∉ A := absent_parent h m36 prime1272750343 (by decide) ⟨446, rfl⟩
      exact (fun (state : box A suffix84 199999999993864239845 199999999993864239856) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
          have m84 : 567712300543 ∉ A := absent_parent h m35 prime1108813087 (by decide) ⟨512, rfl⟩
          exact (fun (state : box A suffix85 199999999993864239845 199999999993864239856) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
              have m85 : 808037652703 ∉ A := absent_parent h m51 prime25251176647 (by decide) ⟨32, rfl⟩
              exact (fun (state : box A suffix86 199999999993864239845 199999999993864239856) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
                  have m86 : 834314167327 ∉ A := absent_parent h m23 prime116916223 (by decide) ⟨7136, rfl⟩
                  exact (fun (state : box A suffix87 199999999993864239845 199999999993864239856) (m24 : 233803903 ∈ A) => show total A ≤ cap by
                      have m87 : 927606013951 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 927606013951 ≠ 233803903) ⟨4159668224, rfl⟩ ⟨1048448, rfl⟩
                      exact (fun (state : box A suffix88 199999999993864239845 199999999993864239856) => show total A ≤ cap by
                          exact below_cap state (tail88 A) (by decide +kernel)) (drop_row state m87)) (drop_row state m86) m24) (drop_row state m85) m23 m24) (drop_row state m84) m23 m24 m51) (drop_row state m83) m23 m24 m35 m51) (drop_row state m82) m23 m24 m35 m36 m51

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case318 {A : Finset ℕ} (h : Input A)
    (state : box A suffix84 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m84 : 567712300543 ∉ A := absent_parent h m35 prime1108813087 (by decide) ⟨512, rfl⟩
  exact (fun (state : box A suffix85 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
      have m85 : 808037652703 ∉ A := absent_parent h m51 prime25251176647 (by decide) ⟨32, rfl⟩
      exact (fun (state : box A suffix86 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
          have m86 : 834314167327 ∉ A := absent_parent h m23 prime116916223 (by decide) ⟨7136, rfl⟩
          exact (fun (state : box A suffix87 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
              have m87 : 927606013951 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 927606013951 ≠ 233803903) ⟨4159668224, rfl⟩ ⟨1048448, rfl⟩
              exact (fun (state : box A suffix88 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) => show total A ≤ cap by
                  have m88 : 927613313281 ∉ A := absent_parent h m23 prime116916223 (by decide) ⟨7934, rfl⟩
                  exact (fun (state : box A suffix89 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) => show total A ≤ cap by
                      have m89 : 957659420671 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨456704, rfl⟩
                      exact (fun (state : box A suffix90 199999999994281924275 199999999994281924287) => show total A ≤ cap by
                          exact below_cap state (tail90 A) (by decide +kernel)) (drop_row state m89)) (drop_row state m88) m10) (drop_row state m87) m10 m23) (drop_row state m86) m10 m23 m24) (drop_row state m85) m10 m23 m24) (drop_row state m84) m10 m23 m24 m51

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case323 {A : Finset ℕ} (h : Input A)
    (state : box A suffix79 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  by_cases m79 : 478830393343 ∈ A
  · exact (fun (state : box A suffix80 199999999994281924275 199999999994281924287) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
      have m80 : 515668616257 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨253886, rfl⟩
      exact (fun (state : box A suffix81 199999999994281924275 199999999994281924287) (m3 : 262111 ∉ A) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
          have m81 : 532372030081 ∉ A := absent_parent h m69 prime266186015041 (by decide) ⟨2, rfl⟩
          exact (fun (state : box A suffix82 199999999994281924275 199999999994281924287) (m3 : 262111 ∉ A) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
              have m82 : 549686607871 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨2097152, rfl⟩
              exact (fun (state : box A suffix83 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
                  have m83 : 567646652977 ∉ A := absent_parent h m36 prime1272750343 (by decide) ⟨446, rfl⟩
                  exact case318 h (drop_row state m83) m10 m23 m24 m35 m51) (drop_row state m82) m10 m23 m24 m35 m36 m51) (drop_row state m81) m3 m10 m23 m24 m35 m36 m51) (drop_row state m80) m3 m10 m23 m24 m35 m36 m51 m69) (take_row state m79 (by decide +kernel) (by decide +kernel)) m3 m9 m10 m23 m24 m35 m36 m51 m69
  · exact (fun (state : box A suffix80 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
      have m80 : 515668616257 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨253886, rfl⟩
      exact (fun (state : box A suffix81 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
          have m81 : 532372030081 ∉ A := absent_parent h m69 prime266186015041 (by decide) ⟨2, rfl⟩
          exact case309 h (drop_row state m81) m3 m23 m24 m35 m36 m51) (drop_row state m80) m3 m23 m24 m35 m36 m51 m69) (drop_row state m79) m3 m9 m23 m24 m35 m36 m51 m69

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case330 {A : Finset ℕ} (h : Input A)
    (state : box A suffix72 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m72 : 274810540063 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨262112, rfl⟩
  exact (fun (state : box A suffix73 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
      have m73 : 274842255487 ∉ A := absent_parent h m38 prime2147205121 (by decide) ⟨128, rfl⟩
      exact (fun (state : box A suffix74 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
          have m74 : 274842779647 ∉ A := absent_parent h m4 prime524221 (by decide) ⟨524288, rfl⟩
          exact (fun (state : box A suffix75 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
              have m75 : 274842779713 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨1048574, rfl⟩
              exact (fun (state : box A suffix76 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
                  have m76 : 274918075441 ∉ A := absent_parent h m12 prime7077127 (by decide) ⟨38846, rfl⟩
                  exact (fun (state : box A suffix77 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
                      have m77 : 325863244831 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 325863244831 ≠ 155383) ⟨16777184, rfl⟩ ⟨8, rfl⟩
                      exact (fun (state : box A suffix78 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
                          have m78 : 449199206593 ∉ A := absent_parent h m21 prime56616991 (by decide) ⟨7934, rfl⟩
                          exact case323 h (drop_row state m78) m3 m9 m10 m23 m24 m35 m36 m51 m69) (drop_row state m77) m3 m9 m10 m21 m23 m24 m35 m36 m51 m69) (drop_row state m76) m2 m3 m9 m10 m21 m23 m24 m35 m36 m51 m69) (drop_row state m75) m2 m3 m9 m10 m12 m21 m23 m24 m35 m36 m51 m69) (drop_row state m74) m2 m3 m9 m10 m12 m21 m23 m24 m35 m36 m51 m69) (drop_row state m73) m2 m3 m4 m9 m10 m12 m21 m23 m24 m35 m36 m51 m69) (drop_row state m72) m2 m3 m4 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51 m69

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case337 {A : Finset ℕ} (h : Input A)
    (state : box A suffix65 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m65 : 137437872127 ∉ A := double_supply h m11 m20 (by decide : 137437872127 ≠ 33554167) ⟨32768, rfl⟩ ⟨8, rfl⟩
  exact (fun (state : box A suffix66 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
      have m66 : 141911646973 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨16382, rfl⟩
      exact (fun (state : box A suffix67 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
          have m67 : 141928988671 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 141928988671 ≠ 233803903) ⟨636452864, rfl⟩ ⟨1048448, rfl⟩
          exact (fun (state : box A suffix68 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
              have m68 : 231874874353 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨16382, rfl⟩
              exact (fun (state : box A suffix69 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
                  have m69 : 266186015041 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨253886, rfl⟩
                  exact (fun (state : box A suffix70 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
                      have m70 : 266187984991 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨126944, rfl⟩
                      exact (fun (state : box A suffix71 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) => show total A ≤ cap by
                          have m71 : 266218004677 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨253886, rfl⟩
                          exact case330 h (drop_row state m71) m2 m3 m4 m6 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51 m69) (drop_row state m70) m2 m3 m4 m6 m7 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51 m69) (drop_row state m69) m2 m3 m4 m6 m7 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51 m69) (drop_row state m68) m2 m3 m4 m6 m7 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51) (drop_row state m67) m2 m3 m4 m6 m7 m9 m10 m12 m14 m21 m23 m24 m35 m36 m38 m51) (drop_row state m66) m2 m3 m4 m6 m7 m9 m10 m12 m14 m21 m23 m24 m35 m36 m38 m51) (drop_row state m65) m2 m3 m4 m6 m7 m9 m10 m12 m13 m14 m21 m23 m24 m35 m36 m38 m51

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case344 {A : Finset ℕ} (h : Input A)
    (state : box A suffix58 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m58 : 61816720351 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨7136, rfl⟩
  exact (fun (state : box A suffix59 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
      have m59 : 68718952447 ∉ A := double_supply h m1 m11 (by decide : 68718952447 ≠ 4194271) ⟨524288, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix60 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
          have m60 : 70955831677 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 70955831677 ≠ 233803903) ⟨318187586, rfl⟩ ⟨1048448, rfl⟩
          exact (fun (state : box A suffix61 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
              have m61 : 115951599613 ∉ A := absent_parent h m55 prime57975799807 (by decide) ⟨2, rfl⟩
              exact (fun (state : box A suffix62 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
                  have m62 : 119721977887 ∉ A := absent_parent h m17 prime16777183 (by decide) ⟨7136, rfl⟩
                  exact (fun (state : box A suffix63 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
                      have m63 : 133110050911 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨126944, rfl⟩
                      exact (fun (state : box A suffix64 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
                          have m64 : 137422045183 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨131072, rfl⟩
                          exact case337 h (drop_row state m64) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m20 m21 m23 m24 m35 m36 m38 m51) (drop_row state m63) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m20 m21 m23 m24 m35 m36 m38 m51) (drop_row state m62) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m20 m21 m23 m24 m35 m36 m38 m51) (drop_row state m61) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51) (drop_row state m60) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55) (drop_row state m59) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55) (drop_row state m58) m1 m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case351 {A : Finset ℕ} (h : Input A)
    (state : box A suffix51 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m51 : 25251176647 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨1784, rfl⟩
  exact (fun (state : box A suffix52 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
      have m52 : 25251178423 ∉ A := absent_parent h m41 prime3156397303 (by decide) ⟨8, rfl⟩
      exact (fun (state : box A suffix53 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
          have m53 : 33277345663 ∉ A := absent_parent h m25 prime259979263 (by decide) ⟨128, rfl⟩
          exact (fun (state : box A suffix54 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
              have m54 : 39449568337 ∉ A := double_supply h m0 m15 (by decide : 39449568337 ≠ 16248703) ⟨310766, rfl⟩ ⟨128, rfl⟩
              exact (fun (state : box A suffix55 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) => show total A ≤ cap by
                  have m55 : 57975799807 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32768, rfl⟩
                  exact (fun (state : box A suffix56 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
                      have m56 : 57975824383 ∉ A := absent_parent h m12 prime7077127 (by decide) ⟨8192, rfl⟩
                      exact (fun (state : box A suffix57 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
                          have m57 : 59860992511 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 59860992511 ≠ 233803903) ⟨268434944, rfl⟩ ⟨1048448, rfl⟩
                          exact case344 h (drop_row state m57) m1 m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55) (drop_row state m56) m1 m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55) (drop_row state m55) m1 m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55) (drop_row state m54) m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51) (drop_row state m53) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m35 m36 m38 m51) (drop_row state m52) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m51) (drop_row state m51) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41 m51

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case359 {A : Finset ℕ} (h : Input A)
    (state : box A suffix44 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  by_cases m44 : 5091590143 ∈ A
  · exact (fun (state : box A suffix45 200000000033144699264 200000000033144699276) => show total A ≤ cap by
      exact over_budget state h.budget (by decide +kernel)) (take_row state m44 (by decide +kernel) (by decide +kernel))
  · exact (fun (state : box A suffix45 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
      have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
      exact (fun (state : box A suffix46 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
          have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
          exact (fun (state : box A suffix47 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
              have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
              exact (fun (state : box A suffix48 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                  have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
                  exact (fun (state : box A suffix49 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                      have m49 : 16636749061 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨7934, rfl⟩
                      exact (fun (state : box A suffix50 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                          have m50 : 16636772863 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 16636772863 ≠ 126943) ⟨4193792, rfl⟩ ⟨32, rfl⟩
                          exact case351 h (drop_row state m50) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41) (drop_row state m49) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41) (drop_row state m48) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41) (drop_row state m47) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41) (drop_row state m46) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41) (drop_row state m45) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41) (drop_row state m44) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case363 {A : Finset ℕ} (h : Input A)
    (state : box A suffix40 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  by_cases m40 : 2147483647 ∈ A
  · exact (fun (state : box A suffix41 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
      have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
      exact (fun (state : box A suffix42 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
          have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
          exact (fun (state : box A suffix43 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
              have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
              exact case359 h (drop_row state m43) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41) (drop_row state m42) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38 m41) (drop_row state m41) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38 m41) (take_row state m40 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38
  · exact (fun (state : box A suffix41 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
      have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
      exact (fun (state : box A suffix42 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
          have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
          exact (fun (state : box A suffix43 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m28 : 519962623 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
              have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
              exact case299 h (drop_row state m43) m0 m6 m7 m10 m13 m14 m41) (drop_row state m42) m0 m6 m7 m10 m13 m14 m28 m41) (drop_row state m41) m0 m6 m7 m10 m13 m14 m15 m28 m41) (drop_row state m40) m0 m6 m7 m8 m10 m13 m14 m15 m28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case375 {A : Finset ℕ} (h : Input A)
    (state : box A suffix73 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m73 : 274842255487 ∉ A := absent_parent h m38 prime2147205121 (by decide) ⟨128, rfl⟩
  exact (fun (state : box A suffix74 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) => show total A ≤ cap by
      have m74 : 274842779647 ∉ A := absent_parent h m4 prime524221 (by decide) ⟨524288, rfl⟩
      exact (fun (state : box A suffix75 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) => show total A ≤ cap by
          have m75 : 274842779713 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨1048574, rfl⟩
          exact (fun (state : box A suffix76 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) => show total A ≤ cap by
              have m76 : 274918075441 ∉ A := absent_parent h m12 prime7077127 (by decide) ⟨38846, rfl⟩
              exact (fun (state : box A suffix77 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m21 : 56616991 ∉ A) => show total A ≤ cap by
                  have m77 : 325863244831 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 325863244831 ≠ 155383) ⟨16777184, rfl⟩ ⟨8, rfl⟩
                  exact (fun (state : box A suffix78 199999999990836447084 199999999990836447094) (m21 : 56616991 ∉ A) => show total A ≤ cap by
                      have m78 : 449199206593 ∉ A := absent_parent h m21 prime56616991 (by decide) ⟨7934, rfl⟩
                      exact (fun (state : box A suffix79 199999999990836447084 199999999990836447094) => show total A ≤ cap by
                          exact below_cap state (tail79 A) (by decide +kernel)) (drop_row state m78)) (drop_row state m77) m21) (drop_row state m76) m2 m21) (drop_row state m75) m2 m12 m21) (drop_row state m74) m2 m3 m12 m21) (drop_row state m73) m2 m3 m4 m12 m21

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case382 {A : Finset ℕ} (h : Input A)
    (state : box A suffix66 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m66 : 141911646973 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨16382, rfl⟩
  exact (fun (state : box A suffix67 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
      have m67 : 141928988671 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 141928988671 ≠ 233803903) ⟨636452864, rfl⟩ ⟨1048448, rfl⟩
      exact (fun (state : box A suffix68 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
          have m68 : 231874874353 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨16382, rfl⟩
          exact (fun (state : box A suffix69 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
              have m69 : 266186015041 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨253886, rfl⟩
              exact (fun (state : box A suffix70 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
                  have m70 : 266187984991 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨126944, rfl⟩
                  exact (fun (state : box A suffix71 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
                      have m71 : 266218004677 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨253886, rfl⟩
                      exact (fun (state : box A suffix72 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
                          have m72 : 274810540063 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨262112, rfl⟩
                          exact case375 h (drop_row state m72) m2 m3 m4 m12 m21 m38) (drop_row state m71) m2 m3 m4 m6 m12 m21 m38) (drop_row state m70) m2 m3 m4 m6 m7 m12 m21 m38) (drop_row state m69) m2 m3 m4 m6 m7 m10 m12 m21 m38) (drop_row state m68) m2 m3 m4 m6 m7 m10 m12 m21 m38) (drop_row state m67) m2 m3 m4 m6 m7 m10 m12 m14 m21 m38) (drop_row state m66) m2 m3 m4 m6 m7 m10 m12 m14 m21 m24 m38

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case389 {A : Finset ℕ} (h : Input A)
    (state : box A suffix59 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m59 : 68718952447 ∉ A := double_supply h m1 m11 (by decide : 68718952447 ≠ 4194271) ⟨524288, rfl⟩ ⟨32, rfl⟩
  exact (fun (state : box A suffix60 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
      have m60 : 70955831677 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 70955831677 ≠ 233803903) ⟨318187586, rfl⟩ ⟨1048448, rfl⟩
      exact (fun (state : box A suffix61 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
          have m61 : 115951599613 ∉ A := absent_parent h m55 prime57975799807 (by decide) ⟨2, rfl⟩
          exact (fun (state : box A suffix62 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
              have m62 : 119721977887 ∉ A := absent_parent h m17 prime16777183 (by decide) ⟨7136, rfl⟩
              exact (fun (state : box A suffix63 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
                  have m63 : 133110050911 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨126944, rfl⟩
                  exact (fun (state : box A suffix64 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
                      have m64 : 137422045183 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨131072, rfl⟩
                      exact (fun (state : box A suffix65 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
                          have m65 : 137437872127 ∉ A := double_supply h m11 m20 (by decide : 137437872127 ≠ 33554167) ⟨32768, rfl⟩ ⟨8, rfl⟩
                          exact case382 h (drop_row state m65) m2 m3 m4 m6 m7 m10 m12 m13 m14 m21 m24 m38) (drop_row state m64) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m20 m21 m24 m38) (drop_row state m63) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m20 m21 m24 m38) (drop_row state m62) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m20 m21 m24 m38) (drop_row state m61) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38) (drop_row state m60) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55) (drop_row state m59) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case396 {A : Finset ℕ} (h : Input A)
    (state : box A suffix52 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m52 : 25251178423 ∉ A := absent_parent h m41 prime3156397303 (by decide) ⟨8, rfl⟩
  exact (fun (state : box A suffix53 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
      have m53 : 33277345663 ∉ A := absent_parent h m25 prime259979263 (by decide) ⟨128, rfl⟩
      exact (fun (state : box A suffix54 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
          have m54 : 39449568337 ∉ A := double_supply h m0 m15 (by decide : 39449568337 ≠ 16248703) ⟨310766, rfl⟩ ⟨128, rfl⟩
          exact (fun (state : box A suffix55 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
              have m55 : 57975799807 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32768, rfl⟩
              exact (fun (state : box A suffix56 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
                  have m56 : 57975824383 ∉ A := absent_parent h m12 prime7077127 (by decide) ⟨8192, rfl⟩
                  exact (fun (state : box A suffix57 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
                      have m57 : 59860992511 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 59860992511 ≠ 233803903) ⟨268434944, rfl⟩ ⟨1048448, rfl⟩
                      exact (fun (state : box A suffix58 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) => show total A ≤ cap by
                          have m58 : 61816720351 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨7136, rfl⟩
                          exact case389 h (drop_row state m58) m1 m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55) (drop_row state m57) m1 m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55) (drop_row state m56) m1 m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55) (drop_row state m55) m1 m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55) (drop_row state m54) m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38) (drop_row state m53) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m38) (drop_row state m52) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case403 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
  exact (fun (state : box A suffix46 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
      have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
      exact (fun (state : box A suffix47 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
          have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
          exact (fun (state : box A suffix48 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
              have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
              exact (fun (state : box A suffix49 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                  have m49 : 16636749061 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨7934, rfl⟩
                  exact (fun (state : box A suffix50 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                      have m50 : 16636772863 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 16636772863 ≠ 126943) ⟨4193792, rfl⟩ ⟨32, rfl⟩
                      exact (fun (state : box A suffix51 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                          have m51 : 25251176647 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨1784, rfl⟩
                          exact case396 h (drop_row state m51) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41) (drop_row state m50) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41) (drop_row state m49) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41) (drop_row state m48) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41) (drop_row state m47) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41) (drop_row state m46) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41) (drop_row state m45) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case410 {A : Finset ℕ} (h : Input A)
    (state : box A suffix40 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  by_cases m40 : 2147483647 ∈ A
  · exact (fun (state : box A suffix41 200000000083968704584 200000000083968704595) => show total A ≤ cap by
      exact over_budget state h.budget (by decide +kernel)) (take_row state m40 (by decide +kernel) (by decide +kernel))
  · exact (fun (state : box A suffix41 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
      have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
      exact (fun (state : box A suffix42 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
          have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
          exact (fun (state : box A suffix43 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
              have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
              exact (fun (state : box A suffix44 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) => show total A ≤ cap by
                  by_cases m44 : 5091590143 ∈ A
                  · exact (fun (state : box A suffix45 200000000030116906503 200000000030116906514) => show total A ≤ cap by
                      exact over_budget state h.budget (by decide +kernel)) (take_row state m44 (by decide +kernel) (by decide +kernel))
                  · exact case403 h (drop_row state m44) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41) (drop_row state m43) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41) (drop_row state m42) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38 m41) (drop_row state m41) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38 m41) (drop_row state m40) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case417 {A : Finset ℕ} (h : Input A)
    (state : box A suffix34 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m34 : 1073733343 ∈ A
  · exact (fun (state : box A suffix35 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
      have m35 : 1108813087 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 1108813087 ≠ 233803903) ⟨4972256, rfl⟩ ⟨1048448, rfl⟩
      exact (fun (state : box A suffix36 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
          have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 1272750343 ≠ 233803903) ⟨155384, rfl⟩ ⟨28544, rfl⟩
          exact (fun (state : box A suffix37 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
              by_cases m37 : 2079833983 ∈ A
              · exact (fun (state : box A suffix38 200000000086997968448 200000000086997968459) => show total A ≤ cap by
                  exact over_budget state h.budget (by decide +kernel)) (take_row state m37 (by decide +kernel) (by decide +kernel))
              · exact (fun (state : box A suffix38 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
                  exact (fun (state : box A suffix39 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
                      have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
                      exact case410 h (drop_row state m39) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38) (drop_row state m38) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38) (drop_row state m37) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28) (drop_row state m36) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28) (drop_row state m35) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28) (take_row state m34 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28
  · exact (fun (state : box A suffix35 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
      have m35 : 1108813087 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 1108813087 ≠ 233803903) ⟨4972256, rfl⟩ ⟨1048448, rfl⟩
      exact (fun (state : box A suffix36 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) => show total A ≤ cap by
          have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 1272750343 ≠ 233803903) ⟨155384, rfl⟩ ⟨28544, rfl⟩
          exact (fun (state : box A suffix37 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) => show total A ≤ cap by
              by_cases m37 : 2079833983 ∈ A
              · exact (fun (state : box A suffix38 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) => show total A ≤ cap by
                  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
                  exact (fun (state : box A suffix39 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) => show total A ≤ cap by
                      have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
                      exact case363 h (drop_row state m39) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38) (drop_row state m38) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38) (take_row state m37 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36
              · exact case284 h (drop_row state m37) m0 m6 m7 m8 m10 m13 m14 m15 m24 m28) (drop_row state m36) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36) (drop_row state m35) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35) (drop_row state m34) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case424 {A : Finset ℕ} (h : Input A)
    (state : box A suffix27 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) : total A ≤ cap := by
  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 452936191 ≠ 233803903) ⟨2031104, rfl⟩ ⟨1048448, rfl⟩
  exact (fun (state : box A suffix28 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) => show total A ≤ cap by
      have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix29 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
          have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
          exact (fun (state : box A suffix30 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
              have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 554410111 ≠ 233803903) ⟨2486144, rfl⟩ ⟨1048448, rfl⟩
              exact (fun (state : box A suffix31 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                  have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
                  exact (fun (state : box A suffix32 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                      have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
                      exact (fun (state : box A suffix33 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) => show total A ≤ cap by
                          have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
                          exact case417 h (drop_row state m33) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28) (drop_row state m32) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28) (drop_row state m31) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28) (drop_row state m30) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28) (drop_row state m29) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28) (drop_row state m28) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24 m25 m28) (drop_row state m27) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24 m25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case431 {A : Finset ℕ} (h : Input A)
    (state : box A suffix21 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) : total A ≤ cap := by
  have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
  exact (fun (state : box A suffix22 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) => show total A ≤ cap by
      have m22 : 67108351 ∉ A := double_supply h m1 m11 (by decide : 67108351 ≠ 4194271) ⟨512, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix23 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) => show total A ≤ cap by
          by_cases m23 : 116916223 ∈ A
          · exact (fun (state : box A suffix24 200000000659779334742 200000000659779334751) => show total A ≤ cap by
              exact over_budget state h.budget (by decide +kernel)) (take_row state m23 (by decide +kernel) (by decide +kernel))
          · exact (fun (state : box A suffix24 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) => show total A ≤ cap by
              by_cases m24 : 233803903 ∈ A
              · exact (fun (state : box A suffix25 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) => show total A ≤ cap by
                  have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
                  exact (fun (state : box A suffix26 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) => show total A ≤ cap by
                      have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
                      exact case424 h (drop_row state m26) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24 m25) (drop_row state m25) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24 m25) (take_row state m24 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24
              · exact case255 h (drop_row state m24) m0 m1 m2 m11 m13 m15 m22) (drop_row state m23) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23) (drop_row state m22) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22) (drop_row state m21) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case432 {A : Finset ℕ} (h : Input A)
    (state : box A suffix20 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) : total A ≤ cap := by
  by_cases m20 : 33554167 ∈ A
  · exact case431 h (take_row state m20 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20
  · exact (fun (state : box A suffix21 199999992988641410176 199999992988641410183) (m1 : 131071 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
      have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
      exact (fun (state : box A suffix22 199999992988641410176 199999992988641410183) (m1 : 131071 ∈ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
          have m22 : 67108351 ∉ A := double_supply h m1 m11 (by decide : 67108351 ≠ 4194271) ⟨512, rfl⟩ ⟨32, rfl⟩
          exact (fun (state : box A suffix23 199999992988641410176 199999992988641410183) => show total A ≤ cap by
              by_cases m23 : 116916223 ∈ A
              · exact (fun (state : box A suffix24 199999994699267941351 199999994699267941359) (m23 : 116916223 ∈ A) => show total A ≤ cap by
                  have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 233803903 ≠ 116916223) ⟨1048448, rfl⟩ ⟨524288, rfl⟩
                  exact (fun (state : box A suffix25 199999994699267941351 199999994699267941359) => show total A ≤ cap by
                      exact below_cap state (tail25 A) (by decide +kernel)) (drop_row state m24)) (take_row state m23 (by decide +kernel) (by decide +kernel)) m23
              · exact (fun (state : box A suffix24 199999992988641410176 199999992988641410183) => show total A ≤ cap by
                  exact below_cap state (tail24 A) (by decide +kernel)) (drop_row state m23)) (drop_row state m22)) (drop_row state m21) m1 m11) (drop_row state m20) m1 m8 m11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case438 {A : Finset ℕ} (h : Input A)
    (state : box A suffix15 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  by_cases m15 : 16248703 ∈ A
  · exact (fun (state : box A suffix16 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
      have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
      exact (fun (state : box A suffix17 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) => show total A ≤ cap by
          by_cases m17 : 16777183 ∈ A
          · exact (fun (state : box A suffix18 200000004909593395300 200000004909593395308) => show total A ≤ cap by
              exact over_budget state h.budget (by decide +kernel)) (take_row state m17 (by decide +kernel) (by decide +kernel))
          · exact (fun (state : box A suffix18 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) => show total A ≤ cap by
              have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
              exact (fun (state : box A suffix19 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) => show total A ≤ cap by
                  have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
                  exact case432 h (drop_row state m19) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17) (drop_row state m18) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17) (drop_row state m17) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17) (drop_row state m16) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) (take_row state m15 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
  · exact (fun (state : box A suffix16 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∉ A) => show total A ≤ cap by
      have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
      exact case226 h (drop_row state m16) m0 m1 m2 m7 m8 m11 m13 m14 m15) (drop_row state m15) m0 m1 m2 m7 m8 m9 m11 m13 m14 m15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case445 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) : total A ≤ cap := by
  have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
  exact (fun (state : box A suffix9 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) => show total A ≤ cap by
      have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
      exact (fun (state : box A suffix10 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) => show total A ≤ cap by
          have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
          exact (fun (state : box A suffix11 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) => show total A ≤ cap by
              by_cases m11 : 4194271 ∈ A
              · exact (fun (state : box A suffix12 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) => show total A ≤ cap by
                  have m12 : 7077127 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 7077127 ≠ 126943) ⟨1784, rfl⟩ ⟨32, rfl⟩
                  exact (fun (state : box A suffix13 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) => show total A ≤ cap by
                      have m13 : 8662657 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 8662657 ≠ 155383) ⟨446, rfl⟩ ⟨8, rfl⟩
                      exact (fun (state : box A suffix14 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) => show total A ≤ cap by
                          have m14 : 14154247 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨8, rfl⟩
                          exact case438 h (drop_row state m14) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14) (drop_row state m13) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13) (drop_row state m12) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12) (take_row state m11 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11
              · exact case130 h (drop_row state m11) m0 m2 m8 m9) (drop_row state m10) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10) (drop_row state m9) m0 m1 m2 m3 m4 m6 m7 m8 m9) (drop_row state m8) m0 m1 m2 m3 m4 m6 m7 m8

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case450 {A : Finset ℕ} (h : Input A)
    (state : box A suffix5 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) : total A ≤ cap := by
  by_cases m5 : 524287 ∈ A
  · exact (fun (state : box A suffix6 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) => show total A ≤ cap by
      by_cases m6 : 1048447 ∈ A
      · exact (fun (state : box A suffix7 200000123754160078923 200000123754160078929) => show total A ≤ cap by
          exact over_budget state h.budget (by decide +kernel)) (take_row state m6 (by decide +kernel) (by decide +kernel))
      · exact (fun (state : box A suffix7 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) => show total A ≤ cap by
          by_cases m7 : 1048573 ∈ A
          · exact (fun (state : box A suffix8 200000123731237934571 200000123731237934577) => show total A ≤ cap by
              exact over_budget state h.budget (by decide +kernel)) (take_row state m7 (by decide +kernel) (by decide +kernel))
          · exact case445 h (drop_row state m7) m0 m1 m2 m3 m4 m6 m7) (drop_row state m6) m0 m1 m2 m3 m4 m6) (take_row state m5 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4
  · exact (fun (state : box A suffix6 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m5 : 524287 ∉ A) => show total A ≤ cap by
      by_cases m6 : 1048447 ∈ A
      · exact (fun (state : box A suffix7 199999742284197474096 199999742284197474101) (m0 : 126943 ∈ A) (m5 : 524287 ∉ A) => show total A ≤ cap by
          have m7 : 1048573 ∉ A := absent_parent h m5 prime524287 (by decide) ⟨2, rfl⟩
          exact (fun (state : box A suffix8 199999742284197474096 199999742284197474101) (m0 : 126943 ∈ A) => show total A ≤ cap by
              have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
              exact case120 h (drop_row state m8) m0) (drop_row state m7) m0) (take_row state m6 (by decide +kernel) (by decide +kernel)) m0 m5
      · exact (fun (state : box A suffix7 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m5 : 524287 ∉ A) => show total A ≤ cap by
          have m7 : 1048573 ∉ A := absent_parent h m5 prime524287 (by decide) ⟨2, rfl⟩
          exact (fun (state : box A suffix8 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) => show total A ≤ cap by
              have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
              exact (fun (state : box A suffix9 199999551526294092911 199999551526294092915) => show total A ≤ cap by
                  exact below_cap state (tail9 A) (by decide +kernel)) (drop_row state m8)) (drop_row state m7) m0) (drop_row state m6) m0 m5) (drop_row state m5) m0 m5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case455 {A : Finset ℕ} (h : Input A)
    (state : box A suffix1 199996738529705252803 199996738529705252805) (m0 : 126943 ∈ A) : total A ≤ cap := by
  by_cases m1 : 131071 ∈ A
  · exact (fun (state : box A suffix2 199998264395369890329 199998264395369890332) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) => show total A ≤ cap by
      by_cases m2 : 155383 ∈ A
      · exact (fun (state : box A suffix3 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) => show total A ≤ cap by
          by_cases m3 : 262111 ∈ A
          · exact (fun (state : box A suffix4 200000314560090943459 200000314560090943464) => show total A ≤ cap by
              exact over_budget state h.budget (by decide +kernel)) (take_row state m3 (by decide +kernel) (by decide +kernel))
          · exact (fun (state : box A suffix4 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) => show total A ≤ cap by
              have m4 : 524221 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨2, rfl⟩
              exact case450 h (drop_row state m4) m0 m1 m2 m3 m4) (drop_row state m3) m0 m1 m2 m3) (take_row state m2 (by decide +kernel) (by decide +kernel)) m0 m1 m2
      · exact case110 h (drop_row state m2) m0) (take_row state m1 (by decide +kernel) (by decide +kernel)) m0 m1
  · exact (fun (state : box A suffix2 199996738529705252803 199996738529705252805) (m0 : 126943 ∈ A) => show total A ≤ cap by
      by_cases m2 : 155383 ∈ A
      · exact (fun (state : box A suffix3 199998025650809425751 199998025650809425754) (m0 : 126943 ∈ A) => show total A ≤ cap by
          by_cases m3 : 262111 ∈ A
          · exact case38 h (take_row state m3 (by decide +kernel) (by decide +kernel)) m0 m3
          · exact (fun (state : box A suffix4 199998025650809425751 199998025650809425754) => show total A ≤ cap by
              exact below_cap state (tail4 A) (by decide +kernel)) (drop_row state m3)) (take_row state m2 (by decide +kernel) (by decide +kernel)) m0
      · exact (fun (state : box A suffix3 199996738529705252803 199996738529705252805) => show total A ≤ cap by
          exact below_cap state (tail3 A) (by decide +kernel)) (drop_row state m2)) (drop_row state m1) m0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem case456 {A : Finset ℕ} (h : Input A)
    (state : box A suffix0 199995163057540127195 199995163057540127196) : total A ≤ cap := by
  by_cases m0 : 126943 ∈ A
  · exact case455 h (take_row state m0 (by decide +kernel) (by decide +kernel)) m0
  · exact (fun (state : box A suffix1 199995163057540127195 199995163057540127196) => show total A ≤ cap by
      by_cases m1 : 131071 ∈ A
      · exact (fun (state : box A suffix2 199996688911184774295 199996688911184774297) => show total A ≤ cap by
          by_cases m2 : 155383 ∈ A
          · exact (fun (state : box A suffix3 199997976031969616811 199997976031969616814) => show total A ≤ cap by
              by_cases m3 : 262111 ∈ A
              · exact case17 h (take_row state m3 (by decide +kernel) (by decide +kernel)) m3
              · exact (fun (state : box A suffix4 199997976031969616811 199997976031969616814) => show total A ≤ cap by
                  exact below_cap state (tail4 A) (by decide +kernel)) (drop_row state m3)) (take_row state m2 (by decide +kernel) (by decide +kernel))
          · exact (fun (state : box A suffix3 199996688911184774295 199996688911184774297) => show total A ≤ cap by
              exact below_cap state (tail3 A) (by decide +kernel)) (drop_row state m2)) (take_row state m1 (by decide +kernel) (by decide +kernel))
      · exact (fun (state : box A suffix2 199995163057540127195 199995163057540127196) => show total A ≤ cap by
          exact below_cap state (tail2 A) (by decide +kernel)) (drop_row state m1)) (drop_row state m0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem starting_box {A : Finset ℕ} (h : Input A) :
    box A suffix0 199995163057540127195 199995163057540127196 := by
  let term (p : ℕ) : ℚ := if p ∈ A then w p else 1
  have covered : smallUniverse.filter (fun p => p ∈ A) = A := by
    ext p
    exact ⟨fun hp => (Finset.mem_filter.mp hp).2,
      fun hp => Finset.mem_filter.mpr ⟨h.inside hp, hp⟩⟩
  have hfixed : ∏ p ∈ fixed, term p = ∏ p ∈ fixed, w p :=
    Finset.prod_congr rfl fun p hp => if_pos (h.base hp)
  have disjoint : Disjoint fixed candidates := by decide +kernel
  have hu : total A = (∏ p ∈ fixed, w p) * picked A suffix0 := by
    calc
      total A = ∏ p ∈ smallUniverse, term p := by
        dsimp [total,term]
        rw [←Finset.prod_filter, covered]
      _ = (∏ p ∈ fixed, term p) * ∏ p ∈ candidates, term p := Finset.prod_union disjoint
      _ = _ := by
        have hlist : (∏ p ∈ candidates, term p) = picked A suffix0 :=
          List.prod_toFinset term (l := suffix0) (by decide +kernel)
        exact congrArg₂ (· * ·) hfixed hlist
  have low : scale 199995163057540127195 ≤ ∏ p ∈ fixed, w p := by decide +kernel
  have high : (∏ p ∈ fixed, w p) ≤ scale 199995163057540127196 := by decide +kernel
  have pos := le_trans (by decide : (0:ℚ) ≤ 1) (one_picked A suffix0)
  exact ⟨hu ▸ mul_le_mul_of_nonneg_right low pos, hu ▸ mul_le_mul_of_nonneg_right high pos⟩

/- Any admissible ordinary subproduct at most two leaves an explicit gap below two. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem finite_cap {A : Finset ℕ}
    (base : fixed ⊆ A) (inside : A ⊆ smallUniverse)
    (budget : (∏ p ∈ A, w p) ≤ 2)
    (closure : ∀p∈A, ∀c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈A)
    (unique : ∀c∈A, ∀p∈A, ∀q∈A, c∣p+1 → c∣q+1 → p=q) :
    (∏ p ∈ A, w p) ≤ 2 / (1 + 28 / 1000000000000) := by
  let h : Input A := ⟨base,inside,budget,closure,unique⟩
  exact case456 h (starting_box h)

end OMA.Large128.Kernel19423

/- A third repeated prime in the branch with 19423. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le facts K_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

private theorem simple_exponent {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pr : q.Prime) (odd : q≠2) (qn : q∣n) (simple : q∉S) : n.factorization q=1 := by
  have pos := pr.factorization_pos_of_dvd h.2.ne' qn
  by_contra bad
  exact simple ((hS q).mpr ⟨pr,odd,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)

private theorem balance_value {m K K' : ℕ} {P : Finset ℕ} (hK0 : 0<K)
    (hpos : ∀p∈P,0<p) (E : Balance m K K' P) :
    (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(∏p∈P,w p)=2 := by
  have hKq : (0:ℚ)<K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  exact hEq

theorem mass_forced {m K K' : ℕ} {N P : Finset ℕ} (F : Forest N P)
    (hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) (size : ∀z∈N,25000≤z)
    (ordinary : ∀p∈P,p∉N)
    (budget : (∏p∈smallPart P,w p)≤2) (hK : ∀c : ℕ,c.Prime → c∣K → c∈N)
    (ratio : ((K':ℚ)/K) ≤ ∏z∈N,(1+1/(z:ℚ)^2)) (E : Balance m K K' P) (hm : 128 ≤ m)
    (thin : ∏z∈N,(1+5/(z:ℚ))≤epsBound) : False := by
  have small_sub : smallPart P⊆P := Finset.filter_subset _ _
  have base : fixed⊆smallPart P := by
    intro p hp
    have bound : ∀q∈fixed,q≤T := by decide +kernel
    exact Finset.mem_filter.mpr ⟨F.inside hp,bound p hp⟩
  have inside : smallPart P⊆smallUniverse := fun p hp =>
    small_covered F p (small_sub hp) (Finset.mem_filter.mp hp).2
  have closure : ∀p∈smallPart P,∀c : ℕ,c.Prime → c≠2 → c∣p+1 → c∈smallPart P := by
    intro p hp c cp c2 step
    obtain ⟨pm,cut⟩ := Finset.mem_filter.mp hp
    have out := off_small_factor F pm cut cp c2 step
    have le := two_mul_le cp c2 (F.primes p pm).1 (F.primes p pm).2 step
    exact Finset.mem_filter.mpr ⟨F.child c cp c2 out p pm step,by omega⟩
  have unique : ∀c∈smallPart P,∀p∈smallPart P,∀q∈smallPart P,c∣p+1 → c∣q+1 → p=q := by
    intro c hc p hp q hq d e
    have cm := small_sub hc
    exact F.unique c (F.primes c cm).1 (F.primes c cm).2 (ordinary c cm) p (small_sub hp) q (small_sub hq) d e
  have low := finite_cap base inside budget closure unique
  have high := large_product F (fun z hz => (hN z hz).1) thin
  have product : (∏p∈P,w p) ≤ (2/(1+28/1000000000000))*tailCap := by
    rw [←Finset.prod_filter_mul_prod_filter_not P (fun p => p≤T) w]
    exact mul_le_mul low high (Finset.prod_nonneg fun p _ => by dsimp [w]; positivity) (by norm_num)
  have kr := ratio.trans (ratio_tiny (Z:=N) Finset.Subset.rfl size thin)
  have dy : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^128 := by
    have pow : (2:ℚ)^128 ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) hm
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) pow)
  have eq := balance_value (K_pos hN hK) (fun p hp => (F.primes p hp).1.pos) E
  have combined : 2 ≤ (1+1/(2:ℚ)^128)*kernelCap*((2/(1+28/1000000000000))*tailCap) := by
    apply le_trans eq.ge
    exact mul_le_mul (mul_le_mul dy kr (by positivity) (by positivity)) product
      (Finset.prod_nonneg fun p _ => by dsimp [w]; positivity) (by norm_num [kernelCap])
  exact (not_lt_of_ge combined) (by decide +kernel)

/-- The raw 19423 assumptions force positive kernel mass and a third repeated prime. -/
theorem actual {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈N ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀z∈N,25000≤z ∧ N.card+3≤z) (fd : ∀p∈Mass.fixed,p∣n)
    (phase : padicValNat 2 n%256=128)
    (adm : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (first : 59649589127497217∈N)
    (localPrimes : ∀r : ℕ,r.Prime → r≠2 → r∣n → n.factorization r=1 → r<50000 →
      r∈insert 19423 Mass.fixed) (d19423 : 19423∣n) :
    (epsBound < ∏z∈N,(1+5/(z:ℚ))) ∧ N.card≤954000000 ∧
      ∃z∈N,z.Prime ∧ z^2∣n ∧ 25000≤z ∧ z≠59649589127497217 ∧ z<500000000000000000000 := by
  have hm : 128≤padicValNat 2 n := by omega
  have two : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  obtain ⟨K,K',P,pr,hK,_,ratio,E,mem⟩ := setup7 h hS two
  have eq : fixed=insert 19423 Mass.fixed := by decide +kernel
  have cert : ∀p∈fixed,p.Prime ∧ p≠2 ∧ p<25000 := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have inside : fixed⊆P := by
    intro p hp
    obtain ⟨pp,p2,cut⟩ := cert p hp
    rw [eq] at hp
    have pn : p∣n := (Finset.mem_insert.mp hp).elim (fun v => v ▸ d19423) (fd p)
    exact (mem p).mpr ⟨pp,p2,pn,fun ins => (not_le_of_gt cut) (size p ins).1⟩
  have low : ∀p∈P,p<50000 → p∈fixed := by
    intro p hp cut
    obtain ⟨pp,p2,pn,notN⟩ := (mem p).mp hp
    exact eq ▸ localPrimes p pp p2 pn (simple_exponent h hS pp p2 pn notN) cut
  have low_product : (∏p∈smallPart P,w p) ≤ 2 := by
    have sub : smallPart P⊆P := Finset.filter_subset _ _
    have cap := Mass.product_simple_le_two (X:=smallPart P) h (fun p hp => by
      obtain ⟨pp,p2,pn,out⟩ := (mem p).mp (sub hp)
      exact ⟨pp,pn,simple_exponent h hS pp p2 pn out⟩)
    refine le_of_eq_of_le (Finset.prod_congr rfl fun p hp => ?_) cap
    have pos : (0:ℚ)<p := by exact_mod_cast (pr p (sub hp)).1.pos
    dsimp [w,Mass.weight]
    field_simp
    ring
  have forced : epsBound < ∏z∈N,(1+5/(z:ℚ)) := by
    by_contra! thin
    obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts pr hK E
    have F : Forest N P := ⟨pr,inside,low,very_large (fun z hz => ((hS z).mp hz).1.pos) thin,child,unique,square⟩
    exact mass_forced F (fun z hz => ⟨((hS z).mp hz).1,le_trans (by decide) (size z hz).1,
       (size z hz).2⟩) (fun z hz => (size z hz).1) (fun p hp => ((mem p).mp hp).2.2.2)
       low_product hK ratio E hm thin
  obtain ⟨card,z,hz,ne,cut⟩ := bounded_third (fun p hp => (size p hp).2) adm forced first
  exact ⟨forced,card,z,hz,((hS z).mp hz).1,((hS z).mp hz).2.2,(size z hz).1,ne,cut⟩

end OMA.Large128.Kernel19423

/- The literal H4 antecedent of the split forces a third repeated prime. -/

end

noncomputable section

/- Rank-sensitive bounds for an additional repeated prime in the 19423 branch. -/
namespace OMA.Large128.Refined19423
open Finset OMA.Large128.Kernel19423

abbrev firstPrime : ℕ := 59649589127497217
abbrev secondPrime : ℕ := 5704689200685129054721
noncomputable def core : Finset ℕ := {firstPrime,secondPrime}

private theorem pieces {S : Finset ℕ} (pS : firstPrime∈S) (qS : secondPrime∈S) :
    core⊆S ∧ core.card=2 ∧ (S\core)∪core=S :=
  ⟨insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩,by decide,
    sdiff_union_of_subset (insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩)⟩

theorem rank_cut {S : Finset ℕ} (pS : firstPrime∈S) (qS : secondPrime∈S)
    (mass : epsBound<∏p∈S,(1+5/(p:ℚ))) :
    ∃z∈S\core,z≤500004191228*(S.card-2) := by
  classical
  let T:=S\core
  let wt := fun z : ℕ => (1:ℚ)+5/(z:ℚ)
  obtain ⟨sub,size,joined⟩ := pieces pS qS
  have count : T.card=S.card-2 := by rw [card_sdiff_of_subset sub,size]
  have prod : (∏z∈S,wt z)=(∏z∈T,wt z)*(∏z∈core,wt z) := by
    rw [←prod_union sdiff_disjoint,joined]
  change epsBound<∏z∈S,wt z at mass
  rw [prod] at mass
  have nz : 0<T.card := by
    by_contra! h
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [empty,prod_empty,one_mul] at mass
    exact (by decide +kernel : ¬epsBound<∏z∈core,(1+5/(z:ℚ))) mass
  change ∃z∈T,z≤500004191228*(S.card-2)
  rw [←count]
  by_contra! large
  have tpos : (0:ℚ)<T.card := by exact_mod_cast nz
  have per (z : ℕ) (mem : z∈T) :
      5/(z:ℚ)≤5/(500004191228*(T.card:ℚ)) := by
    have bound : (500004191228:ℚ)*T.card≤z := by exact_mod_cast (large z mem).le
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) bound
  have total : (∑z∈T,5/(z:ℚ)) ≤ 5/500004191228 := by
    calc
      _ ≤ ∑_z∈T,5/(500004191228*(T.card:ℚ)) := sum_le_sum per
      _ = _ := by rw [sum_const,nsmul_eq_mul];field_simp
  have cap := OMA.WeightedLeaf128.product_from_sum T (fun z => 5/(z:ℚ))
    (fun _ _ => by positivity) (by norm_num : (5:ℚ)/500004191228<1) total
  have sign : 0≤∏z∈core,wt z := prod_nonneg (fun _ _ => by dsimp [wt];positivity)
  have endp : (1/(1-5/500004191228))*(∏z∈core,(1+5/(z:ℚ))) ≤ epsBound := by decide +kernel
  exact (not_lt_of_ge endp) (mass.trans_le (mul_le_mul_of_nonneg_right cap sign))

set_option maxHeartbeats 1800000 in
theorem exact_three {S : Finset ℕ} (pS : firstPrime∈S) (qS : secondPrime∈S)
    (rank : S.card=3) (floor : ∀p∈S,25000≤p) (mass : epsBound<∏p∈S,(1+5/(p:ℚ))) :
    ∃z∈S,25000≤z ∧ z≤500004191222 ∧ z∉core ∧ S=insert z core := by
  obtain ⟨sub,size,_⟩ := pieces pS qS
  obtain ⟨z,mz,fresh⟩ := exists_mem_notMem_of_card_lt_card (by omega : core.card<S.card)
  have eqS : insert z core=S := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mz,sub⟩)
    (by rw [rank,card_insert_of_notMem fresh,size])
  refine ⟨z,mz,floor z mz,?_,fresh,eqS.symm⟩
  by_contra! big
  have rat : (500004191223:ℚ)≤z := by exact_mod_cast big
  have point : (1:ℚ)+5/(z:ℚ)≤1+5/500004191223 := add_le_add (le_refl _) 
    (div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤5) (by norm_num : (0:ℚ)<500004191223) rat)
  have sign : 0≤∏z∈core,(1+5/(z:ℚ)) := prod_nonneg (fun _ _ => by positivity)
  rw [←eqS,prod_insert fresh] at mass
  have endp : (1+5/500004191223)*(∏z∈core,(1+5/(z:ℚ)))≤epsBound := by decide +kernel
  exact (not_lt_of_ge endp) (mass.trans_le (mul_le_mul_of_nonneg_right point sign))

end OMA.Large128.Refined19423

end

noncomputable section

/- Finite families of unitary-perfect numbers from the number of ordinary
dyadic successor runs. No bound on the repeated prime powers or on the
length of an individual run is assumed. The ordinary set consists of the
prime divisors greater than 3 whose exponent is one.

The main theorems are `finite_by_ordinary_breaks` and `exponent_iff_defects`
in `OMA.Large128.WholeRuns`. -/

noncomputable section

/- Positive odd prime powers and their ordered dyadic successor runs in
a unitary-perfect number. The run estimates and modular state argument
adapt the earlier 257 binary-component proof; the first modulus is now a
prime factor of a full component, and its size bound comes from the total
binary valuation of all successors. -/
namespace OMA.Large128.WholeRuns
open Finset

theorem two_part_unique {k l u v : ℕ} (ou : Odd u) (ov : Odd v)
    (eq : 2^k*u=2^l*v) : k=l ∧ u=v := by
  obtain ⟨x,hx⟩ := ou
  obtain ⟨y,hy⟩ := ov
  have un : u≠0 := by omega
  have vn : v≠0 := by omega
  have fe := congrArg (fun t:ℕ => t.factorization 2) eq
  change (2^k*u).factorization 2=(2^l*v).factorization 2 at fe
  rw [Nat.factorization_mul (by positivity) un, Nat.factorization_mul (by positivity) vn,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ u by omega),
    Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ v by omega)] at fe
  have z : k=l := by omega
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) eq⟩

/-- The states along the path are the odd remainder and the current prime
modulo the first prime. All states are distinct. -/
theorem path_length {f D n : ℕ} {p b k : ℕ→ℕ}
    (first : f.Prime) (oddFirst : 2 < f) (firstD : f∣ p 0)
    (bounded : ∀ i ≤ n, Odd (b i) ∧ b i ≤ D)
    (past : ∀ i < n,2^(k i)*b i=D+b (i+1))
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1)
    (fresh : ∀ i, 0 < i → i ≤ n → ¬f ∣ p i) :
    n+1 ≤ (D+1)*f := by
  let : Fact f.Prime := ⟨first⟩
  have nonzero : (2 : ZMod f)≠0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 2 f).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have backward (i j : ℕ) (ni : i < n) (nj : j < n)
      (re : b (i+1)=b (j+1))
      (cong : (p (i+1) : ZMod f)=p (j+1)) :
      b i=b j ∧ (p i : ZMod f)=p j := by
    have same : 2^(k i)*b i=2^(k j)*b j := by rw [past i ni,past j nj,re]
    obtain ⟨ex,old⟩ := two_part_unique (bounded i ni.le).1 (bounded j nj.le).1 same
    have h1 : (2 : ZMod f)^(k i)*p i=p (i+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod f)) (step i ni)
      simpa using lift
    have h2 : (2 : ZMod f)^(k j)*p j=p (j+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod f)) (step j nj)
      simpa using lift
    refine ⟨old,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (k j) nonzero)
    rw [←ex,h1,cong,ex,←h2]
  have separate : ∀ i j,i ≤ j → j ≤ n → b i=b j →
      (p i : ZMod f)=p j → i=j := by
    intro i
    induction i with
    | zero =>
      intro j _ hj _ hc
      by_contra ne
      have h0 : (p j : ZMod f)=0 := by rw [←hc]; exact (ZMod.natCast_eq_zero_iff _ _).mpr firstD
      exact fresh j (by omega) hj ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    | succ i ih =>
      intro j le hj hb hc
      obtain ⟨t,rfl⟩ : ∃t,j=t+1 := ⟨j-1,by omega⟩
      obtain ⟨be,pe⟩ := backward i t (by omega) (by omega) hb hc
      exact congrArg Nat.succ (ih t (by omega) (by omega) be pe)
  let state (i : Fin (n+1)) : Fin (D+1) × ZMod f :=
    (⟨b i,Nat.lt_succ_of_le (bounded i (by omega)).2⟩,p i)
  have one_to_one : Function.Injective state := by
    intro i j equal
    have hb := congrArg (fun u : Fin (D+1) × ZMod f => u.1.val) equal
    have hp := congrArg Prod.snd equal
    change b i=b j at hb
    change (p i : ZMod f)=p j at hp
    apply Fin.ext
    rcases le_total i.val j.val with le|le
    · exact separate i j le (by omega) hb hp
    · exact (separate j i le (by omega) hb.symm hp.symm).symm
  have count := Fintype.card_le_of_injective state one_to_one
  simpa using count



theorem bounded_path_length {K B n : ℕ} {p b k : ℕ→ℕ}
    (valid : ∀i≤ n,Odd (p i) ∧ 2< p i)
    (separate : ∀i,0< i → i≤ n → (p 0).Coprime (p i))
    (odd' : ∀i≤ n,Odd (b i)) (cap : ∀i≤ n,b i≤ B)
    (pos : ∀i< n,0< k i)
    (err : ∀i< n,2^(k i)*b i=K+b (i+1))
    (step : ∀i< n,2^(k i)*p i=p (i+1)+1) :
    n ≤ (K+1)*p 0+B := by
  classical
  have short (m : ℕ) (mn : m≤ n) (all : ∀i≤ m,b i≤ K) : m+1≤(K+1)*p 0 :=
    by
      let f := (p 0).minFac
      obtain ⟨odd,large⟩ := valid 0 (by omega)
      have fp := Nat.minFac_prime (by omega : p 0≠1)
      have fd : f∣ p 0 := Nat.minFac_dvd _
      have f2 : f≠2 := by
        intro hit
        have bad : 2∣ p 0 := hit ▸ fd
        obtain ⟨v,hv⟩ := odd
        omega
      have floor : 2< f := by have t : 2≤ f := fp.two_le; omega
      have stop := path_length fp floor fd (fun i hi => ⟨odd' i (by omega),all i hi⟩)
        (fun i hi => err i (by omega)) (fun i hi => step i (by omega))
        (fun i hi him fi => Nat.not_coprime_of_dvd_of_dvd fp.one_lt fd fi (separate i hi (by omega)))
      exact stop.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) fd))
  by_cases all : ∀i≤ n,b i≤ K
  · have := short n le_rfl all
    omega
  push Not at all
  let s := Nat.find all
  obtain ⟨sn,ex⟩ : s≤ n ∧ K< b s := Nat.find_spec all
  have start : s≤(K+1)*p 0 := by
    by_cases z : s=0
    · omega
    have old := short (s-1) (by omega) (fun i hi => by
      have no := Nat.find_min all (show i< s by omega)
      omega)
    omega
  have rise (i : ℕ) (hi : s+i≤ n) : b s+i≤ b (s+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have old := ih (by omega)
      have si : s+i< n := by omega
      have pw : 2≤(2:ℕ)^(k (s+i)) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (pos _ si)
      have mul := Nat.mul_le_mul_right (b (s+i)) pw
      have recurrence := err _ si
      rw [←Nat.add_assoc s i 1]
      omega
  have endcap := cap n le_rfl
  have total := rise (n-s) (by omega)
  rw [Nat.add_sub_of_le sn] at total
  omega

structure Run where
  n : ℕ
  p : ℕ → ℕ
  k : ℕ → ℕ
  mono : StrictMono p
  valid : ∀i≤ n,Odd (p i) ∧ 2< p i
  step : ∀i< n,2^(k i)*p i=p (i+1)+1

namespace Run

theorem kpos (r : Run) {i : ℕ} (hi : i< r.n) : 0< r.k i := by
  have grow := r.mono (Nat.lt_add_one i)
  have e := r.step i hi
  by_contra! z
  simp [show r.k i=0 by omega] at e
  omega

theorem two_le (r : Run) (i : ℕ) : 2≤ r.p i :=
  (Nat.le_of_lt (r.valid 0 (Nat.zero_le _)).2).trans (r.mono.monotone (Nat.zero_le i))

theorem doubled (r : Run) {i : ℕ} (hi : i< r.n) : 2*r.p i≤ r.p (i+1)+1 := by
  rw [←r.step i hi]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (r.kpos hi))

noncomputable def invPart (r : Run) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | t+1 => (r.p i : ℚ)/(r.p i+1) * invPart r (i+1) t

noncomputable def inv (r : Run) : ℚ := r.invPart 0 (r.n+1)

theorem inv_interval (r : Run) (i t : ℕ) :
    0< r.invPart i t ∧ r.invPart i t≤1 := by
  induction t generalizing i with
  | zero => simp [invPart]
  | succ t ih =>
    have ppos : (0:ℚ)< r.p i := by exact_mod_cast (show 0< r.p i by have := r.two_le i; omega)
    have qpos : (0:ℚ)< r.p i+1 := by positivity
    have z := ih (i+1)
    exact ⟨mul_pos (div_pos ppos qpos) z.1, (mul_le_mul_of_nonneg_left z.2
      (div_nonneg ppos.le qpos.le)).trans (by simpa using (div_le_one qpos).mpr (by linarith : (r.p i : ℚ)≤ r.p i+1))⟩

theorem inv_floor (r : Run) (i t : ℕ) (endp : i+t≤ r.n+1) :
    ((r.p i:ℚ)-1)/(r.p i+1) ≤ r.invPart i t := by
  have non (j : ℕ) : (0:ℚ)< r.p j := by
    have := r.two_le j
    exact_mod_cast (show 0< r.p j by omega)
  induction t generalizing i with
  | zero =>
    change _ ≤ 1
    apply (div_le_one (by positivity)).mpr
    linarith
  | succ t ih =>
    cases t with
    | zero =>
      simp only [invPart,mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    | succ t =>
      have h := ih (i+1) (by omega)
      change _ ≤ (r.p i:ℚ)/(r.p i+1)*r.invPart (i+1) (t+1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
      have edge : (2:ℚ)*r.p i≤ r.p (i+1)+1 := by exact_mod_cast r.doubled (show i< r.n by omega)
      have p1 : (0:ℚ)< r.p i+1 := by positivity
      have p2 : (0:ℚ)< r.p (i+1)+1 := by positivity
      rw [←mul_div_assoc]
      apply (le_div_iff₀ p2).mpr
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ p1.le
      nlinarith only [edge]

end Run


open Finset

namespace Run

theorem inv_split (r : Run) (s i t : ℕ) :
    r.invPart s (i+t)=r.invPart s i * r.invPart (s+i) t := by
  induction i generalizing s with
  | zero => simp [invPart]
  | succ i ih =>
    rw [Nat.succ_add,invPart,invPart,ih]
    have z : s+1+i=s+(i+1) := by omega
    rw [z,mul_assoc]

noncomputable def bits (r : Run) (i : ℕ) : ℕ := ∑t∈Finset.range i,r.k t

theorem inv_prefix (r : Run) (i : ℕ) (hi : i≤ r.n) :
    r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i))=r.p i := by
  induction i with
  | zero =>
    simp [invPart,bits,show (r.p 0:ℚ)+1≠0 by positivity]
  | succ i ih =>
    have old := ih (by omega)
    have e : (2:ℚ)^(r.k i)*r.p i=r.p (i+1)+1 := by exact_mod_cast r.step i (show i< r.n by omega)
    have b : r.bits (i+1)=r.bits i+r.k i := Finset.sum_range_succ _ _
    rw [r.inv_split 0 (i+1) 1,Nat.zero_add]
    rw [show r.invPart (i+1) 1=(r.p (i+1):ℚ)/(r.p (i+1)+1) by simp [invPart],b,pow_add]
    calc
      _ = (r.p (i+1)/(r.p (i+1)+1):ℚ)*
        ((2:ℚ)^(r.k i)*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))) := by ring
      _ = _ := by rw [old,e,div_mul_cancel₀ _ (by positivity)]

theorem defect (r : Run) (i t m : ℕ) (hm : m≤ r.p i) (endp : i+t≤ r.n+1) :
    1-r.invPart i t ≤ 2/((m:ℚ)+1) := by
  have fl := r.inv_floor i t endp
  have den : (0:ℚ)<(r.p i:ℚ)+1 := by positivity
  have dn : (0:ℚ)<(m:ℚ)+1 := by positivity
  have d : (m:ℚ)≤ r.p i := by exact_mod_cast hm
  have e : 1-((r.p i:ℚ)-1)/(r.p i+1)=2/((r.p i:ℚ)+1) := by field_simp; ring
  calc
    _ ≤ 1-((r.p i:ℚ)-1)/(r.p i+1) := sub_le_sub_left fl _
    _ = _ := e
    _ ≤ _ := (div_le_div_iff₀ den dn).mpr (by linarith)

end Run

noncomputable def invRuns : List Run → ℚ
  | [] => 1
  | r::rs => r.inv * invRuns rs

theorem invRuns_interval (rs : List Run) : 0 < invRuns rs ∧ invRuns rs≤1 := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have v := r.inv_interval 0 (r.n+1)
    exact ⟨mul_pos v.1 ih.1, (mul_le_mul_of_nonneg_left ih.2 v.1.le).trans (by simpa using v.2)⟩

/-- Uniform reciprocal deficit beyond an arbitrary cutoff for several
dyadic runs. The lengths of the individual runs may be arbitrarily large. -/
theorem runs_defect (rs : List Run) (m : ℕ) (floor : ∀r∈rs,m≤ r.p 0) :
    1-invRuns rs ≤ (2:ℚ)*rs.length/(m+1) := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have one := r.defect 0 (r.n+1) m (floor r (by simp)) (by omega)
    have rem := ih (fun t ht => floor t (by simp [ht]))
    have v := r.inv_interval 0 (r.n+1)
    have z := invRuns_interval rs
    change 1-r.inv≤ _ at one
    change _ ∧ r.inv≤1 at v
    have pair : 1-r.inv*invRuns rs ≤ (1-r.inv)+(1-invRuns rs) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr v.2) (sub_nonneg.mpr z.2)]
    calc
      _ ≤ (1-r.inv)+(1-invRuns rs) := pair
      _ ≤ _ := add_le_add one rem
      _ = _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

/-- The first prime of a row at a large exponent is bounded in terms
of the fixed numerator and the number of successor runs. -/
theorem first_prime {K D a : ℕ} (r : Run) (rs : List Run)
    (Dp : 0< D) (big : 2*D<2^a) (floor : ∀s∈rs,r.p 0≤ s.p 0)
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p 0+1 ≤ 4*K*(rs.length+1) := by
  let t : ℚ := (2:ℚ)^a
  have tp : 0< t := by dsimp [t]; positivity
  have dp : (0:ℚ)< D := by exact_mod_cast Dp
  have lg : 2*(D:ℚ)< t := by dsimp [t]; exact_mod_cast big
  have pos : (0:ℚ)< K := by
    by_contra! z
    have inv := (invRuns_interval (r::rs)).1
    change t*K*invRuns (r::rs)=(t+1)*D at balance
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos tp.le z) inv.le,balance,
      mul_nonneg tp.le dp.le,dp]
  have v := (invRuns_interval (r::rs)).2
  change t*K*invRuns (r::rs)=(t+1)*D at balance
  have dk : D< K := by
    by_contra! z
    have zd : (K:ℚ)≤ D := by exact_mod_cast z
    nlinarith only [balance, mul_le_mul_of_nonneg_left v (mul_nonneg tp.le pos.le),
      mul_le_mul_of_nonneg_left zd tp.le,dp]
  have gap : (D:ℚ)+1≤ K := by exact_mod_cast dk
  have loss := runs_defect (r::rs) (r.p 0) (by simpa using floor)
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at loss
  have pp : (0:ℚ)< r.p 0+1 := by positivity
  have bound := (le_div_iff₀ pp).mp loss
  have err : t≤2*(t*K*(1-invRuns (r::rs))) := by
    nlinarith only [balance,lg,mul_le_mul_of_nonneg_left gap tp.le]
  have bound' := mul_le_mul_of_nonneg_left bound (show 0≤2*(t*K) by positivity)
  have h : t*(r.p 0+1) ≤ t*(4*(K:ℚ)*(rs.length+1)) := by
    nlinarith only [bound',mul_le_mul_of_nonneg_right err pp.le]
  exact_mod_cast (le_of_mul_le_mul_left h tp)

open Finset

namespace Run

noncomputable def tailInv (r : Run) (rs : List Run) (i : ℕ) : ℚ :=
  r.invPart (i+1) (r.n-i)*invRuns rs

noncomputable def coeff (r : Run) (D i : ℕ) : ℕ := D*(r.p 0+1)*2^(r.bits i)

theorem prefix_balance {a K D : ℕ} (r : Run) (rs : List Run) (i : ℕ) (hi : i≤ r.n)
    (bal : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    (2:ℚ)^a*(K*r.p i:ℕ)*r.tailInv rs i=((2:ℚ)^a+1)*r.coeff D i := by
  have f : i+1+(r.n-i)=r.n+1 := by omega
  have s := r.inv_split 0 (i+1) (r.n-i)
  rw [f,Nat.zero_add] at s
  have e : invRuns (r::rs)=r.invPart 0 (i+1)*r.tailInv rs i := by
    change r.invPart 0 (r.n+1)*invRuns rs=_
    rw [s,mul_assoc]; rfl
  have pref := r.inv_prefix i hi
  push_cast
  calc
    _ = (2:ℚ)^a*K*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))*r.tailInv rs i := by rw [pref]; ring
    _ = ((2:ℚ)^a*K*invRuns (r::rs))*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)) := by rw [e]; ring
    _ = _ := by rw [bal]; simp only [coeff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring

theorem tail_bound (r : Run) (rs : List Run) (i : ℕ) (hi : i≤ r.n)
    (ordered : ∀q∈rs,r.p r.n≤ q.p 0) :
    r.tailInv rs i≤1 ∧ 1-r.tailInv rs i≤(2:ℚ)*(rs.length+1)/(r.p i+1) := by
  have h := r.inv_interval (i+1) (r.n-i)
  have v := invRuns_interval rs
  have low := r.defect (i+1) (r.n-i) (r.p i) (r.mono.monotone (by omega)) (by omega)
  have other := runs_defect rs (r.p i) (fun q hq => (r.mono.monotone hi).trans (ordered q hq))
  unfold tailInv
  refine ⟨(mul_le_mul_of_nonneg_left v.2 h.1.le).trans (by simpa using h.2),?_⟩
  have pair := mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr v.2)
  calc
    _ ≤ (1-r.invPart (i+1) (r.n-i))+(1-invRuns rs) := by nlinarith only [pair]
    _ ≤ _ := add_le_add low other
    _ = _ := by ring

end Run

private theorem error_bound {p T C K H M : ℕ} {I : ℚ} (tp : 0< T) (cp : 0< C) (kp : 0< K)
    (size : p≤(T+1)*M) (small : I≤1) (defect : 1-I≤(H:ℚ)/(p+1))
    (bal : (T:ℚ)*(K*p:ℕ)*I=(T+1)*C) :
    C< K*p ∧ K*p-C≤ K*(M+H) := by
  have Tpos : (0:ℚ)< T := by exact_mod_cast tp
  have Cpos : (0:ℚ)< C := by exact_mod_cast cp
  have Kpos : (0:ℚ)< K := by exact_mod_cast kp
  have Pnon : (0:ℚ)≤ p := Nat.cast_nonneg _
  have Ppos : (0:ℚ)< p+1 := by positivity
  push_cast at bal
  have less : C< K*p := by
    have h := mul_le_mul_of_nonneg_left small (show 0≤(T:ℚ)*(K*p) by positivity)
    have v : (C:ℚ)< K*p := by
      by_contra! no
      nlinarith only [h,bal,mul_le_mul_of_nonneg_left no Tpos.le,Cpos]
    exact_mod_cast v
  have pbound : (p:ℚ)≤(T+1)*M := by exact_mod_cast size
  have loss := (le_div_iff₀ Ppos).mp defect
  have sh : (p:ℚ)*(1-I)≤ H := by nlinarith only [loss,small]
  have budget : (T+1:ℚ)*((K:ℚ)*p-C)≤(T+1)*(K*(M+H)) := by
    nlinarith only [bal,mul_le_mul_of_nonneg_left pbound Kpos.le,
      mul_le_mul_of_nonneg_left sh (mul_nonneg Tpos.le Kpos.le),mul_nonneg Kpos.le (Nat.cast_nonneg H : (0:ℚ)≤ H)]
  have final := le_of_mul_le_mul_left budget (by positivity)
  have ccast : ((K*p-C:ℕ):ℚ)=(K:ℚ)*p-C := by rw [Nat.cast_sub less.le,Nat.cast_mul]
  refine ⟨less,?_⟩
  exact_mod_cast (show ((K*p-C:ℕ):ℚ)≤ K*(M+H) by rw [ccast]; exact final)

noncomputable def maxRunPrime (z t : ℕ) : ℕ :=
  let B := z*(4*z*t+2*t)
  let m := 4*z*t
  (z+B)^((z+1)*m+B)*m

/-- One whole initial pure block is bounded, irrespective of the lengths
of every later block and of the exponents on its own dyadic edges. -/
theorem initial_run {a K D z : ℕ} (r : Run) (rs : List Run)
    (Ko : Odd K) (Dp : 0< D) (Kz : K≤ z) (big : 2*D<2^a)
    (ordered : ∀s∈rs,r.p r.n≤ s.p 0) (size : ∀i≤ r.n,r.p i≤(2^a+1)*r.p 0)
    (separate : ∀i,0< i → i≤ r.n → (r.p 0).Coprime (r.p i))
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p r.n ≤ maxRunPrime z (rs.length+1) ∧
    r.coeff D r.n< K*r.p r.n := by
  let B := z*(4*z*(rs.length+1)+2*(rs.length+1))
  let m := 4*z*(rs.length+1)
  let b (i : ℕ) := K*r.p i-r.coeff D i
  have Kpos : 0< K := by obtain ⟨a,e⟩ := Ko; omega
  have zpos : 0< z := Kpos.trans_le Kz
  have first := first_prime r rs Dp big (fun s hs =>
    (r.mono.monotone (Nat.zero_le r.n)).trans (ordered s hs)) balance
  have start : r.p 0≤ m := by
    have plus := Nat.mul_le_mul_right (rs.length+1) (Nat.mul_le_mul_left 4 Kz)
    dsimp [m]; omega
  have get (i : ℕ) (hi : i≤ r.n) :
      r.coeff D i< K*r.p i ∧ b i≤ B := by
    have h := r.tail_bound rs i hi ordered
    have e := r.prefix_balance rs i hi balance
    have cpos : 0< r.coeff D i := by unfold Run.coeff; positivity
    have raw := error_bound (T:=2^a) (H:=2*(rs.length+1)) (by positivity) cpos Kpos
      ((size i hi).trans (Nat.mul_le_mul_left _ start)) h.1 (by simpa using h.2) (by simpa using e)
    exact ⟨raw.1,raw.2.trans (Nat.mul_le_mul_right _ Kz)⟩
  have res (i : ℕ) (hi : i≤ r.n) : r.coeff D i+b i=K*r.p i := by
    have := (get i hi).1
    dsimp [b]; omega
  have odd (i : ℕ) (hi : i≤ r.n) : Odd (b i) := by
    have op := (r.valid i hi).1
    have o0 := (r.valid 0 (by omega)).1
    have ev : Even (r.coeff D i) := ((o0.add_one.mul_left D).mul_right (2^(r.bits i)))
    have oh := Ko.mul op
    rw [←res i hi] at oh
    obtain ⟨x,hx⟩ := ev
    obtain ⟨y,hy⟩ := oh
    exact ⟨b i/2,by omega⟩
  have next (i : ℕ) (hi : i< r.n) : 2^(r.k i)*b i=K+b (i+1) := by
    have cw : 2^(r.k i)*r.coeff D i=r.coeff D (i+1) := by
      unfold Run.coeff Run.bits
      rw [Finset.sum_range_succ,pow_add]
      ring
    have v := congrArg (fun q : ℕ => 2^(r.k i)*q) (res i hi.le)
    change 2^(r.k i)*(r.coeff D i+b i)=2^(r.k i)*(K*r.p i) at v
    rw [Nat.mul_add,cw,Nat.mul_left_comm, r.step i hi,Nat.mul_add,Nat.mul_one] at v
    have after := res (i+1) (by omega)
    omega
  have len := bounded_path_length r.valid separate odd (fun i hi => (get i hi).2)
    (fun _ hi => r.kpos hi) next r.step
  have len' : r.n≤(z+1)*m+B :=
    len.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega : K+1≤ z+1) start) _)
  have growth (i : ℕ) (hi : i< r.n) : r.p (i+1)≤(z+B)*r.p i := by
    have op : 0< b i := by obtain ⟨t,tv⟩ := odd i hi.le; omega
    have exp := Nat.le_mul_of_pos_right (2^(r.k i)) op
    rw [next i hi] at exp
    have cap := (get (i+1) (by omega)).2
    have size := Nat.mul_le_mul_right (r.p i) (show 2^(r.k i)≤ z+B by omega)
    rw [r.step i hi] at size
    omega
  have all (i : ℕ) (hi : i≤ r.n) : r.p i≤(z+B)^i*m := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      calc
        _ ≤ (z+B)*r.p i := growth i (by omega)
        _ ≤ (z+B)*((z+B)^i*m) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by rw [pow_succ]; ring
  refine ⟨(all _ le_rfl).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by omega : 0< z+B) len')),(get _ le_rfl).1⟩

open Finset

noncomputable def Ordered : List Run → Prop
  | [] => True
  | r::rs => (∀q∈rs,r.p r.n< q.p 0) ∧ Ordered rs

noncomputable def horizon : ℕ → ℕ → ℕ
  | 0,z => 2*z
  | t+1,z => max (2*z) (horizon t (z*maxRunPrime z (t+1)))

theorem bound_runs (rs : List Run) {a K D z : ℕ}
    (odd : Odd K) (Dp : 0< D) (Dz : D≤ z) (Kz : K≤ z) (ord : Ordered rs)
    (size : ∀r∈rs,∀i≤ r.n,r.p i≤(2^a+1)*r.p 0)
    (separate : ∀r∈rs,∀i,0< i → i≤ r.n → (r.p 0).Coprime (r.p i))
    (eq : (2:ℚ)^a*K*invRuns rs=((2:ℚ)^a+1)*D) : 2^a≤ horizon rs.length z := by
  induction rs generalizing K D z with
  | nil =>
    simp only [invRuns,mul_one] at eq
    have raw : 2^a*K=(2^a+1)*D := by exact_mod_cast eq
    have dp : 0<2^a := by positivity
    have dk : D< K := by
      by_contra! le
      have up := Nat.mul_le_mul_left (2^a) le
      nlinarith only [raw,up,Dp]
    have gap := Nat.mul_le_mul_left (2^a) (Nat.succ_le_of_lt dk)
    change 2^a≤2*z
    nlinarith only [gap,raw,Dz,Nat.zero_le z]
  | cons r rs ih =>
    by_cases short : 2^a≤2*z
    · exact short.trans (le_max_left ..)
    have endOdd := (r.valid r.n le_rfl).1
    have init := initial_run r rs odd Dp Kz (by omega) (fun q hq => (ord.1 q hq).le)
      (size r (by simp)) (separate r (by simp)) eq
    have target := r.prefix_balance rs r.n le_rfl eq
    simp only [Run.tailInv,Nat.sub_self,Run.invPart,one_mul] at target
    have kb := Nat.mul_le_mul Kz init.1
    have next := ih (odd.mul endOdd) (show 0< r.coeff D r.n by unfold Run.coeff; positivity)
      (init.2.le.trans kb) kb ord.2 (fun q hq => size q (by simp [hq])) (fun q hq => separate q (by simp [hq])) target
    exact next.trans (le_max_right ..)

namespace Run

noncomputable def support (r : Run) : Finset ℕ := (Finset.range (r.n+1)).image r.p

theorem mem_support (r : Run) {q : ℕ} : q∈r.support ↔ ∃i≤ r.n,r.p i=q := by
  simp [support]

theorem support_valid (r : Run) {p : ℕ} (hp : p∈r.support) : Odd p ∧ 2< p := by
  obtain ⟨i,hi,rfl⟩ := r.mem_support.mp hp
  exact r.valid _ hi

noncomputable def entryInv (p : ℕ) : ℚ := (p:ℚ)/(p+1)

theorem invPart_product (r : Run) (s t : ℕ) :
    r.invPart s t=∏i∈Finset.range t,entryInv (r.p (s+i)) := by
  induction t generalizing s with
  | zero => simp [invPart]
  | succ t ih =>
    rw [Finset.prod_range_succ',invPart,ih]
    simp only [Nat.add_zero,entryInv]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have eq : s+1+i=s+(i+1) := by omega
    rw [eq]

theorem inv_support (r : Run) : r.inv=∏p∈r.support,entryInv p := by
  rw [support,Finset.prod_image r.mono.injective.injOn]
  simpa only [Run.inv,Nat.zero_add] using r.invPart_product 0 (r.n+1)

end Run

noncomputable def support : List Run → Finset ℕ
  | [] => ∅
  | r::rs => r.support∪support rs

theorem mem_runs {rs : List Run} {p : ℕ} : p∈support rs ↔ ∃r∈rs,p∈r.support := by
  induction rs with
  | nil => simp [support]
  | cons r rs ih => simp [support,ih]

theorem inv_support (rs : List Run) (ord : Ordered rs) :
    invRuns rs=∏p∈support rs,Run.entryInv p := by
  induction rs with
  | nil => simp [invRuns,support]
  | cons r rs ih =>
    have dis : Disjoint r.support (support rs) := by
      apply Finset.disjoint_left.mpr
      intro p head tail
      obtain ⟨i,hi,rfl⟩ := r.mem_support.mp head
      obtain ⟨q,hq,hp⟩ := mem_runs.mp tail
      obtain ⟨j,_,e⟩ := q.mem_support.mp hp
      have x := r.mono.monotone hi
      have y := q.mono.monotone (Nat.zero_le j)
      have z := ord.1 q hq
      omega
    rw [support,Finset.prod_union dis,invRuns,r.inv_support,ih ord.2]



open Finset
open scoped Classical

noncomputable def Pure (p q : ℕ) : Prop := ∃k : ℕ,2^k*p=q+1

noncomputable def pureBreaks : List ℕ → ℕ
  | x::y::ys => (if Pure x y then 0 else 1)+pureBreaks (y::ys)
  | _ => 0

noncomputable def gaps : List ℕ → ℕ
  | x::y::ys => (if x∣ y+1 then 0 else 1)+gaps (y::ys)
  | _ => 0

namespace Run

noncomputable def single (x : ℕ) (h : Odd x ∧ 2< x) : Run where
  n := 0
  p i := x+i
  k _ := 0
  mono := fun _ _ lt => Nat.add_lt_add_left lt x
  valid := fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using h
  step := fun i hi => by omega

theorem single_support (x : ℕ) (h : Odd x ∧ 2< x) : (single x h).support={x} := by
  simp [single,support]

noncomputable def prepend (r : Run) (x k : ℕ) (xp : Odd x ∧ 2< x) (lt : x< r.p 0)
    (eq : 2^k*x=r.p 0+1) : Run where
  n := r.n+1
  p := fun | 0 => x | i+1 => r.p i
  k := fun | 0 => k | i+1 => r.k i
  mono := strictMono_nat_of_lt_succ (fun | 0 => lt | i+1 => r.mono (Nat.lt_succ_self i))
  valid := fun | 0,_ => xp | i+1,h => r.valid i (by omega)
  step := fun | 0,_ => eq | i+1,h => r.step i (by omega)

theorem prepend_support (r : Run) (x k : ℕ) (xp : Odd x ∧ 2< x) (lt : x< r.p 0)
    (eq : 2^k*x=r.p 0+1) : (r.prepend x k xp lt eq).support=insert x r.support := by
  ext q
  rw [mem_support,Finset.mem_insert,mem_support]
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => exact Or.inl he.symm
    | succ i => exact Or.inr ⟨i,Nat.le_of_succ_le_succ hi,he⟩
  · rintro (rfl|h)
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨i+1,Nat.succ_le_succ hi,he⟩

end Run

private theorem head_cover (x : ℕ) (xs : List ℕ)
    (sorted : (x::xs).Pairwise (·<·)) (prime : ∀p∈x::xs,Odd p ∧ 2< p) :
    ∃r : Run,∃rs : List Run,r.p 0=x ∧ Ordered (r::rs) ∧
      support (r::rs)=(x::xs).toFinset ∧ (r::rs).length≤1+pureBreaks (x::xs) := by
  classical
  induction xs generalizing x with
  | nil =>
    let r := Run.single x (prime x (by simp))
    refine ⟨r,[],rfl,⟨by simp,trivial⟩,?_,by simp [pureBreaks]⟩
    simp [support,r,Run.single_support]
  | cons y ys ih =>
    have ch := List.pairwise_cons.mp sorted
    have old := ih y ch.2 (fun p hp => prime p (List.mem_cons_of_mem x hp))
    obtain ⟨r,rs,e,ord,covered,count⟩ := old
    have xy := ch.1 y (by simp)
    have xlt : x< r.p 0 := e ▸ xy
    have xp := prime x (by simp)
    by_cases edge : Pure x y
    · obtain ⟨k,hk⟩ := edge
      have eq : 2^k*x=r.p 0+1 := by rw [e]; exact hk
      let v := r.prepend x k xp xlt eq
      refine ⟨v,rs,rfl,⟨ord.1,ord.2⟩,?_,?_⟩
      · change v.support∪support rs=_
        rw [show v.support=insert x r.support from r.prepend_support .., Finset.insert_union]
        change insert x (support (r::rs))=_
        simp only [covered,List.toFinset_cons]
      · simpa only [List.length_cons,pureBreaks,if_pos (show Pure x y from ⟨k,hk⟩),Nat.zero_add] using count
    · let v := Run.single x xp
      refine ⟨v,r::rs,rfl,⟨?_,ord⟩,?_,?_⟩
      · intro q hq
        change x< q.p 0
        rcases List.mem_cons.mp hq with rfl|inRest
        · exact xlt
        · exact (xlt.trans_le (r.mono.monotone (Nat.zero_le r.n))).trans (ord.1 q inRest)
      · change v.support∪support (r::rs)=_
        simp only [show v.support={x} from Run.single_support ..,covered,List.toFinset_cons,Finset.singleton_union]
      · simp only [pureBreaks,if_neg edge,List.length_cons] at count ⊢
        omega

/-- Maximal successive dyadic runs give a cover with at most one more
block than there are non-dyadic consecutive pairs. -/
theorem sorted_cover (U : Finset ℕ) (prime : ∀p∈U,Odd p ∧ 2< p) :
    ∃rs : List Run,Ordered rs ∧ support rs=U ∧ rs.length≤1+pureBreaks (U.sort (·≤·)) := by
  classical
  let l := U.sort (·≤·)
  have mems : l.toFinset=U := Finset.sort_toFinset _ _
  have sorted : l.Pairwise (·<·) := U.sortedLT_sort.pairwise
  have pr (p : ℕ) (hp : p∈l) := prime p (mems ▸ List.mem_toFinset.mpr hp)
  change ∃rs : List Run, Ordered rs ∧ support rs=U ∧ rs.length≤1+pureBreaks l
  cases he : l with
  | nil =>
    have set : U=∅ := by rw [←mems,he]; rfl
    exact ⟨[],trivial,set.symm,by simp [pureBreaks]⟩
  | cons x xs =>
    obtain ⟨r,rs,_,ord,cov,card⟩ := head_cover x xs (he ▸ sorted) (he ▸ pr)
    exact ⟨r::rs,ord,cov.trans (he ▸ mems),card⟩



end OMA.Large128.WholeRuns

end

noncomputable section

/- The normalization by the simple prime 3 bounds the total binary
divisibility of all successor edges of all prime-power components. -/
namespace OMA.Large128.WholeRuns
open Finset

theorem relative_size {a K D : ℕ} {U : Finset ℕ} (r : Run) (sub : r.support⊆U)
    (odd : Odd K) (valid : ∀p∈U,Odd p)
    (eq : (2^a+1)*D*(∏p∈U,(p+1))=2^a*K*(∏p∈U,p)) :
    ∀i≤ r.n,r.p i≤(2^a+1)*r.p 0 := by
  have totalOdd : Odd (K*(∏p∈U,p)) := odd.mul
    (prod_induction (fun p : ℕ => p) Odd (fun _ _ => Odd.mul) odd_one valid)
  have twoPrime : Nat.Coprime 2 (K*(∏p∈U,p)) := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => by obtain ⟨k,hk⟩ := totalOdd; omega)
  have grows (i : ℕ) (hi : i≤ r.n) : r.p i≤2^(r.bits i)*r.p 0 := by
    induction i with
    | zero => simp [Run.bits]
    | succ i ih =>
      have old := ih (by omega)
      have edge := r.step i (by omega : i< r.n)
      have up := Nat.mul_le_mul_left (2^(r.k i)) old
      rw [edge] at up
      have extra : r.bits (i+1)=r.bits i+r.k i := sum_range_succ _ _
      rw [extra,pow_add]
      exact (Nat.le_succ _).trans (up.trans_eq (by ring))
  intro i hi
  let V := (range i).image fun j => r.p (j+1)
  have inc : V⊆U := by
    intro x hv
    obtain ⟨j,jv,rfl⟩ := mem_image.mp hv
    exact sub (r.mem_support.mpr ⟨j+1,by have := mem_range.mp jv; omega,rfl⟩)
  have dv : 2^(r.bits i)∣∏p∈V,(p+1) := by
    dsimp only [V]
    rw [prod_image (f:=fun p : ℕ => p+1) (by
      intro j _ k _ eq
      have h := r.mono.injective eq
      omega)]
    rw [Run.bits,←prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro j hj
    have e := r.step j (by have := mem_range.mp hj; omega : j< r.n)
    exact ⟨r.p j,e.symm⟩
  have all := dv.trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) inc)
  have total : 2^(r.bits i)∣2^a*(K*(∏p∈U,p)) := by
    rw [←Nat.mul_assoc,←eq]
    exact all.trans (dvd_mul_left _ _)
  have exp := (twoPrime.pow_left _).dvd_of_dvd_mul_right total
  have cap := Nat.le_of_dvd (by positivity : 0<2^a) exp
  exact (grows i hi).trans (Nat.mul_le_mul_right _ (by omega))

noncomputable def runHorizon (K D g : ℕ) :=
  (range (g+2)).sup fun j => (horizon j (max K D)).log2

/-- This bound is independent of the sizes of the coprime odd input values
and of the lengths of individual adjacency runs. -/
theorem full_component_bound {a K D g : ℕ} {U : Finset ℕ} (odd : Odd K) (dp : 0< D)
    (valid : ∀p∈U,Odd p ∧ 2< p) (cop : (U:Set ℕ).Pairwise Nat.Coprime)
    (few : pureBreaks (U.sort (·≤·))≤ g)
    (eq : (2^a+1)*D*(∏p∈U,(p+1))=2^a*K*(∏p∈U,p)) : a≤ runHorizon K D g := by
  obtain ⟨rs,ord,cover,card⟩ := sorted_cover U valid
  have incl (r : Run) (hr : r∈rs) : r.support⊆U := fun p hp => cover ▸ mem_runs.mpr ⟨r,hr,hp⟩
  have inv : (2:ℚ)^a*K*invRuns rs=((2:ℚ)^a+1)*D := by
    rw [inv_support rs ord,cover]
    have cast := congrArg (fun x:ℕ => (x:ℚ)) eq
    push_cast at cast
    have nz : (∏p∈U,((p:ℚ)+1))≠0 := (prod_pos (fun _ _ => by positivity)).ne'
    simp only [Run.entryInv,prod_div_distrib]
    rw [←mul_div_assoc,div_eq_iff nz]
    exact cast.symm
  have bounded := bound_runs rs odd dp (le_max_right K D) (le_max_left K D) ord
    (fun r hr => relative_size r (incl r hr) odd (fun p hp => (valid p hp).1) eq) (by
      intro r hr i ip hi
      apply cop (incl r hr (r.mem_support.mpr ⟨0,Nat.zero_le _,rfl⟩))
        (incl r hr (r.mem_support.mpr ⟨i,hi,rfl⟩))
      exact (r.mono ip).ne) inv
  have log := (Nat.le_log2 (by have p:=pow_pos (by decide : 0<(2:ℕ)) a; omega)).mpr bounded
  exact log.trans (le_sup (f:=fun j => (horizon j (max K D)).log2) (mem_range.mpr (by omega)))

end OMA.Large128.WholeRuns

end

noncomputable section

/- The normalized successor identity for complete odd prime-power values
of a unitary-perfect number in which 3 occurs simply. -/
namespace OMA.Large128.WholeRuns
open Finset

noncomputable def bases (n : ℕ) := (n.primeFactors.erase 2).erase 3

noncomputable def blocks (n : ℕ) := (bases n).image fun p => p^n.factorization p

private theorem base_facts {n p : ℕ} (np : 0< n) (hp : p∈bases n) :
    p.Prime ∧ 2< p ∧ 0< n.factorization p ∧ Odd (p^n.factorization p) ∧ 2< p^n.factorization p := by
  obtain ⟨_,h2⟩ := mem_erase.mp hp
  obtain ⟨p2,pm⟩ := mem_erase.mp h2
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp pm
  have low := pp.two_le
  have ep := pp.factorization_pos_of_dvd np.ne' pn
  have pw := Nat.pow_le_pow_right (by omega : 0< p) (by omega : 1≤ n.factorization p)
  rw [pow_one] at pw
  exact ⟨pp,by omega,ep,(pp.odd_of_ne_two p2).pow,by omega⟩

private theorem powered_coprime {n p q : ℕ} (np : 0< n) (hp : p∈bases n) (hq : q∈bases n)
    (ne : p≠q) : (p^n.factorization p).Coprime (q^n.factorization q) :=
  (((Nat.coprime_primes (base_facts np hp).1 (base_facts np hq).1).mpr ne).pow_left _).pow_right _

theorem block_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n)
    (three : 3∣ n) (simple : n.factorization 3=1) :
    (∀w∈blocks n,Odd w ∧ 2< w) ∧ ((blocks n):Set ℕ).Pairwise Nat.Coprime ∧
    (2^(padicValNat 2 n)+1)*2*(∏w∈blocks n,(w+1))=
      2^(padicValNat 2 n)*3*(∏w∈blocks n,w) := by
  have valid (w : ℕ) (hw : w∈blocks n) : Odd w ∧ 2< w := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact (base_facts h.2 hp).2.2.2
  have pair : ((blocks n):Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact powered_coprime h.2 hp hq (fun eq => ne (eq ▸ rfl))
  have inj : Set.InjOn (fun p => p^n.factorization p) (bases n) := by
    intro p hp q hq equal
    by_contra ne
    change p^n.factorization p=q^n.factorization q at equal
    have cop := powered_coprime h.2 hp hq ne
    rw [equal,Nat.coprime_self] at cop
    have size := (base_facts h.2 hq).2.2.2.2
    omega
  have twoM := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,h.2.ne'⟩
  have threeM : 3∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,h.2.ne'⟩⟩
  have extract (f : ℕ→ℕ) : ∏p∈n.primeFactors,f p=f 2*(f 3*∏p∈bases n,f p) := by
    rw [←mul_prod_erase n.primeFactors f twoM,←mul_prod_erase (n.primeFactors.erase 2) f threeM]
    rfl
  have pos := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h.2.ne'
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [extract (fun p => p^n.factorization p),simple,pow_one,Nat.factorization_def n Nat.prime_two] at pos
  rw [extract (fun p => 1+p^n.factorization p),simple,pow_one,Nat.factorization_def n Nat.prime_two] at bal
  have balanced := bal.trans (congrArg (fun t : ℕ => 2*t) pos.symm)
  refine ⟨valid,pair,?_⟩
  simp only [blocks,prod_image inj]
  simp only [Nat.add_comm 1] at balanced
  nlinarith only [balanced]

theorem physical_full_breaks {n g : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n)
    (three : 3∣ n) (simple : n.factorization 3=1) (few : pureBreaks ((blocks n).sort (·≤·))≤ g) :
    padicValNat 2 n ≤ runHorizon 3 2 g := by
  obtain ⟨valid,cop,eq⟩ := block_data h two three simple
  exact full_component_bound (by decide) (by decide) valid cop few eq

end OMA.Large128.WholeRuns

end

noncomputable section

/- At bounded repeated-prime count the unitary-perfect numbers with a
bounded number of breaks between ordinary dyadic successors form a finite
set. The repeated primes and their exponents can vary freely. -/
namespace OMA.Large128.WholeRuns
open Finset
open scoped Classical

private noncomputable def edgeCost : Option ℕ → ℕ → ℕ
  | none,_ => 0
  | some x,y => if Pure x y then 0 else 1

private noncomputable def scan (p : Option ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => edgeCost p x+scan (some x) xs

private theorem scan_cons (p : ℕ) (l : List ℕ) : scan (some p) l=pureBreaks (p::l) := by
  induction l generalizing p with
  | nil => simp [scan,pureBreaks]
  | cons x xs ih => simp only [scan,edgeCost,ih,pureBreaks]

private theorem scan_nil (l : List ℕ) : scan none l=pureBreaks l := by
  cases l with
  | nil => simp [scan,pureBreaks]
  | cons x xs => simp only [scan,edgeCost,Nat.zero_add,scan_cons]

private theorem cost_le (p : Option ℕ) (x : ℕ) : edgeCost p x≤1 := by
  cases p with
  | none => simp [edgeCost]
  | some p => simp only [edgeCost]; split <;> omega

private theorem scan_change (p q : Option ℕ) (l : List ℕ) : scan p l≤ scan q l+1 := by
  cases l with
  | nil => simp [scan]
  | cons x xs => simp only [scan]; have := cost_le p x; omega

theorem filter_breaks (f : ℕ→Bool) (l : List ℕ) :
    pureBreaks l≤ pureBreaks (l.filter f)+2*(l.filter fun x => !(f x)).length := by
  have scanBound (p : Option ℕ) : scan p l≤ scan p (l.filter f)+2*(l.filter fun x => !(f x)).length := by
    induction l generalizing p with
    | nil => simp [scan]
    | cons x xs ih =>
      cases t : f x with
      | true => simp only [List.filter_cons,t,Bool.not_true,if_true,Bool.false_eq_true,if_false,scan]
                have := ih (some x)
                omega
      | false => simp only [List.filter_cons,t,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,scan]
                 have rest := ih (some x)
                 have start := scan_change (some x) p (xs.filter f)
                 have add := cost_le p x
                 omega
  simpa only [scan_nil] using scanBound none

noncomputable def ordinaryList (n : ℕ) := ((blocks n).sort (·≤·)).filter fun p => decide p.Prime

theorem ordinary_mem {n p : ℕ} (np : 0< n) :
    p∈ordinaryList n ↔ p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣ n ∧ n.factorization p=1 := by
  constructor
  · intro m
    obtain ⟨ls,test⟩ := List.mem_filter.mp m
    have pp : p.Prime := of_decide_eq_true test
    have inc := ((blocks n).mem_sort (·≤·)).mp ls
    obtain ⟨b,hb,eq⟩ := mem_image.mp inc
    have exp : n.factorization b=1 := by
      by_contra bad
      exact (Nat.Prime.not_prime_pow' bad) (eq ▸ pp)
    rw [exp,pow_one] at eq
    subst b
    obtain ⟨n3,mem⟩ := mem_erase.mp hb
    obtain ⟨n2,prime⟩ := mem_erase.mp mem
    exact ⟨pp,n2,n3,Nat.dvd_of_mem_primeFactors prime,exp⟩
  · rintro ⟨pr,p2,p3,dv,exp⟩
    apply List.mem_filter.mpr
    refine ⟨((blocks n).mem_sort (·≤·)).mpr (mem_image.mpr ⟨p,?_,by simp [exp]⟩),decide_eq_true pr⟩
    exact mem_erase.mpr ⟨p3,mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,dv,np.ne'⟩⟩⟩

theorem break_bound {n : ℕ} {S : Finset ℕ} (np : 0< n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    pureBreaks ((blocks n).sort (·≤·))≤ pureBreaks (ordinaryList n)+2*S.card := by
  let l := (blocks n).sort (·≤·)
  let bad := l.filter fun x => !(decide x.Prime)
  have inc : bad.toFinset⊆S.image (fun p => p^n.factorization p) := by
    intro x hx
    obtain ⟨hm,abs⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (((blocks n).mem_sort (·≤·)).mp hm)
    obtain ⟨_,mem⟩ := mem_erase.mp hp
    obtain ⟨p2,m⟩ := mem_erase.mp mem
    obtain ⟨pr,pn,_⟩ := Nat.mem_primeFactors.mp m
    have ep := pr.factorization_pos_of_dvd np.ne' pn
    have ne : n.factorization p≠1 := by
      intro eq
      simp [eq,pr] at abs
    refine mem_image.mpr ⟨p,(hs p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization np.ne').mpr (by omega)⟩,rfl⟩
  have cnt := (card_le_card inc).trans card_image_le
  have nd : bad.Nodup := (Finset.sort_nodup _ _).filter _
  rw [List.toFinset_card_of_nodup nd] at cnt
  have old := filter_breaks (fun x => decide x.Prime) l
  change pureBreaks l≤ pureBreaks (ordinaryList n)+2*bad.length at old
  exact old.trans (by omega)

theorem exponent_by_ordinary_breaks {n m g : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣ n) (three : 3∣ n) (simple : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (kernelCap : S.card≤ m)
    (chainCap : pureBreaks (ordinaryList n)≤ g) : padicValNat 2 n≤ runHorizon 3 2 (g+2*m) :=
  physical_full_breaks h two three simple ((break_bound h.2 hs).trans (by omega))

theorem finite_by_ordinary_breaks (m g : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 2∣ n ∧ 3∣ n ∧ n.factorization 3=1 ∧
      (∃S : Finset ℕ,(∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧ S.card≤ m) ∧
      pureBreaks (ordinaryList n)≤ g}.Finite := by
  let W := ⋃c∈Set.Iic (runHorizon 3 2 (g+2*m)+2),{n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=c}
  have fin : W.Finite := (Set.finite_Iic _).biUnion fun c _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors c
  apply fin.subset
  rintro n ⟨h,two,three,simple,⟨S,hs,cap⟩,chain⟩
  have exp := exponent_by_ordinary_breaks h two three simple hs cap chain
  have card := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le h
  exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨h,rfl⟩

end OMA.Large128.WholeRuns

end

noncomputable section

/- A computable gap count and an equivalent bound for any family in
the 16381 branch or with the same bounded repeated-prime count. -/
namespace OMA.Large128.WholeRuns
open Finset

noncomputable def oddPredecessor (q : ℕ) := (q+1)/2^(padicValNat 2 (q+1))

theorem pure_iff_predecessor {p q : ℕ} (odd : Odd p) : Pure p q ↔ p=oddPredecessor q := by
  have ny := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
  change ¬2∣(q+1)/2^((q+1).factorization 2) at ny
  have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have ov : Odd (oddPredecessor q) := by
    unfold oddPredecessor
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.odd_iff.mpr (by omega)
  have de : 2^(padicValNat 2 (q+1))*oddPredecessor q=q+1 := by
    simpa only [oddPredecessor,Nat.factorization_def _ Nat.prime_two] using eq
  constructor
  · rintro ⟨k,hk⟩
    exact (two_part_unique odd ov (hk.trans de.symm)).2
  · rintro rfl
    exact ⟨_,de⟩

noncomputable def defects (n : ℕ) :=
  let l:=ordinaryList n
  ((l.zip l.tail).filter fun xy => decide (xy.1≠oddPredecessor xy.2)).length

private theorem breaks_zip (l : List ℕ) (odd : ∀p∈l,Odd p) :
    pureBreaks l=((l.zip l.tail).filter fun xy => decide (xy.1≠oddPredecessor xy.2)).length := by
  classical
  match l with
  | [] => rfl
  | [x] => rfl
  | x::y::ys =>
    calc
      _=(if Pure x y then 0 else 1)+pureBreaks (y::ys) := rfl
      _=_ := by
        rw [breaks_zip (y::ys) (fun p hp => odd p (List.mem_cons_of_mem x hp)),pure_iff_predecessor (odd x (by simp))]
        by_cases hit : x=oddPredecessor y <;> simp [hit,Nat.add_comm]

theorem defects_eq {n : ℕ} (pos : 0< n) : defects n=pureBreaks (ordinaryList n) :=
  (breaks_zip _ fun p hp => by
    obtain ⟨pp,nt,_⟩ := (ordinary_mem pos).mp hp
    exact pp.odd_of_ne_two nt).symm

private theorem breaks_le_length (l : List ℕ) : pureBreaks l≤ l.length := by
  match l with
  | [] => decide
  | [x] => change 0≤1; decide
  | x::y::ys =>
    have h := breaks_le_length (y::ys)
    simp only [pureBreaks,List.length_cons] at h ⊢
    split <;> omega

theorem defects_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : defects n≤ padicValNat 2 n+1 := by
  rw [defects_eq h.2]
  have l := breaks_le_length (ordinaryList n)
  have nodup : (ordinaryList n).Nodup := (Finset.sort_nodup _ _).filter _
  have sub : (ordinaryList n).toFinset⊆n.primeFactors.filter (fun p => p≠2) := by
    intro p hp
    obtain ⟨pp,p2,_,pn,_⟩ := (ordinary_mem h.2).mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩,p2⟩
  have bound := (card_le_card sub).trans (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h)
  rw [List.toFinset_card_of_nodup nodup] at bound
  exact l.trans bound

theorem exponent_iff_defects {m : ℕ} (R : ℕ→Prop) (data : ∀n,R n →
    Erdos1052.IsUnitaryPerfect n ∧ 2∣ n ∧ 3∣ n ∧ n.factorization 3=1 ∧
    ∃S : Finset ℕ,(∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧ S.card≤ m) :
    (∃A : ℕ,∀n,R n → padicValNat 2 n≤ A) ↔ (∃g : ℕ,∀n,R n → defects n≤ g) := by
  constructor
  · rintro ⟨A,bound⟩
    exact ⟨A+1,fun n hn => (defects_le (data n hn).1).trans (Nat.add_le_add_right (bound n hn) _)⟩
  · rintro ⟨g,cap⟩
    refine ⟨runHorizon 3 2 (g+2*m),?_⟩
    intro n hn
    obtain ⟨h,two,three,simple,S,hs,lim⟩ := data n hn
    exact exponent_by_ordinary_breaks h two three simple hs lim ((defects_eq h.2) ▸ cap n hn)

end OMA.Large128.WholeRuns

end

end

noncomputable section

/- Direct public expression for consecutive ordinary dyadic successors. -/
namespace OMA.Large128.WholeRuns
open Finset

noncomputable def publicList (n : ℕ) :=
  (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)).sort (·≤·)

theorem list_eq_public {n : ℕ} (np : 0<n) : ordinaryList n=publicList n := by
  have ls : (ordinaryList n).Pairwise (·≤·) :=
    ((blocks n).pairwise_sort (·≤·)).filter _
  have rs : (publicList n).Pairwise (·≤·) := Finset.pairwise_sort _ _
  have ln : (ordinaryList n).Nodup := (Finset.sort_nodup _ _).filter _
  have rn : (publicList n).Nodup := Finset.sort_nodup _ _
  apply List.Perm.eq_of_pairwise' ls rs
  apply List.perm_ext_iff_of_nodup ln rn |>.mpr
  intro p
  rw [ordinary_mem np]
  simp only [publicList,Finset.mem_sort,mem_filter,mem_erase,Nat.mem_primeFactors]
  have nz := np.ne'
  tauto

theorem count_public {n : ℕ} (np : 0<n) :
    let l:=publicList n
    ((l.zip l.tail).filter fun t => decide (t.1≠(t.2+1)/2^(padicValNat 2 (t.2+1)))).length=defects n := by
  dsimp only
  rw [←list_eq_public np]
  rfl

end OMA.Large128.WholeRuns

end

noncomputable section

/- Failure of pure adjacency can be charged either to a missing ordinary
divisibility or to a successor involving a repeated prime. -/
namespace OMA.Large128.WholeRuns
open Finset OMA.ElevenIndexPairs
open scoped Classical

noncomputable def ordinary (n : ℕ) : Finset ℕ := (ordinaryList n).toFinset

noncomputable def charged (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (ordinary n).filter fun p => (S.filter fun z => z∣ p+1).Nonempty

private noncomputable def receipts (T : Finset ℕ) (y : ℕ) := T.filter fun q => q∣ y+1

private theorem ordinary_facts {n p : ℕ} (np : 0< n) (hp : p∈ordinary n) :
    p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣ n ∧ n.factorization p=1 :=
  (ordinary_mem np).mp (List.mem_toFinset.mp hp)

private theorem simple_facts {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (three : 3∣ n) (simple : n.factorization 3=1) (hp : p∈insert 3 (ordinary n)) :
    p.Prime ∧ p≠2 ∧ p∣ n ∧ n.factorization p=1 := by
  rcases mem_insert.mp hp with rfl|mem
  · exact ⟨Nat.prime_three,by decide,three,simple⟩
  · obtain ⟨pr,p2,_,div,e⟩ := ordinary_facts h.2 mem
    exact ⟨pr,p2,div,e⟩

private theorem receipt_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (three : 3∣ n) (simple : n.factorization 3=1) :
    (∑y∈ordinary n,(receipts (insert 3 (ordinary n)) y).card)≤(ordinary n).card+1 := by
  let T:=insert 3 (ordinary n)
  let A:=receipts T
  have disjoint : ((ordinary n):Set ℕ).PairwiseDisjoint A := by
    intro y hy z hz ne
    apply disjoint_left.mpr
    intro p py pz
    obtain ⟨tf,dy⟩ := mem_filter.mp py
    obtain ⟨_,dz⟩ := mem_filter.mp pz
    obtain ⟨pp,p2,_,e⟩ := simple_facts h three simple tf
    obtain ⟨yp,_,_,yn,ey⟩ := ordinary_facts h.2 hy
    obtain ⟨zp,_,_,zn,ez⟩ := ordinary_facts h.2 hz
    have sq := collision h yp yn zp zn ne pp p2 (by simpa only [ey,pow_one,Nat.add_comm] using dy)
      (by simpa only [ez,pow_one,Nat.add_comm] using dz)
    have val := (pp.pow_dvd_iff_le_factorization h.2.ne').mp sq
    omega
  have sub : (ordinary n).biUnion A⊆T := by
    intro p hp
    obtain ⟨y,_,py⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp py).1
  have cap := (card_le_card sub).trans (card_insert_le _ _)
  rwa [card_biUnion disjoint] at cap

private theorem side_prime {n x y : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n)
    (xm : x∈ordinary n) (ym : y∈ordinary n) (edge : x∣ y+1) (im : ¬Pure x y)
    (unpaid : y∉charged n S) :
    ∃q∈insert 3 (ordinary n),q≠x ∧ q∣ y+1 := by
  obtain ⟨w,eq⟩ := edge
  have wpos : 0< w := by by_contra! no; simp [show w=0 by omega] at eq
  have other : ∃q : ℕ,q.Prime ∧ q≠2 ∧ q∣ w := by
    by_contra! empty
    have power := Nat.eq_prime_pow_of_unique_prime_dvd wpos.ne' fun {p} hp pd => by
      by_contra ne
      exact empty p hp ne pd
    exact im ⟨w.primeFactorsList.length,(congrArg (fun t : ℕ => t*x) power.symm).trans
      ((Nat.mul_comm w x).trans eq.symm)⟩
  obtain ⟨q,qp,q2,qw⟩ := other
  have qy : q∣ y+1 := eq ▸ (qw.trans (dvd_mul_left w x))
  obtain ⟨xp,x2,_,_,ex⟩ := ordinary_facts h.2 xm
  obtain ⟨yp,_,_,yn,ey⟩ := ordinary_facts h.2 ym
  have qn := component h yp yn qp q2 (by simpa only [ey,pow_one,Nat.add_comm] using qy)
  have out : q∉S := fun member => unpaid (mem_filter.mpr ⟨ym,q,mem_filter.mpr ⟨member,qy⟩⟩)
  have pos := qp.factorization_pos_of_dvd h.2.ne' qn
  have no : ¬2≤ n.factorization q := fun big => out ((hs q).mpr
    ⟨qp,q2,(qp.pow_dvd_iff_le_factorization h.2.ne').mpr big⟩)
  have mem : q∈insert 3 (ordinary n) := by
    by_cases qt : q=3
    · exact mem_insert.mpr (Or.inl qt)
    · exact mem_insert_of_mem (List.mem_toFinset.mpr ((ordinary_mem h.2).mpr ⟨qp,q2,qt,qn,by omega⟩))
  refine ⟨q,mem,?_,qy⟩
  intro same
  subst q
  have square : x^2∣ y+1 := eq ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left x qw)
  have product : y+1∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    have factor := dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨yp,yn,h.2.ne'⟩)
    simpa only [ey,pow_one,Nat.add_comm 1 y] using factor
  have relatively := (Nat.prime_two.coprime_iff_not_dvd.mpr fun dv =>
    x2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two xp).mp dv).symm).symm
  have magnitude := (xp.pow_dvd_iff_le_factorization h.2.ne').mp
    ((relatively.pow_left 2).dvd_of_dvd_mul_left (square.trans product))
  omega

private theorem row_charge {n x y : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n)
    (xm : x∈ordinary n) (ym : y∈ordinary n) (edge : x∣ y+1) :
    1+(if Pure x y then 0 else 1)≤
      (receipts (insert 3 (ordinary n)) y).card+(if y∈charged n S then 1 else 0) := by
  have one : x∈receipts (insert 3 (ordinary n)) y := mem_filter.mpr ⟨mem_insert_of_mem xm,edge⟩
  have lb := card_pos.mpr ⟨x,one⟩
  by_cases pure : Pure x y
  · simp only [if_pos pure]; omega
  · simp only [if_neg pure]
    by_cases paid : y∈charged n S
    · simp only [if_pos paid]; omega
    · simp only [if_neg paid,Nat.add_zero]
      obtain ⟨q,hq,ne,dv⟩ := side_prime h hs xm ym edge pure paid
      have second : q∈receipts (insert 3 (ordinary n)) y := mem_filter.mpr ⟨hq,dv⟩
      exact one_lt_card.mpr ⟨q,second,x,one,ne⟩

private theorem ledger (n : ℕ) (S : Finset ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (x : ℕ) (xs : List ℕ)
    (inside : ∀p∈x::xs,p∈ordinary n) :
    xs.length+pureBreaks (x::xs)≤
      (xs.map fun y => (receipts (insert 3 (ordinary n)) y).card).sum+
      (xs.map fun y => if y∈charged n S then 1 else 0).sum+2*gaps (x::xs) := by
  induction xs generalizing x with
  | nil => simp [pureBreaks,gaps]
  | cons y ys ih =>
    have tail := ih y fun p hp => inside p (List.mem_cons_of_mem x hp)
    simp only [List.length_cons,List.map_cons,List.sum_cons,pureBreaks,gaps]
    by_cases edge : x∣ y+1
    · have step := row_charge h hs (inside x (by simp)) (inside y (by simp)) edge
      simp only [if_pos edge,Nat.zero_add]
      omega
    · simp only [if_neg edge]
      split <;> omega

/-- Multiple copies of a repeated prime in a successor cost just one hit. -/
theorem pure_breaks_by_charged_gaps {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (three : 3∣ n) (simple : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    defects n ≤ 2*gaps (ordinaryList n)+(charged n S).card+2 := by
  rw [defects_eq h.2]
  let l:=ordinaryList n
  let U:=ordinary n
  let C:=charged n S
  let charge := fun y => (receipts (insert 3 U) y).card
  let mark := fun y => if y∈C then 1 else 0
  have nd : l.Nodup := (Finset.sort_nodup _ _).filter _
  have all : l.toFinset=U := rfl
  have c : (l.map charge).sum≤ U.card+1 := by
    rw [←List.sum_toFinset charge nd,all]
    exact receipt_budget h three simple
  have count : U.card=l.length := all ▸ List.toFinset_card_of_nodup nd
  have filtered : U.filter (fun y => y∈C)=C := by
    ext p
    change p∈(ordinary n).filter (fun y => y∈charged n S) ↔ p∈charged n S
    exact ⟨fun hit => (mem_filter.mp hit).2,fun hit => mem_filter.mpr ⟨(mem_filter.mp hit).1,hit⟩⟩
  have hits : (l.map mark).sum=C.card := by
    rw [←List.sum_toFinset mark nd,all]
    simpa only [mark,Finset.sum_boole,Nat.cast_id] using congrArg (fun k : Finset ℕ => k.card) filtered
  change pureBreaks l≤2*gaps l+C.card+2
  cases list : l with
  | nil => simp [pureBreaks,gaps]
  | cons x xs =>
    have inc (p : ℕ) (hp : p∈x::xs) : p∈ordinary n := by
      apply List.mem_toFinset.mpr
      change p∈l
      rw [list]
      exact hp
    have step := ledger n S h hs x xs inc
    change xs.length+pureBreaks (x::xs)≤(xs.map charge).sum+(xs.map mark).sum+2*gaps (x::xs) at step
    simp only [list,List.map_cons,List.sum_cons,List.length_cons] at c count hits
    omega

theorem exponent_by_charged_gaps {n m g k : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n) (three : 3∣ n) (simple : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (size : S.card≤ m)
    (missing : gaps (ordinaryList n)≤ g) (hits : (charged n S).card≤ k) :
    padicValNat 2 n≤ runHorizon 3 2 (2*g+k+2+2*m) := by
  have bound := pure_breaks_by_charged_gaps h three simple hs
  rw [defects_eq h.2] at bound
  exact exponent_by_ordinary_breaks h two three simple hs size (by omega)

end OMA.Large128.WholeRuns

end

noncomputable section

/- Separate the distinct ordinary successors supplied by the repeated primes
into exclusive and shared suppliers. -/
namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass OMA.Large128.WholeRuns

noncomputable def touched (T S : Finset ℕ) := T.filter fun p => (S.filter fun u => u∣ p+1).Nonempty

noncomputable def shared (T S : Finset ℕ) :=
  T.filter fun p => ((T.erase p).filter fun q => (S.filter fun u => u∣ p+1 ∧ u∣ q+1).Nonempty).Nonempty

theorem mem_shared {T S : Finset ℕ} {p : ℕ} : p∈shared T S ↔
    p∈T ∧ ∃q∈T,q≠p ∧ ∃u∈S,u∣ p+1 ∧ u∣ q+1 := by
  constructor
  · intro m
    obtain ⟨pm,q,qm⟩ := mem_filter.mp m
    obtain ⟨qT,u,um⟩ := mem_filter.mp qm
    obtain ⟨qu,dp,dq⟩ := mem_filter.mp um
    exact ⟨pm,q,(mem_erase.mp qT).2,(mem_erase.mp qT).1,u,qu,dp,dq⟩
  · rintro ⟨pm,q,qT,ne,u,um,dp,dq⟩
    exact mem_filter.mpr ⟨pm,q,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,qT⟩,u,mem_filter.mpr ⟨um,dp,dq⟩⟩⟩

theorem exclusive_bound (T S : Finset ℕ) :
    (touched T S).card≤ S.card+(shared T S).card := by
  classical
  let E:=touched T S\shared T S
  have witness (p : ℕ) (m : p∈E) : ∃u∈S,u∣ p+1 := by
    obtain ⟨_,u,um⟩ := mem_filter.mp (mem_sdiff.mp m).1
    exact ⟨u,mem_filter.mp um⟩
  let f (p : ℕ) := if h : p∈E then (witness p h).choose else 0
  have use' (p : ℕ) (m : p∈E) : f p∈S ∧ f p∣ p+1 := by
    simpa only [f,dif_pos m] using (witness p m).choose_spec
  have incl : Set.MapsTo f (↑E) (↑S) := fun p hp => (use' p hp).1
  have inj : Set.InjOn f (↑E) := by
    intro p pm q qm eq
    by_contra ne
    have pt := (mem_filter.mp (mem_sdiff.mp pm).1).1
    have qt := (mem_filter.mp (mem_sdiff.mp qm).1).1
    exact (mem_sdiff.mp pm).2 (mem_shared.mpr ⟨pt,q,qt,Ne.symm ne,f p,(use' p pm).1,
      (use' p pm).2,eq.symm ▸ (use' q qm).2⟩)
  have cap : E.card≤ S.card := Finset.card_le_card_of_injOn f incl inj
  have cover : touched T S⊆E∪shared T S := by
    intro p pm
    by_cases found : p∈shared T S
    · exact mem_union_right E found
    · exact mem_union_left _ (mem_sdiff.mpr ⟨pm,found⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (by omega))

noncomputable def remaining (n : ℕ) (S : Finset ℕ) := (extras n S).erase 19423

theorem ordinary_cover {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    ordinary n⊆remaining n S∪insert 19423 fixed := by
  intro p pm
  obtain ⟨hp,p2,_,pn,e⟩ := (ordinary_mem h.2).mp (List.mem_toFinset.mp pm)
  by_cases inF : p∈insert 19423 fixed
  · exact mem_union_right _ inF
  · have ne : p≠19423 := fun eq => inF (eq ▸ mem_insert_self _ _)
    have nf : p∉fixed := fun m => inF (mem_insert_of_mem m)
    have outside : p∉S := fun m => by
      have val := (hp.pow_dvd_iff_le_factorization h.2.ne').mp ((hs p).mp m).2.2
      omega
    exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩⟩,outside⟩,nf⟩⟩)

theorem charged_bound {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    (charged n S).card≤ S.card+(shared (remaining n S) S).card+10 := by
  let T:=remaining n S
  let F:=insert 19423 fixed
  have cover : charged n S⊆touched T S∪F := by
    intro p pm
    obtain ⟨o,hit⟩ := mem_filter.mp pm
    rcases mem_union.mp (ordinary_cover h hs o) with t|f
    · exact mem_union_left _ (mem_filter.mpr ⟨t,hit⟩)
    · exact mem_union_right _ f
  have fc : F.card=10 := by decide
  change (charged n S).card≤ S.card+(shared T S).card+10
  have cap := exclusive_bound T S
  exact (card_le_card cover).trans ((card_union_le _ _).trans (by omega))

theorem finite_suppliers {n m g k : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣ n) (three : 3∣ n) (single : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (size : S.card≤ m)
    (breaks : gaps (ordinaryList n)≤ g) (suppliers : (shared (remaining n S) S).card≤ k) :
    padicValNat 2 n≤ runHorizon 3 2 (2*g+(m+k+10)+2+2*m) :=
  exponent_by_charged_gaps h two three single hs size breaks (by
    have bound := charged_bound h hs
    omega)


theorem gaps_zip (l : List ℕ) :
    gaps l=((l.zip l.tail).filter (fun xy => decide (¬xy.1 ∣ xy.2+1))).length := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x::y::ys =>
    calc
      _ = (if x∣ y+1 then 0 else 1)+gaps (y::ys) := rfl
      _ = _ := by
        rw [gaps_zip (y::ys)]
        by_cases h : x∣ y+1 <;> simp [h,Nat.add_comm]


noncomputable def breaks (n : ℕ) :=
  let l:=publicList n
  ((l.zip l.tail).filter fun t => decide (¬t.1∣ t.2+1)).length

theorem breaks_eq {n : ℕ} (positive : 0< n) : breaks n=gaps (ordinaryList n) := by
  rw [gaps_zip,list_eq_public positive]
  rfl

theorem small_breaks {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) : breaks n≤(remaining n S).card+10 := by
  have cap := (card_le_card (ordinary_cover h hs)).trans (card_union_le _ _)
  have fc : (insert 19423 fixed).card=10 := by decide
  rw [fc] at cap
  have len : (ordinary n).card=(ordinaryList n).length :=
    List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _)
  rw [len] at cap
  rw [breaks,←list_eq_public h.2]
  exact (List.length_filter_le _ _).trans ((by simp : ((ordinaryList n).zip (ordinaryList n).tail).length≤(ordinaryList n).length).trans cap)

theorem bounded_or_sparse {n m g k : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣ n) (three : 3∣ n) (single : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (size : S.card≤ m)
    (case' : (remaining n S).card≤ g ∨ breaks n≤ g ∧ (shared (remaining n S) S).card≤ k) :
    padicValNat 2 n≤ runHorizon 3 2 (2*(g+10)+(m+(g+k)+10)+2+2*m) := by
  apply finite_suppliers h two three single hs size
  · rw [←breaks_eq h.2]
    rcases case' with fewer|⟨few,_⟩
    · have b := small_breaks h hs
      omega
    · omega
  · rcases case' with fewer|⟨_,few⟩
    · have m : (shared (remaining n S) S)⊆remaining n S := filter_subset _ _
      have t := card_le_card m
      omega
    · omega

end OMA.Large128.Shared19423

end

noncomputable section

/- Physical supplier data and the finite-support alternative for 19423. -/
namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass
abbrev P : ℕ := 59649589127497217
abbrev Q : ℕ := 5704689200685129054721
noncomputable def Physical (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈fixed,p∣ n) ∧ padicValNat 2 n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧
    P∈S ∧ Q∈S ∧ (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 19423 fixed) ∧
    ¬16381∣ n ∧ 19423∣ n

noncomputable def Structure19423 (n : ℕ) (S : Finset ℕ) :=
    let X := remaining n S
    3≤ S.card ∧ S.card≤954000000 ∧ 100000000001/100000000000<(∏p∈S,(1+5/(p:ℚ))) ∧
    1942446973841/1942400000000≤(∏p∈X,(1+(p:ℚ))/p) ∧ (∃z∈S\{P,Q},z≤500004191228*(S.card-2)) ∧
    (S.card=3 → ∃z∈S,25000≤ z ∧ z≤500004191222 ∧ S=insert z {P,Q}) ∧
    3≤ X.card ∧ (∀p∈X,p.Prime ∧ 50000≤ p) ∧
    (X.card=3 → ∃p∈X,(∀q∈X,p≤ q) ∧ p≤124021 ∧ ∃u∈S,u≤62011 ∧ (p+1=2*u ∨ p+1=4*u)) ∧
    (∀p∈X,(∀q∈X,p≤ q) → p≤239044 → (p∈({126943,131071,155383}:Finset ℕ) ∨
      ∃u∈S,p+1=2*u ∨ p+1=4*u ∨ p+1=8*u)) ∧
    ((∃p∈X,∀u∈S,¬u∣ p+1) ∨ (shared X S).Nonempty)


theorem structural {n : ℕ} {S : Finset ℕ} (inputs : Physical n S) : Structure19423 n S := by
  obtain ⟨h,hs,size,fd,rem,adm,thin,pS,qS,loc,off,hit⟩ := inputs
  have floor (u : ℕ) (um : u∈S) := (size u um).1
  have ha : 128≤ padicValNat 2 n := by omega
  obtain ⟨mass,lim,_⟩ := Kernel19423.actual h hs size fd rem adm pS loc hit
  obtain ⟨z,zIn,zCut⟩ := Refined19423.rank_cut pS qS mass
  have sub : Refined19423.core⊆S := insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩
  have rank := card_le_card (insert_subset_iff.mpr ⟨(mem_sdiff.mp zIn).1,sub⟩)
  rw [card_insert_of_notMem (mem_sdiff.mp zIn).2,show Refined19423.core.card=2 by decide] at rank
  obtain ⟨simple,massX⟩ := With19423.remaining_bounds h hs floor fd ha thin hit off
  have total := With19423.four_with_19423 h hs floor fd ha thin hit off
  have remNot : 19423∉S := fun hm => (by have x:=floor _ hm; omega)
  have paid : 19423∈extras n S := mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num1,hit,h.2.ne'⟩⟩,remNot⟩,by decide⟩
  have card : (remaining n S).card=(extras n S).card-1 := card_erase_of_mem paid
  refine ⟨rank,lim,mass,massX,⟨z,zIn,zCut⟩,?_,by omega,simple,?_,?_,?_⟩
  · intro three
    obtain ⟨u,uS,base,cut,_,eq⟩ := Refined19423.exact_three pS qS three floor mass
    exact ⟨u,uS,base,cut,eq⟩
  · intro few
    apply With19423.raw_four_small_kernel h hs floor fd ha thin hit off
    change (remaining n S).card=3 at few
    omega
  · intro p pm least upper
    rcases With19423.raw_least_options h hs floor fd hit pm least (simple p pm).2 upper with vals|forms
    · left
      simpa only [mem_insert,mem_singleton] using vals
    · exact Or.inr forms
  · rcases With19423.raw_kernel_dilemma h hs floor fd ha thin hit off with free|both
    · exact Or.inl free
    · obtain ⟨p,pm,q,qm,ne,u,um,dp,dq⟩ := both
      exact Or.inr ⟨p,mem_shared.mpr ⟨pm,q,qm,ne.symm,u,um,dp,dq⟩⟩

theorem transfer (g k : ℕ) :
    ∃A : ℕ,∀n S,Physical n S → Structure19423 n S ∧
      ((remaining n S).card≤ g ∨ breaks n≤ g ∧ (shared (remaining n S) S).card≤ k →
        padicValNat 2 n≤ A) := by
  refine ⟨WholeRuns.runHorizon 3 2 (2*(g+10)+(954000000+(g+k)+10)+2+2*954000000),?_⟩
  intro n S input
  have facts := structural input
  refine ⟨facts,?_⟩
  intro restrictions
  obtain ⟨h,hs,size,fd,r,_,_,_,_,_,_,_⟩ := input
  have two : 2∣ n := dvd_of_one_le_padicValNat (by omega : 1≤ padicValNat 2 n)
  have three := fd 3 (by decide)
  have positive := Nat.prime_three.factorization_pos_of_dvd h.2.ne' three
  have small : n.factorization 3≤1 := by
    by_contra! large
    have inS := (hs 3).mpr ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr large⟩
    exact (by decide : ¬25000≤3) (size 3 inS).1
  exact bounded_or_sparse h two three (Nat.le_antisymm small positive) hs facts.2.1 restrictions

end OMA.Large128.Shared19423

end

/-- The concrete supplier normalization and the transfer to a uniform two-adic bound. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1.H1 := OMA.Large128.Shared19423.transfer

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! The unitary divisor product restricts a common supplier of 7933 and 19423. -/

namespace SharedCore1052

def core : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}

/-- The fixed part of the product from the core and the common supplier. Here
308165318 is twice the product of 7933 and 19423. -/
def weight : ℕ := 308165318 * ∏ r ∈ core, (1+r)

lemma core_data : ∀ r ∈ core, Nat.Prime r ∧ r ≠ 2 ∧ r < 25000 ∧
    (r = 223 ∨ r ∣ weight) := by
  have data : ∀ r ∈ core, r ≠ 2 ∧ r < 25000 ∧ (r = 223 ∨ r ∣ weight) := by
    decide +kernel
  intro r hr
  refine ⟨?_, data r hr⟩
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst r <;> norm_num

def trialDivisors : Finset ℕ := {3,5,7,19,23,47,103,131,90841,96589}

/-- Every other candidate below the cutoff has one of the displayed trial divisors. -/
lemma candidate_table : ∀ j : Fin 15, ∀ m ∈ ({1,223} : Finset ℕ),
    let p := 308165318 * (2 ^ j.val * m) - 1
    p = 4930645087 ∨ p = 1099533854623 ∨ 7704132949999 ≤ p ∨
      ∃ d ∈ trialDivisors, d ∣ p := by
  decide +kernel

lemma small_candidates {p t : ℕ} (pr : p.Prime) (form : p+1 = 308165318*t)
    (small : t < 25000)
    (onlyPrime : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ t → q = 223) :
    p = 4930645087 ∨ p = 1099533854623 ∨ 7704132949999 ≤ p := by
  have tpos : 0 < t := by omega
  obtain ⟨j,m,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd tpos.ne'
  have md : m ∣ t := eq ▸ dvd_mul_left _ _
  have mpos : 0 < m := by obtain ⟨a,ha⟩ := odd; omega
  have msmall := (Nat.le_of_dvd tpos md).trans_lt small
  have choices : m ∈ ({1,223} : Finset ℕ) := by
    by_cases one : m = 1
    · simp [one]
    have mf := Nat.minFac_prime one
    have df := Nat.minFac_dvd m
    have ne : m.minFac ≠ 2 := by
      intro he
      rw [he] at df
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr df)
    have h := onlyPrime _ mf ne (df.trans md)
    by_cases pm : m.Prime
    · rw [pm.minFac_eq] at h
      simp [h]
    have bound := Nat.minFac_sq_le_self mpos pm
    rw [h] at bound
    omega
  have powle : 2^j ≤ t := Nat.le_of_dvd tpos (eq ▸ dvd_mul_right _ _)
  have jsmall : j < 15 := by
    by_contra! hj
    have high := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    omega
  have table := candidate_table ⟨j,jsmall⟩ m choices
  change (308165318*(2^j*m)-1 = _ ∨ _) at table
  rw [← eq, ← form, Nat.add_sub_cancel] at table
  rcases table with h | h | h | ⟨d,hd,hdiv⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · have bounds : ∀ d ∈ trialDivisors, 1 < d ∧ d < 100000 := by decide +kernel
    obtain ⟨lo,hi⟩ := bounds d hd
    rcases pr.eq_one_or_self_of_dvd d hdiv with h | h <;> omega

lemma even_power {p b e : ℕ} (pr : p.Prime) (even : Even e) (div : p ∣ b^e+1) :
    p % 4 ≠ 3 := by
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨k,rfl⟩ := even
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 div
  push_cast at hz
  rw [pow_add] at hz
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (b : ZMod p)^k)
  rw [pow_two]
  exact eq_neg_of_add_eq_zero_left hz

end SharedCore1052

open SharedCore1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro n hn S spec large
  change (∀ r ∈ core, r ∣ n) → _
  intro known gap p pm out d₁ d₂
  obtain ⟨p2,mem⟩ := Finset.mem_erase.mp pm
  obtain ⟨pr,pn,n0⟩ := Nat.mem_primeFactors.mp mem
  by_cases big : 7704132949999 ≤ p
  · exact ⟨Or.inr (Or.inr big), fun _ _ _ _ => big⟩
  have two : 2 ∣ p+1 :=
    (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr (pr.odd_of_ne_two p2))).two_dvd
  have base : 7933*19423 ∣ p+1 :=
    (show Nat.Coprime 7933 19423 by decide).mul_dvd_of_dvd_of_dvd d₁ d₂
  obtain ⟨t,form⟩ := (show Nat.Coprime 2 (7933*19423) by decide).mul_dvd_of_dvd_of_dvd two base
  clear d₁ d₂ two base
  change p+1 = 308165318*t at form
  have tpos : 0 < t := by omega
  have small : t < 25000 := by omega
  have simple {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (lo : r < 25000) : ¬r^2 ∣ n :=
    fun sq => (not_le.mpr lo) (large r ((spec r).2 ⟨rp,r2,sq⟩))
  have single {r : ℕ} (rp : r.Prime) (rd : r ∣ n) (ns : ¬r^2 ∣ n) :
      n.factorization r = 1 := by
    have low := rp.factorization_pos_of_dvd n0 rd
    have high := mt (rp.pow_dvd_iff_le_factorization n0).2 ns
    omega
  have ep := single pr pn (fun sq => out ((spec p).2 ⟨pr,p2,sq⟩))
  have ec {r : ℕ} (hr : r ∈ core) : n.factorization r = 1 := by
    obtain ⟨rp,r2,lo,_⟩ := core_data r hr
    exact single rp (known r hr) (simple rp r2 lo)
  have dis : p ∉ core := by
    intro hp
    have lo := (core_data p hp).2.2.1
    omega
  have sub : insert p core ⊆ n.primeFactors := by
    refine Finset.insert_subset mem ?_
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨(core_data r hr).1,known r hr,n0⟩
  have prod := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1+r^n.factorization r) sub
  have shifts : (∏ r ∈ core, (1+r^n.factorization r)) = ∏ r ∈ core, (1+r) := by
    apply Finset.prod_congr rfl
    intro r hr
    rw [ec hr,pow_one]
  rw [Finset.prod_insert dis,ep,pow_one,shifts,prod_eq_two_mul hn,add_comm 1 p,form] at prod
  have allFactors : weight*t ∣ 2*n := by
    simpa only [weight,mul_right_comm] using prod
  have onlyPrime (q : ℕ) (qp : q.Prime) (q2 : q ≠ 2) (qt : q ∣ t) : q = 223 := by
    have cop := (Nat.coprime_primes qp Nat.prime_two).2 q2
    have lo := (Nat.le_of_dvd tpos qt).trans_lt small
    have qn : q ∣ n := cop.dvd_of_dvd_mul_left ((qt.trans (dvd_mul_left _ _)).trans allFactors)
    have ns := simple qp q2 lo
    have qc : q ∈ core := gap q qp q2 qn ns (by omega)
    rcases (core_data q qc).2.2.2 with done | qw
    · exact done
    · apply False.elim
      apply ns
      apply (cop.pow_left 2).dvd_of_dvd_mul_left
      simpa only [pow_two] using (Nat.mul_dvd_mul qw qt).trans allFactors
  have cases := small_candidates pr form small onlyPrime
  refine ⟨cases, ?_⟩
  intro b e he hd
  have nr := even_power pr he hd
  rcases cases with h | h | h
  · subst p
    exact (nr (by decide)).elim
  · subst p
    exact (nr (by decide)).elim
  · exact h

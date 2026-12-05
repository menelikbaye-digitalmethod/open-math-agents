import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The residual balance at 1539 cannot occur: the path weights give an abundancy ratio below 3/2. The path and Mersenne bounds are from the merged R1.H2.R1 reduction. -/

namespace Residual1539


def cap (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
def weight : ℕ → ℚ
  | 3 => 1/1
  | 7 => 96/77
  | 11 => 9/8
  | 13 => 12/11
  | 31 => 256/243
  | 43 => 33/32
  | 61 => 248/243
  | 103 => 78/77
  | 127 => 96/95
  | p => cap p

lemma cap_antitone {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) : cap k ≤ cap j := by
  have h : (2 : ℚ) ≤ j := by exact_mod_cast hj
  have g : (j : ℚ) ≤ k := by exact_mod_cast hjk
  unfold cap
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma wt_upper (p : ℕ) : weight p ≤ cap p := by
  unfold weight
  split <;> first | exact le_rfl | norm_num [cap]

lemma wt_lower {p : ℕ} (hp : 5 ≤ p) : 1 + 1/(p : ℚ) ≤ weight p := by
  unfold weight
  split <;> try (expose_names; first | omega | norm_num)
  have h5 : (5 : ℚ) ≤ p := by exact_mod_cast hp
  unfold cap
  rw [le_div_iff₀ (by linarith)]
  have hp0 : (0 : ℚ) < p := by linarith
  field_simp
  nlinarith

lemma step {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime) (hd : c ∣ p+1)
    (hdbl : 2*c ≤ p+1) : (1+1/(c : ℚ))*weight p ≤ weight c := by
  have hm (j : ℕ) (h : j ≤ p) (hj : 2 ≤ j) : weight p ≤ cap j :=
    (wt_upper _).trans (cap_antitone hj h)
  by_cases h7 : c = 7
  · subst c
    by_cases hh : p = 13
    · subst p; norm_num [weight,cap]
    have hj : 27 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 3 := by omega
      have hpval : p = 7*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 27 hj (by decide)) (show 0 ≤ 1 + 1/(7:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h11 : c = 11
  · subst c
    by_cases hh : p = 43
    · subst p; norm_num [weight,cap]
    have hj : 65 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 11*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 65 hj (by decide)) (show 0 ≤ 1 + 1/(11:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h13 : c = 13
  · subst c
    by_cases hh : p = 103
    · subst p; norm_num [weight,cap]
    have hj : 155 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 11 := by omega
      have hpval : p = 13*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 155 hj (by decide)) (show 0 ≤ 1 + 1/(13:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h31 : c = 31
  · subst c
    by_cases hh : p = 61
    · subst p; norm_num [weight,cap]
    have hj : 123 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 3 := by omega
      have hpval : p = 31*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 123 hj (by decide)) (show 0 ≤ 1 + 1/(31:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h43 : c = 43
  · subst c
    have hj : 257 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 43*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 257 hj (by decide)) (show 0 ≤ 1 + 1/(43:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h61 : c = 61
  · subst c
    have hj : 487 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 7 := by omega
      have hpval : p = 61*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 487 hj (by decide)) (show 0 ≤ 1 + 1/(61:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h103 : c = 103
  · subst c
    have hj : 617 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 103*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 617 hj (by decide)) (show 0 ≤ 1 + 1/(103:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h127 : c = 127
  · subst c
    have hj : 761 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 127*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 761 hj (by decide)) (show 0 ≤ 1 + 1/(127:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  have h3 : c ≠ 3 := by omega
  have he : weight c = cap c := by unfold weight; split <;> first | rfl | omega
  rw [he]
  apply (mul_le_mul_of_nonneg_left (wt_upper p) (show (0:ℚ) ≤ 1+1/(c:ℚ) by exact add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _)))).trans
  have hc' : (5 : ℚ) ≤ c := by exact_mod_cast hc
  have hd' : 2*(c : ℚ) ≤ p+1 := by exact_mod_cast hdbl
  have heq : 1+1/(c : ℚ) = (c+1)/c := by field_simp
  unfold cap
  rw [heq, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith : (0:ℚ) < c) (by linarith : (0:ℚ) < p-1)) (by linarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ (c:ℚ)+1) (by linarith : 0 ≤ (p:ℚ)+1-2*c)]

end Residual1539

namespace Residual1539

open Finset

theorem balance_impossible {Q : Finset ℕ} {b : ℕ} (hp : ∀ p ∈ Q, 0 < p)
    (hprod : ∏ p ∈ Q, (1 + 1 / (p : ℚ)) ≤ 3/2)
    (hE : (2 ^ (b+10) + 1) * (∏ p ∈ Q, (p+1)) =
       2 ^ b * 1539 * (∏ p ∈ Q, p)) : False := by
  have hratio : (∏ p ∈ Q, (1+1/(p:ℚ))) =
      (∏ p ∈ Q, ((p:ℚ)+1)) / ∏ p ∈ Q, (p:ℚ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hpos : (0:ℚ) < p := by exact_mod_cast hp p h
    field_simp
  rw [hratio, div_le_iff₀ (Finset.prod_pos fun p h => by exact_mod_cast hp p h)] at hprod
  have hE' : ((2:ℚ)^(b+10)+1) * (∏ p ∈ Q, ((p:ℚ)+1)) =
      2^b * 1539 * (∏ p ∈ Q, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) hE
  have hpos : 0 < ∏ p ∈ Q, (p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
  have hb : (1:ℚ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have h1 : ((2:ℚ)^(b+10)+1) ≤ 1025*2^b := by rw [pow_add]; norm_num; linarith
  have hf : (0:ℚ) ≤ ∏ p ∈ Q, ((p:ℚ)+1) := Finset.prod_nonneg fun _ _ => by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hf
  have h3 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 1025*(2:ℚ)^b by positivity)
  have h4 := mul_pos (show 0 < (2:ℚ)^b by positivity) hpos
  linarith
end Residual1539

namespace FactorBalance

theorem nineteen_dvd {a : ℕ} (ho : Odd a) (hv : a.factorization 3 = 2) :
    19 ∣ 2 ^ a + 1 := by
  have ha : a ≠ 0 := by rintro rfl; simp at hv
  have h9 : 9 ∣ a := (Nat.prime_three.pow_dvd_iff_le_factorization ha).mpr (le_of_eq hv.symm)
  obtain ⟨t, rfl⟩ := h9
  have ht : Odd t := (Nat.odd_mul.mp ho).2
  have h₀ : 19 ∣ 2 ^ 9 + 1 := by decide
  rw [pow_mul]
  exact h₀.trans (by simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2^9) 1)

theorem balance {a b : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (c : ℕ) (hc : c.Prime) (hc5 : 5 ≤ c)
    (hE : (2 ^ a + 1) * (∏ p ∈ Q, (p+1)) = 2 ^ b * 1539 * (∏ p ∈ Q, p)) :
    (2 ^ a + 1).factorization c + (∑ p ∈ Q, (p+1).factorization c) =
      (if c = 19 then 1 else 0) + (if c ∈ Q then 1 else 0) := by
  classical
  have hpQ : 0 < ∏ p ∈ Q, p := Finset.prod_pos (fun p hp ↦ (hQ p hp).pos)
  have hsQ : 0 < ∏ p ∈ Q, (p+1) := Finset.prod_pos (fun p _ ↦ Nat.succ_pos p)
  have h2 : ((2:ℕ)^b).factorization c = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_pow h)
    omega
  have h1539 : (1539 : ℕ).factorization c = if c = 19 then 1 else 0 := by
    by_cases hc19 : c = 19
    · subst c
      rw [show (1539 : ℕ) = 81 * 19 by decide, Nat.factorization_mul (by decide) (by decide)]
      simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 19 ∣ 81),
        Nat.Prime.factorization_self (by decide : Nat.Prime 19), zero_add, if_true]
    · simp only [if_neg hc19]
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [show (1539 : ℕ) = 3^4 * 19 by decide]
      intro h
      rcases hc.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 3) (hc.dvd_of_dvd_pow h)
        omega
      · exact hc19 ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp h)
  have hprod : (∏ p ∈ Q, p).factorization c = if c ∈ Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp ↦ (hQ p hp).ne_zero)]
    calc (∑ p ∈ Q, p.factorization c) = ∑ p ∈ Q, (if p = c then 1 else 0) := by
           apply Finset.sum_congr rfl
           intro p hp
           rw [(hQ p hp).factorization, Finsupp.single_apply]
         _ = _ := by simp
  have he := congrArg (fun n : ℕ ↦ n.factorization c) hE
  change ((2 ^ a + 1) * (∏ p ∈ Q, (p+1))).factorization c =
    (2 ^ b * 1539 * (∏ p ∈ Q, p)).factorization c at he
  rw [Nat.factorization_mul (a := 2^a + 1) (by positivity) hsQ.ne',
      Nat.factorization_mul (a := 2^b * 1539) (by positivity) hpQ.ne',
      Nat.factorization_mul (a := 2^b) (b := 1539) (by positivity) (by decide)] at he
  simpa only [Finsupp.add_apply, h2, h1539, hprod, zero_add,
    Nat.factorization_prod_apply (g := fun p : ℕ ↦ p+1) (fun p _ ↦ Nat.succ_ne_zero p)] using he

theorem children {a b : ℕ} {Q : Finset ℕ}
    (ho : Odd a) (hv : a.factorization 3 = 2)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 19)
    (hE : (2 ^ a + 1) * (∏ p ∈ Q, (p+1)) = 2 ^ b * 1539 * (∏ p ∈ Q, p)) :
    (19 ∣ 2^a + 1) ∧ (∀ q ∈ Q, ¬ 19 ∣ q+1) ∧
      ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
        c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q := by
  classical
  have h19 := nineteen_dvd ho hv
  have hno : 19 ∉ Q := fun h ↦ (hQ 19 h).2 rfl
  have hprime : Nat.Prime 19 := by decide
  have h19pos : 0 < (2^a+1).factorization 19 := hprime.factorization_pos_of_dvd (Nat.succ_ne_zero _) h19
  have zero19 : (∑ p ∈ Q, (p+1).factorization 19) = 0 := by
    have hb := balance (fun p hp ↦ (hQ p hp).1) 19 hprime (by decide) hE
    simp [hno] at hb
    omega
  have forbid (q : ℕ) (hq : q ∈ Q) : ¬ 19 ∣ q+1 := by
    intro hd
    have hp : 0 < (q+1).factorization 19 := hprime.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
    have hle : (q+1).factorization 19 ≤ ∑ p ∈ Q, (p+1).factorization 19 :=
      Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization 19)) hq
    omega
  refine ⟨h19, forbid, ?_⟩
  intro c hc hc5 q hq hd
  have hc19 : c ≠ 19 := fun h ↦ forbid q hq (h ▸ hd)
  have hb := balance (fun p hp ↦ (hQ p hp).1) c hc hc5 hE
  simp only [if_neg hc19, zero_add] at hb
  have hpos : 0 < (q+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
  have hle : (q+1).factorization c ≤ ∑ p ∈ Q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) hq
  have hmem : c ∈ Q := by
    by_contra h
    rw [if_neg h] at hb
    omega
  rw [if_pos hmem] at hb
  refine ⟨hmem, ?_⟩
  intro r hr hrd
  by_contra hne
  have hrpos : 0 < (r+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero r) hrd
  have hrle : (r+1).factorization c ≤ ∑ p ∈ Q.erase q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) (Finset.mem_erase.mpr ⟨hne,hr⟩)
  have hsplit := Finset.sum_erase_add Q (fun p : ℕ ↦ (p+1).factorization c) hq
  omega

end FactorBalance

namespace ExceptionalLeaf

theorem unique_three {Q : Finset ℕ}
    (hv : (∑ p ∈ Q, (p+1).factorization 3) = 1) :
    ∃! q : ℕ, q ∈ Q ∧ 3 ∣ q+1 := by
  classical
  have hpos : ∃ p ∈ Q, 0 < (p+1).factorization 3 := by
    by_contra! hz
    have z : (∑ p ∈ Q, (p+1).factorization 3) = 0 :=
      Finset.sum_eq_zero (fun p hp ↦ Nat.eq_zero_of_le_zero (hz p hp))
    omega
  obtain ⟨q,hq,hqpos⟩ := hpos
  have hqd : 3 ∣ q+1 := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  refine ⟨q,⟨hq,hqd⟩,?_⟩
  rintro p ⟨hp,hpd⟩
  by_contra hne
  have hppos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) hpd
  have Herase := Finset.sum_erase_add Q (fun x : ℕ ↦ (x+1).factorization 3) hq
  have Hle : (p+1).factorization 3 ≤ ∑ x ∈ Q.erase q, (x+1).factorization 3 :=
    Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne,hp⟩)
  have heq : (∑ x ∈ Q.erase q, (x+1).factorization 3) + (q+1).factorization 3 = 1 :=
    Herase.trans hv
  have hlow : 1 + 1 ≤ (∑ x ∈ Q.erase q, (x+1).factorization 3) + (q+1).factorization 3 :=
    Nat.add_le_add (Nat.le_trans hppos Hle) hqpos
  rw [heq] at hlow
  omega

theorem classify {Q : Finset ℕ} {q : ℕ} (hq : q ∈ Q)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) = 1)
    (hprimes : ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3)
    (hnon : ¬ ∃ j : ℕ, q+1 = 2^j) :
    q+1 = 3 * 2^((q+1).factorization 2) := by
  have hle : (q+1).factorization 3 ≤ 1 := by
    exact (Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3)
      (fun _ _ ↦ Nat.zero_le _) hq).trans_eq hv
  have hz (r : ℕ) (h2 : r ≠ 2) (h3 : r ≠ 3) : (q+1).factorization r = 0 := by
    by_cases hp : r.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ (hprimes r hp hd).elim h2 h3)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp
  have hs : (q+1).factorization 3 = 1 := by
    by_contra hne
    have h0 : (q+1).factorization 3 = 0 := by omega
    apply hnon
    refine ⟨(q+1).factorization 2, Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (pow_ne_zero _ (by decide : 2 ≠ 0)) ?_⟩
    intro r
    rw [Nat.prime_two.factorization_pow]
    by_cases hr : r=2
    · subst r; simp
    · by_cases h3 : r=3
      · subst r; simpa using h0
      · simpa [hr,Ne.symm hr] using hz r hr h3
  apply Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (by positivity)
  intro r
  rw [Nat.factorization_mul (by decide : 3 ≠ 0) (pow_ne_zero _ (by decide : 2 ≠ 0)),
    Nat.prime_three.factorization,Nat.prime_two.factorization_pow,Finsupp.add_apply]
  by_cases h2 : r=2
  · subst r; simp
  by_cases h3 : r=3
  · subst r; simpa using hs
  simpa [h2,h3,Ne.symm h2,Ne.symm h3] using hz r h2 h3

theorem eleven_or_large {q j : ℕ} (h2 : q ≠ 2) (h5 : q ≠ 5) (h23 : q ≠ 23)
    (h : q+1 = 3*2^j) : q = 11 ∨ 47 ≤ q := by
  by_cases hj : 4 ≤ j
  · have hl : 2^4 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    omega
  · interval_cases j <;> norm_num at h <;> omega

end ExceptionalLeaf

namespace ExceptionalLeaf
open Residual1539

theorem leaf_product {Q E : Finset ℕ} (hsub : E ⊆ Q)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) = 1)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,19,23,137,547} : Finset ℕ))
    (hfac : ∀ q ∈ E, ∀ c : ℕ, c.Prime → c ∣ q+1 → c = 2 ∨ c = 3)
    (hnon : ∀ q ∈ E, ¬ ∃ j : ℕ, q+1 = 2^j) :
    (∏ q ∈ E, weight q) ≤ max (weight 11) (48/46 : ℚ) := by
  classical
  obtain ⟨p,hp,hu⟩ := unique_three hv
  have heq (q : ℕ) (hq : q ∈ E) : q = p := by
    have h := classify (hsub hq) hv (hfac q hq) (hnon q hq)
    exact hu _ ⟨hsub hq,⟨_,h⟩⟩
  by_cases h : E.Nonempty
  · obtain ⟨q,hq⟩ := h
    have hsingle : E = {q} := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_singleton.mpr ((heq x hx).trans (heq q hq).symm)
      · rintro hx
        exact (Finset.mem_singleton.mp hx) ▸ hq
    rw [hsingle,Finset.prod_singleton]
    have hq' := (hQ q (hsub hq)).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hq'
    rcases eleven_or_large hq'.1 hq'.2.2.1 hq'.2.2.2.2.1
      (classify (hsub hq) hv (hfac q hq) (hnon q hq)) with h11 | h47
    · rw [h11]; exact le_max_left _ _
    · apply le_trans ((wt_upper _).trans (cap_antitone (j := 47) (by decide) h47))
      apply le_trans _ (le_max_right _ _)
      norm_num [cap]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty]
    exact le_trans (by norm_num : (1:ℚ) ≤ 48/46) (le_max_right _ _)

end ExceptionalLeaf

namespace Residual1539

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem residual_paths (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 5, 19, 23, 137, 547} : Finset ℕ))
    (hv : (∑ p ∈ Q, (p + 1).factorization 3) = 1)
    (hchildren : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q) :
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤
      (weight 7 * weight 31 * weight 127 * (2048 / 2047)) *
        max (weight 11) (48 / 46 : ℚ) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have large {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (h3 : c ≠ 3) : 5 ≤ c := by
    have := hc.two_le
    rcases hc.eq_two_or_odd with he | ho
    · contradiction
    · omega
  have h2 {p} (hp : p ∈ Q) : p ≠ 2 := by
    rintro rfl
    exact (hQ 2 hp).2 (by simp)
  have h3 {p} (hp : p ∈ Q) : p ≠ 3 := by
    rintro rfl
    exact (hQ 3 hp).2 (by simp)
  have hbig {p} (hp : p ∈ Q) : 5 ≤ p := large (hQ _ hp).1 (h2 hp) (h3 hp)
  have hchild {p} (hp : p ∈ Q) (hg1 : g p ≠ 1) :
      g p ∈ Q ∧ ∀ r ∈ Q, g p ∣ r+1 → r = p := by
    obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hg1
    apply hchildren (g p) hc (large hc hc2 (by simpa only [Finset.mem_singleton] using hc3)) p hp (hg p).1
  have hdbl {p} (hp : p ∈ Q) (hc : g p ∈ Q) : 2*g p ≤ p+1 :=
    two_mul_le (hQ _ hc).1 (h2 hc) (hQ p hp).1 (h2 hp) (hg p).1
  let L := Q.filter (fun q ↦ g q ∉ Q)
  have hL : L ⊆ Q := Finset.filter_subset _ _
  have pos {p} (hp : p ∈ Q) : 0 < weight p := by
    have hx := wt_lower (hbig hp)
    have hn : (0 : ℚ) ≤ 1 / (p : ℚ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  have hpath : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, weight q := by
    apply path_bound g weight Q.card Q rfl (fun p hp ↦ (hQ p hp).1.pos)
    · intro p hp hc
      have := hdbl hp hc
      have := hbig hc
      omega
    · intro p hp p' hp' hc heq
      have hn := (hQ _ hc).1.ne_one
      exact ((hchild hp hn).2 p' hp' (heq ▸ (hg p').1)).symm
    · exact fun p hp ↦ wt_lower (hbig hp)
    · exact fun p hp hc ↦ step (hbig hc) (hQ p hp).1 (hg p).1 (hdbl hp hc)
  have hfac {q} (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (hd : c ∣ q+1) :
      c = 2 ∨ c = 3 := by
    by_cases htwo : c = 2
    · exact Or.inl htwo
    · right
      have hone : g q = 1 := by
        by_contra hn
        exact (Finset.mem_filter.mp hq).2 (hchild (hL hq) hn).1
      simpa only [Finset.mem_singleton] using (hg q).2.1 hone c hc htwo hd
  let M := L.filter (fun q ↦ ∃ j : ℕ, q+1 = 2^j)
  let E := L.filter (fun q ↦ ¬ ∃ j : ℕ, q+1 = 2^j)
  have hmL : M ⊆ L := Finset.filter_subset _ _
  have heL : E ⊆ L := Finset.filter_subset _ _
  have hM := mersenne_bound weight M (fun q hq ↦ (hQ q (hL (hmL hq))).1)
    (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    (fun q hq ↦ ⟨pos (hL (hmL hq)), wt_upper q⟩)
    (by norm_num [weight])
  have hE := ExceptionalLeaf.leaf_product (heL.trans hL) hv hQ
    (fun q hq ↦ hfac (heL hq)) (fun q hq ↦ (Finset.mem_filter.mp hq).2)
  have hsplit : (∏ q ∈ M, weight q) * (∏ q ∈ E, weight q) = ∏ q ∈ L, weight q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q ↦ ∃ j : ℕ, q+1 = 2^j) weight
  rw [show weight 3 = 1 by norm_num [weight], one_mul] at hM
  apply hpath.trans
  rw [← hsplit]
  exact mul_le_mul hM hE (Finset.prod_nonneg (fun q hq ↦ (pos (hL (heL hq))).le))
    (by norm_num [weight])
end Residual1539

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro Q hQ b ho ha hsum hE
  have hQ' : ∀ p ∈ Q, p.Prime ∧ p ≠ 19 := by
    intro p hp
    exact ⟨(hQ p hp).1, fun h => (hQ p hp).2 (by simp [h])⟩
  obtain ⟨_,_,hchildren⟩ := FactorBalance.children ho ha hQ' hE
  have hprod := Residual1539.residual_paths Q hQ hsum hchildren
  have hbound : (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ 3/2 := hprod.trans (by norm_num [Residual1539.weight])
  exact False.elim (Residual1539.balance_impossible (fun p hp => (hQ p hp).1.pos) hbound hE)

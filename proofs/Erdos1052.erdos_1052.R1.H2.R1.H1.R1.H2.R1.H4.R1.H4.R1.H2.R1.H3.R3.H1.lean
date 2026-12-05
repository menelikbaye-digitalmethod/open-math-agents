import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3
import Mathlib
/-! Six-prime abundance contradiction. Uses the structural reduction of @Tomabana
and the balance and leaf-weight lemmas of the merged ancestor reductions. -/
namespace Hard257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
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


theorem lower_kill {m e z : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h2 : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : False := by
  have hb := balance_q hP (pow_pos hz.pos e) E
  have hle : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hS (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have ht : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
  have hzq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hK : (1 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := by
    rw [le_div_iff₀ hzq, Nat.cast_add, Nat.cast_one]
    linarith
  have hP2 : (2 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := h2.trans hle
  have h3 : (1 + 1 / (2 : ℚ) ^ m) * 1 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have h4 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * 2 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    mul_le_mul_of_nonneg_left hP2 (by positivity)
  linarith


theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hw


theorem kk_le {z e a b : ℕ} (ha : 1 ≤ a) (hz : a ≤ z) (he : b ≤ e) :
    (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ ((1 + a ^ b : ℕ) : ℚ) / ((a ^ b : ℕ) : ℚ) := by
  have hab : a ^ b ≤ z ^ e :=
    (Nat.pow_le_pow_left hz b).trans (Nat.pow_le_pow_right (by omega) he)
  have ha0 : 0 < a ^ b := pow_pos (by omega) b
  have hab' : ((a ^ b : ℕ) : ℚ) ≤ ((z ^ e : ℕ) : ℚ) := by exact_mod_cast hab
  have ha0' : (0 : ℚ) < ((a ^ b : ℕ) : ℚ) := by exact_mod_cast ha0
  rw [div_le_div_iff₀ (lt_of_lt_of_le ha0' hab') ha0', Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def A (p : ℕ) : ℚ := 1+1/(p:ℚ)
def S : Finset ℕ := {3,5,7,13,79,631}
abbrev OK (q : ℕ) : Prop := q.Prime ∧ 2 < q ∧ q ≤ 744 ∧ q ∉ S ∧ q ≠ 257
def HL (c p : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({257} : Finset ℕ) → q ∣ p+1 → c ≤ q
lemma hSprod : (∏ p ∈ S, A p) = 16384/8203 := by decide +kernel
lemma multiplier_form {c p : ℕ} (hc2 : c%2=1) (hc3 : c%3=1) (hp2 : p%2=1)
    (hp3 : p%3=1) (hd : c ∣ p+1) : ∃ j, p+1=c*(6*j+2) := by
  obtain ⟨k,hk⟩ := hd
  have hm2 := congrArg (fun x : ℕ => x%2) hk
  change (p+1)%2=(c*k)%2 at hm2
  rw [Nat.mul_mod,hc2,one_mul,Nat.mod_mod] at hm2
  have hm3 := congrArg (fun x : ℕ => x%3) hk
  change (p+1)%3=(c*k)%3 at hm3
  rw [Nat.mul_mod,hc3,one_mul,Nat.mod_mod] at hm3
  have hform : k=6*(k/6)+2 := by
    clear hk
    omega
  exact ⟨k/6,hk.trans (congrArg (fun x => c*x) hform)⟩

lemma multiplier_bound {c p j N J : ℕ} (hj : p+1=c*(6*j+2)) (hlt : p<N)
    (hN : N < c*(6*J+2)) : j < J := by
  by_contra! hh
  have hmul := Nat.mul_le_mul_left c (show 6*J+2 ≤ 6*j+2 by omega)
  rw [←hj] at hmul
  omega

lemma hp2_of {p : ℕ} (hp : p.Prime) (hps : 745 ≤ p) : p%2=1 :=
  Nat.odd_iff.mp (hp.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 745) hps)))

set_option maxHeartbeats 2000000 in
lemma far13 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hpsmall : 745 ≤ p) (hd : 13 ∣ p+1)
    (hf : ∀ q : ℕ, OK q → ¬ q ∣ p+1)
    (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1) (h79 : ¬ 79 ∣ p+1)
    (hl : HL 13 p) :
    p = 1663 ∨ 4000 ≤ p := by
  by_contra! h
  obtain ⟨hne, hlt⟩ := h
  have hp2 : p%2=1 := hp2_of hp hpsmall
  obtain ⟨j,hj⟩ := multiplier_form (c:=13) (by decide) (by decide) hp2 hp3 hd
  have hjlt : j < 52 := multiplier_bound hj hlt (by decide)
  have hform : p = 13*(6*j+2)-1 := Nat.eq_sub_of_add_eq hj
  subst p
  interval_cases j
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · norm_num at hp
  · exact hf 17 (by decide) (by decide)
  · norm_num at hp
  · exact h5 (by decide)
  · exact hf 43 (by decide) (by decide)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact h5 (by decide)
  · norm_num at hp
  · norm_num at hp
  · exact hne (by decide)
  · exact hf 67 (by decide) (by decide)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact h79 (by decide)
  · exact hf 41 (by decide) (by decide)
  · norm_num at hp
  · exact hf 11 (by decide) (by decide)
  · norm_num at hp
  · norm_num at hp
  · exact hf 97 (by decide) (by decide)
  · norm_num at hp
  · exact hf 103 (by decide) (by decide)
  · norm_num at hp
  · exact hf 109 (by decide) (by decide)
  · norm_num at hp
  · norm_num at hp
  · exact hf 59 (by decide) (by decide)
  · norm_num at hp
  · norm_num at hp
  · exact hf 127 (by decide) (by decide)
  · norm_num at hp
  · exact h7 (by decide)
  · norm_num at hp
  · exact hf 139 (by decide) (by decide)
  · exact hf 71 (by decide) (by decide)
  · exact h5 (by decide)
  · exact hf 37 (by decide) (by decide)
  · norm_num at hp
  · omega
set_option maxHeartbeats 2000000 in
lemma far631 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hpsmall : 745 ≤ p) (hd : 631 ∣ p+1)
    (hf : ∀ q : ℕ, OK q → ¬ q ∣ p+1)
    (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1) (h79 : ¬ 79 ∣ p+1)
    (hl : HL 631 p) :
    100000 ≤ p := by
  by_contra! h
  have hlt := h
  have hp2 : p%2=1 := hp2_of hp hpsmall
  obtain ⟨j,hj⟩ := multiplier_form (c:=631) (by decide) (by decide) hp2 hp3 hd
  have hjlt : j < 27 := multiplier_bound hj hlt (by decide)
  have hform : p = 631*(6*j+2)-1 := Nat.eq_sub_of_add_eq hj
  subst p
  interval_cases j
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact h5 (by decide)
  · norm_num at hp
  · norm_num at hp
  · exact hf 19 (by decide) (by decide)
  · exact hf 11 (by decide) (by decide)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact h7 (by decide)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact h5 (by decide)
  · norm_num at hp
  · exact hf 19 (by decide) (by decide)
  · norm_num at hp
set_option maxHeartbeats 2000000 in
lemma far1663 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hpsmall : 745 ≤ p) (hd : 1663 ∣ p+1)
    (hf : ∀ q : ℕ, OK q → ¬ q ∣ p+1)
    (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1) (h79 : ¬ 79 ∣ p+1)
    (hl : HL 1663 p) :
    100000 ≤ p := by
  by_contra! h
  have hlt := h
  have hp2 : p%2=1 := hp2_of hp hpsmall
  obtain ⟨j,hj⟩ := multiplier_form (c:=1663) (by decide) (by decide) hp2 hp3 hd
  have hjlt : j < 11 := multiplier_bound hj hlt (by decide)
  have hform : p = 1663*(6*j+2)-1 := Nat.eq_sub_of_add_eq hj
  subst p
  interval_cases j
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have := hl 13 (by norm_num) (by decide) (by decide) (by decide); omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · omega
set_option maxHeartbeats 2000000 in
lemma far4111 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hpsmall : 745 ≤ p) (hd : 4111 ∣ p+1)
    (hf : ∀ q : ℕ, OK q → ¬ q ∣ p+1)
    (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1) (h79 : ¬ 79 ∣ p+1)
    (hl : HL 4111 p) :
    p = 8221 ∨ 32887 ≤ p := by
  by_contra! h
  obtain ⟨hne, hlt⟩ := h
  have hp2 : p%2=1 := hp2_of hp hpsmall
  obtain ⟨j,hj⟩ := multiplier_form (c:=4111) (by decide) (by decide) hp2 hp3 hd
  have hjlt : j < 2 := multiplier_bound hj hlt (by decide)
  have hform : p = 4111*(6*j+2)-1 := Nat.eq_sub_of_add_eq hj
  subst p
  interval_cases j
  · exact hne (by decide)
  · omega
set_option maxHeartbeats 2000000 in
lemma far8221 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hpsmall : 745 ≤ p) (hd : 8221 ∣ p+1)
    (hf : ∀ q : ℕ, OK q → ¬ q ∣ p+1)
    (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1) (h79 : ¬ 79 ∣ p+1)
    (hl : HL 8221 p) :
    200000 ≤ p := by
  by_contra! h
  have hlt := h
  have hp2 : p%2=1 := hp2_of hp hpsmall
  obtain ⟨j,hj⟩ := multiplier_form (c:=8221) (by decide) (by decide) hp2 hp3 hd
  have hjlt : j < 5 := multiplier_bound hj hlt (by decide)
  have hform : p = 8221*(6*j+2)-1 := Nat.eq_sub_of_add_eq hj
  subst p
  interval_cases j
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact h5 (by decide)
  · omega
set_option maxHeartbeats 2000000 in
lemma far8191 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hpsmall : 745 ≤ p) (hd : 8191 ∣ p+1)
    (hf : ∀ q : ℕ, OK q → ¬ q ∣ p+1)
    (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1) (h79 : ¬ 79 ∣ p+1)
    (hl : HL 8191 p) :
    p = 16381 ∨ 65527 ≤ p := by
  by_contra! h
  obtain ⟨hne, hlt⟩ := h
  have hp2 : p%2=1 := hp2_of hp hpsmall
  obtain ⟨j,hj⟩ := multiplier_form (c:=8191) (by decide) (by decide) hp2 hp3 hd
  have hjlt : j < 2 := multiplier_bound hj hlt (by decide)
  have hform : p = 8191*(6*j+2)-1 := Nat.eq_sub_of_add_eq hj
  subst p
  interval_cases j
  · exact hne (by decide)
  · omega
set_option maxHeartbeats 2000000 in
lemma far16381 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hpsmall : 745 ≤ p) (hd : 16381 ∣ p+1)
    (hf : ∀ q : ℕ, OK q → ¬ q ∣ p+1)
    (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1) (h79 : ¬ 79 ∣ p+1)
    (hl : HL 16381 p) :
    200000 ≤ p := by
  by_contra! h
  have hlt := h
  have hp2 : p%2=1 := hp2_of hp hpsmall
  obtain ⟨j,hj⟩ := multiplier_form (c:=16381) (by decide) (by decide) hp2 hp3 hd
  have hjlt : j < 3 := multiplier_bound hj hlt (by decide)
  have hform : p = 16381*(6*j+2)-1 := Nat.eq_sub_of_add_eq hj
  subst p
  interval_cases j
  · norm_num at hp
  · norm_num at hp
  · omega
set_option maxHeartbeats 2000000 in
lemma far16447 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hpsmall : 745 ≤ p) (hd : 16447 ∣ p+1)
    (hf : ∀ q : ℕ, OK q → ¬ q ∣ p+1)
    (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1) (h79 : ¬ 79 ∣ p+1)
    (hl : HL 16447 p) :
    200000 ≤ p := by
  by_contra! h
  have hlt := h
  have hp2 : p%2=1 := hp2_of hp hpsmall
  obtain ⟨j,hj⟩ := multiplier_form (c:=16447) (by decide) (by decide) hp2 hp3 hd
  have hjlt : j < 3 := multiplier_bound hj hlt (by decide)
  have hform : p = 16447*(6*j+2)-1 := Nat.eq_sub_of_add_eq hj
  subst p
  interval_cases j
  · norm_num at hp
  · norm_num at hp
  · omega

lemma fiber_special {u : ℕ} (hu : 3 ≤ u) (L T : Finset ℕ) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ B p)
    (hT : ∀ p ∈ T, 1 ≤ β p)
    (hf : ∀ p ∈ L, p ∉ T → ∃ k, 1 ≤ k ∧ p+1 = 2^k*u) :
    ∏ p ∈ L, β p ≤ (∏ p ∈ T, β p) * ((u:ℚ)/((u:ℚ)-2)) := by
  classical
  have hsmall : ∏ p ∈ L.filter (fun p => p ∈ T), β p ≤ ∏ p ∈ T, β p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => (hBd p (Finset.mem_filter.mp hp).1).1)
      (fun p hp _ => hT p hp)
  have hlarge : ∏ p ∈ L.filter (fun p => p ∉ T), β p ≤ ((u:ℚ)/((u:ℚ)-2)) := by
    refine (Finset.prod_le_prod (fun p hp => (hBd p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (hBd p (Finset.mem_filter.mp hp).1).2)).trans ?_
    exact fiber_bound hu _ (fun p hp => hf p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p ∈ T) β]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p hp => (hBd p (Finset.mem_filter.mp hp).1).1)
    (Finset.prod_nonneg fun p hp => (hT p hp).trans' (by norm_num))

lemma mersenne_fiber {p : ℕ} (hp : p.Prime) (h : ∃ k, p+1=2^k)
    (h31 : p ≠ 31) (h127 : p ≠ 127)
    (hT : p ∉ ({3,7,8191,131071,524287}:Finset ℕ)) :
    ∃ k, 1 ≤ k ∧ p+1=2^k*2^19 := by
  obtain ⟨k,hk⟩ := h
  have hlarge : 20 ≤ k := by
    by_contra! hlt
    interval_cases k
    · have hq : p = 0 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 1 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 3 := by norm_num at hk; omega
      subst p
      exact hT (by decide)
    · have hq : p = 7 := by norm_num at hk; omega
      subst p
      exact hT (by decide)
    · have hq : p = 15 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 31 := by norm_num at hk; omega
      subst p
      exact h31 rfl
    · have hq : p = 63 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 127 := by norm_num at hk; omega
      subst p
      exact h127 rfl
    · have hq : p = 255 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 511 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 1023 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 2047 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 4095 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 8191 := by norm_num at hk; omega
      subst p
      exact hT (by decide)
    · have hq : p = 16383 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 32767 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 65535 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 131071 := by norm_num at hk; omega
      subst p
      exact hT (by decide)
    · have hq : p = 262143 := by norm_num at hk; omega
      subst p
      norm_num at hp
    · have hq : p = 524287 := by norm_num at hk; omega
      subst p
      exact hT (by decide)
  refine ⟨k-19,by omega,?_⟩
  rw [←pow_add,show k-19+19=k by omega]
  exact hk

lemma z1_fiber {p : ℕ} (hp : p.Prime) (h : ∃ k, 1 ≤ k ∧ p+1=2^k*257)
    (hT : p ∉ ({4111,16447,263167}:Finset ℕ)) :
    ∃ k, 1 ≤ k ∧ p+1=2^k*(2^10*257) := by
  obtain ⟨k,hk,hEq⟩ := h
  have hlarge : 11 ≤ k := by
    by_contra! hlt
    interval_cases k
    · have hq : p = 513 := by norm_num at hEq; omega
      subst p
      norm_num at hp
    · have hq : p = 1027 := by norm_num at hEq; omega
      subst p
      norm_num at hp
    · have hq : p = 2055 := by norm_num at hEq; omega
      subst p
      norm_num at hp
    · have hq : p = 4111 := by norm_num at hEq; omega
      subst p
      exact hT (by decide)
    · have hq : p = 8223 := by norm_num at hEq; omega
      subst p
      norm_num at hp
    · have hq : p = 16447 := by norm_num at hEq; omega
      subst p
      exact hT (by decide)
    · have hq : p = 32895 := by norm_num at hEq; omega
      subst p
      norm_num at hp
    · have hq : p = 65791 := by norm_num at hEq; omega
      subst p
      norm_num at hp
    · have hq : p = 131583 := by norm_num at hEq; omega
      subst p
      norm_num at hp
    · have hq : p = 263167 := by norm_num at hEq; omega
      subst p
      exact hT (by decide)
  refine ⟨k-10,by omega,?_⟩
  rw [←mul_assoc,←pow_add,show k-10+10=k by omega]
  exact hEq

lemma z2_fiber {p : ℕ} (hp : p.Prime) (h : ∃ k, 1 ≤ k ∧ p+1=2^k*257^2) :
    ∃ k, 1 ≤ k ∧ p+1=2^k*(2^2*257^2) := by
  obtain ⟨k,hk,hEq⟩ := h
  have hlarge : 3 ≤ k := by
    by_contra! hlt
    interval_cases k
    · have hq : p = 132097 := by norm_num at hEq; omega
      subst p
      norm_num at hp
    · have hq : p = 264195 := by norm_num at hEq; omega
      subst p
      norm_num at hp
  refine ⟨k-2,by omega,?_⟩
  rw [←mul_assoc,←pow_add,show k-2+2=k by omega]
  exact hEq


def beta (p : ℕ) : ℚ :=
  if p = 3 then 121345213440/74772752265 else
  if p = 5 then 30336303360/24924250755 else
  if p = 7 then 18636986368/15133148667 else
  if p = 13 then 2329623296/2161878381 else
  if p = 31 then 1/1 else
  if p = 79 then 5056050560/4984850151 else
  if p = 127 then 1/1 else
  if p = 631 then 63200632/63099369 else
  if p = 1663 then 166401664/166298337 else
  if p = 4111 then 6761806608864/6759272403469 else
  if p = 8191 then 26840403001344/26835220023229 else
  if p = 8221 then 1644408222/1644191779 else
  if p = 16381 then 3276416382/3276183619 else
  if p = 16447 then 3289616448/3289383553 else
  B p

set_option maxHeartbeats 4000000 in
theorem contradiction {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 3 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) : False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257}:Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hp3 : 3 ∈ P := hS (by decide)
  have hp5 : 5 ∈ P := hS (by decide)
  have hp7 : 7 ∈ P := hS (by decide)
  have hp13 : 13 ∈ P := hS (by decide)
  have hp79 : 79 ∈ P := hS (by decide)
  have hp631 : 631 ∈ P := hS (by decide)
  have hsmall : ∀ p ∈ P, p ≤ 744 → p ∈ S := by
    intro p hp hle
    by_contra hn
    have hsub : insert p S ⊆ P := Finset.insert_subset_iff.mpr ⟨hp,hS⟩
    apply lower_kill hP hz E hsub
    rw [Finset.prod_insert hn]
    change 2 ≤ A p * (∏ q ∈ S, A q)
    rw [hSprod]
    have hp0 : (0:ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    have hleq : (p:ℚ) ≤ 744 := by exact_mod_cast hle
    have hdiv := one_div_le_one_div_of_le hp0 hleq
    unfold A
    linarith
  have h31P : 31 ∉ P := fun h => (by decide : 31 ∉ S) (hsmall 31 h (by decide))
  have h127P : 127 ∉ P := fun h => (by decide : 127 ∉ S) (hsmall 127 h (by decide))
  have huniq3 : ∀ p ∈ P, 3 ∣ p+1 → p=5 := fun p hp hd =>
    F3 3 (by norm_num) (by decide) (by decide) p hp 5 hp5 hd (by decide)
  have huniq5 : ∀ p ∈ P, 5 ∣ p+1 → p=79 := fun p hp hd =>
    F3 5 (by norm_num) (by decide) (by decide) p hp 79 hp79 hd (by decide)
  have huniq7 : ∀ p ∈ P, 7 ∣ p+1 → p=13 := fun p hp hd =>
    F3 7 (by norm_num) (by decide) (by decide) p hp 13 hp13 hd (by decide)
  have huniq79 : ∀ p ∈ P, 79 ∣ p+1 → p=631 := fun p hp hd =>
    F3 79 (by norm_num) (by decide) (by decide) p hp 631 hp631 hd (by decide)
  have hf : ∀ p ∈ P, ∀ q : ℕ, OK q → ¬ q ∣ p+1 := by
    rintro p hp q ⟨hq, hq2, hqle, hqS, hqz⟩ hqd
    exact hqS (hsmall q (F1 q hq (by omega) (by simpa using hqz) p hp hqd) hqle)
  have hlarge_parent : ∀ p ∈ P, ∀ c ∈ ({13,631,1663,4111,8221,8191,16381,16447}:Finset ℕ),
      c ∣ p+1 → 745 ≤ p := by
    intro p hp c hc hd
    by_contra! hlt
    have hmem := hsmall p hp (by omega)
    simp only [S, Finset.mem_insert,Finset.mem_singleton] at hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hd
  have hmod3 : ∀ p ∈ P, 745 ≤ p → p % 3 = 1 := by
    intro p hp hlarge
    have hnot : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hP p hp).1).mp hd
      omega
    have hnot' : ¬ 3 ∣ p+1 := fun hd => by have := huniq3 p hp hd; omega
    omega
  have hBd : ∀ p ∈ P, A p ≤ beta p ∧ beta p ≤ B p := by
    intro p hp
    by_cases h3 : p = 3
    · subst p; norm_num [A,B,beta]
    by_cases h5 : p = 5
    · subst p; norm_num [A,B,beta]
    by_cases h7 : p = 7
    · subst p; norm_num [A,B,beta]
    by_cases h13 : p = 13
    · subst p; norm_num [A,B,beta]
    by_cases h31 : p = 31
    · exact (h31P (h31 ▸ hp)).elim
    by_cases h79 : p = 79
    · subst p; norm_num [A,B,beta]
    by_cases h127 : p = 127
    · exact (h127P (h127 ▸ hp)).elim
    by_cases h631 : p = 631
    · subst p; norm_num [A,B,beta]
    by_cases h1663 : p = 1663
    · subst p; norm_num [A,B,beta]
    by_cases h4111 : p = 4111
    · subst p; norm_num [A,B,beta]
    by_cases h8191 : p = 8191
    · subst p; norm_num [A,B,beta]
    by_cases h8221 : p = 8221
    · subst p; norm_num [A,B,beta]
    by_cases h16381 : p = 16381
    · subst p; norm_num [A,B,beta]
    by_cases h16447 : p = 16447
    · subst p; norm_num [A,B,beta]
    simp only [beta,h3,h5,h7,h13,h31,h79,h127,h631,h1663,h4111,h8191,h8221,h16381,h16447,↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({257}:Finset ℕ) → q ∣ p+1 → c ≤ q) →
      beta c ≠ B c → A c * beta p ≤ beta c := by
    intro p hp c hc hd hl hne
    by_cases hc3 : c = 3
    · subst c
      have := huniq3 p hp hd
      subst p
      norm_num [A,beta]
    by_cases hc5 : c = 5
    · subst c
      have := huniq5 p hp hd
      subst p
      norm_num [A,beta]
    by_cases hc7 : c = 7
    · subst c
      have := huniq7 p hp hd
      subst p
      norm_num [A,beta]
    by_cases hc79 : c = 79
    · subst c
      have := huniq79 p hp hd
      subst p
      norm_num [A,beta]
    by_cases hc13 : c = 13
    · subst c
      have hlarge := hlarge_parent p hp 13 (by decide) hd
      have hn5 : ¬ 5 ∣ p+1 := fun h => by have := huniq5 p hp h; omega
      have hn7 : ¬ 7 ∣ p+1 := fun h => by have := huniq7 p hp h; omega
      have hn79 : ¬ 79 ∣ p+1 := fun h => by have := huniq79 p hp h; omega
      have hfar := far13 (hP p hp).1 (hmod3 p hp hlarge) hlarge hd (hf p hp) hn5 hn7 hn79 hl
      rcases hfar with rfl|hfar
      · norm_num [A,beta]
      · exact far_step (c:=13) (N:=4000) (by decide) hfar (hBd p hp).2 (by norm_num [beta])
    by_cases hc631 : c = 631
    · subst c
      have hlarge := hlarge_parent p hp 631 (by decide) hd
      have hn5 : ¬ 5 ∣ p+1 := fun h => by have := huniq5 p hp h; omega
      have hn7 : ¬ 7 ∣ p+1 := fun h => by have := huniq7 p hp h; omega
      have hn79 : ¬ 79 ∣ p+1 := fun h => by have := huniq79 p hp h; omega
      have hfar := far631 (hP p hp).1 (hmod3 p hp hlarge) hlarge hd (hf p hp) hn5 hn7 hn79 hl
      exact far_step (c:=631) (N:=100000) (by decide) hfar (hBd p hp).2 (by norm_num [beta])
    by_cases hc1663 : c = 1663
    · subst c
      have hlarge := hlarge_parent p hp 1663 (by decide) hd
      have hn5 : ¬ 5 ∣ p+1 := fun h => by have := huniq5 p hp h; omega
      have hn7 : ¬ 7 ∣ p+1 := fun h => by have := huniq7 p hp h; omega
      have hn79 : ¬ 79 ∣ p+1 := fun h => by have := huniq79 p hp h; omega
      have hfar := far1663 (hP p hp).1 (hmod3 p hp hlarge) hlarge hd (hf p hp) hn5 hn7 hn79 hl
      exact far_step (c:=1663) (N:=100000) (by decide) hfar (hBd p hp).2 (by norm_num [beta])
    by_cases hc4111 : c = 4111
    · subst c
      have hlarge := hlarge_parent p hp 4111 (by decide) hd
      have hn5 : ¬ 5 ∣ p+1 := fun h => by have := huniq5 p hp h; omega
      have hn7 : ¬ 7 ∣ p+1 := fun h => by have := huniq7 p hp h; omega
      have hn79 : ¬ 79 ∣ p+1 := fun h => by have := huniq79 p hp h; omega
      have hfar := far4111 (hP p hp).1 (hmod3 p hp hlarge) hlarge hd (hf p hp) hn5 hn7 hn79 hl
      rcases hfar with rfl|hfar
      · norm_num [A,beta]
      · exact far_step (c:=4111) (N:=32887) (by decide) hfar (hBd p hp).2 (by norm_num [beta])
    by_cases hc8221 : c = 8221
    · subst c
      have hlarge := hlarge_parent p hp 8221 (by decide) hd
      have hn5 : ¬ 5 ∣ p+1 := fun h => by have := huniq5 p hp h; omega
      have hn7 : ¬ 7 ∣ p+1 := fun h => by have := huniq7 p hp h; omega
      have hn79 : ¬ 79 ∣ p+1 := fun h => by have := huniq79 p hp h; omega
      have hfar := far8221 (hP p hp).1 (hmod3 p hp hlarge) hlarge hd (hf p hp) hn5 hn7 hn79 hl
      exact far_step (c:=8221) (N:=200000) (by decide) hfar (hBd p hp).2 (by norm_num [beta])
    by_cases hc8191 : c = 8191
    · subst c
      have hlarge := hlarge_parent p hp 8191 (by decide) hd
      have hn5 : ¬ 5 ∣ p+1 := fun h => by have := huniq5 p hp h; omega
      have hn7 : ¬ 7 ∣ p+1 := fun h => by have := huniq7 p hp h; omega
      have hn79 : ¬ 79 ∣ p+1 := fun h => by have := huniq79 p hp h; omega
      have hfar := far8191 (hP p hp).1 (hmod3 p hp hlarge) hlarge hd (hf p hp) hn5 hn7 hn79 hl
      rcases hfar with rfl|hfar
      · norm_num [A,beta]
      · exact far_step (c:=8191) (N:=65527) (by decide) hfar (hBd p hp).2 (by norm_num [beta])
    by_cases hc16381 : c = 16381
    · subst c
      have hlarge := hlarge_parent p hp 16381 (by decide) hd
      have hn5 : ¬ 5 ∣ p+1 := fun h => by have := huniq5 p hp h; omega
      have hn7 : ¬ 7 ∣ p+1 := fun h => by have := huniq7 p hp h; omega
      have hn79 : ¬ 79 ∣ p+1 := fun h => by have := huniq79 p hp h; omega
      have hfar := far16381 (hP p hp).1 (hmod3 p hp hlarge) hlarge hd (hf p hp) hn5 hn7 hn79 hl
      exact far_step (c:=16381) (N:=200000) (by decide) hfar (hBd p hp).2 (by norm_num [beta])
    by_cases hc16447 : c = 16447
    · subst c
      have hlarge := hlarge_parent p hp 16447 (by decide) hd
      have hn5 : ¬ 5 ∣ p+1 := fun h => by have := huniq5 p hp h; omega
      have hn7 : ¬ 7 ∣ p+1 := fun h => by have := huniq7 p hp h; omega
      have hn79 : ¬ 79 ∣ p+1 := fun h => by have := huniq79 p hp h; omega
      have hfar := far16447 (hP p hp).1 (hmod3 p hp hlarge) hlarge hd (hf p hp) hn5 hn7 hn79 hl
      exact far_step (c:=16447) (N:=200000) (by decide) hfar (hBd p hp).2 (by norm_num [beta])
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
    exact (hne (by simp only [beta,hc3,hc5,hc7,hc13,hc31,hc79,hc127,hc631,hc1663,hc4111,hc8191,hc8221,hc16381,hc16447,↓reduceIte])).elim
  obtain ⟨L,hLP,hL,hmain⟩ := master_gen hP hK (by positivity) E beta
    (fun p hp => hBd p hp) h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c=257 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hL x hx c hc h2 hd)
  have hb : ∀ x ∈ L, 0 ≤ beta x ∧ beta x ≤ B x := fun x hx =>
    ⟨(show 0 ≤ A x by unfold A; positivity).trans (hBd x (hLP hx)).1,(hBd x (hLP hx)).2⟩
  let M := L.filter (fun x => ¬ 257 ∣ x+1)
  let Z := L.filter (fun x => 257 ∣ x+1)
  have hmembM : M ⊆ L := Finset.filter_subset _ _
  have hmembZ : Z ⊆ L := Finset.filter_subset _ _
  have hM := fiber_special (u:=2^19) (by norm_num) M ({3,7,8191,131071,524287}:Finset ℕ) beta
    (fun p hp => hb p (hmembM hp)) (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [beta,B])
    (fun p hp ht => by
      have hpm := Finset.mem_filter.mp hp
      exact mersenne_fiber (hP p (hLP hpm.1)).1
        (two_pow_of_no_odd_prime (fun c hc h2 hd => hpm.2 (hleaf p hpm.1 c hc h2 hd ▸ hd)))
        (fun h => h31P (h ▸ hLP hpm.1)) (fun h => h127P (h ▸ hLP hpm.1)) ht)
  have hform : ∀ p ∈ Z, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ p+1=2^k*257^j := by
    intro p hp
    obtain ⟨hpL,hpz⟩ := Finset.mem_filter.mp hp
    obtain ⟨k,j,hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=257) (by omega) (hleaf p hpL)
    refine ⟨k,j,?_,?_,hkj⟩
    · by_contra! hk
      have hk0 : k=0 := by omega
      rw [hk0,pow_zero,one_mul] at hkj
      have hodd := (hP p (hLP hpL)).1.odd_of_ne_two (hP p (hLP hpL)).2
      have hzo : Odd (257^j) := Odd.pow (by decide : Odd 257)
      rcases hodd with ⟨u,hu⟩
      rcases hzo with ⟨v,hv⟩
      omega
    · by_contra! hj
      have hj0 : j=0 := by omega
      rw [hj0,pow_zero,mul_one] at hkj
      rw [hkj] at hpz
      have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hpz)
      omega
  choose! K J hKJ using hform
  let Z1 := Z.filter (fun x => J x=1)
  let Zrest := Z.filter (fun x => J x≠1)
  let Z2 := Zrest.filter (fun x => J x=2)
  let Z3 := Zrest.filter (fun x => J x≠2)
  have hZ1sub : Z1 ⊆ Z := Finset.filter_subset _ _
  have hZ2sub : Z2 ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hZ3sub : Z3 ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hZ1 := fiber_special (u:=2^10*257) (by norm_num) Z1 ({4111,16447,263167}:Finset ℕ) beta
    (fun p hp => hb p (hmembZ (hZ1sub hp))) (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> norm_num [beta,B])
    (fun p hp ht => by
      have hkj := hKJ p (hZ1sub hp)
      have hj := (Finset.mem_filter.mp hp).2
      exact z1_fiber (hP p (hLP (hmembZ (hZ1sub hp)))).1
        ⟨K p,hkj.1,by rw [hkj.2.2,hj,pow_one]⟩ ht)
  have hZ2 : (∏ p ∈ Z2,beta p) ≤ ((2^2*257^2:ℚ)/((2^2*257^2:ℚ)-2)) := by
    refine (Finset.prod_le_prod (fun p hp => (hb p (hmembZ (hZ2sub hp))).1)
      (fun p hp => (hb p (hmembZ (hZ2sub hp))).2)).trans ?_
    have h := fiber_bound (u:=2^2*257^2) (by norm_num) Z2 (fun p hp => by
      have hkj := hKJ p (hZ2sub hp)
      have hj := (Finset.mem_filter.mp hp).2
      exact z2_fiber (hP p (hLP (hmembZ (hZ2sub hp)))).1
        ⟨K p,hkj.1,by rw [hkj.2.2,hj]⟩)
    norm_num [B] at h ⊢
    exact h
  have hZ3 : (∏ p ∈ Z3,beta p) ≤ (257^3:ℚ)/(257^3-3) := by
    refine (Finset.prod_le_prod (fun p hp => (hb p (hmembZ (hZ3sub hp))).1)
      (fun p hp => (hb p (hmembZ (hZ3sub hp))).2)).trans ?_
    exact zleaf_bound (z:=257) (by norm_num) 3 (by norm_num) Z3 (fun p hp => by
      have hkj := hKJ p (hZ3sub hp)
      have hn2 := (Finset.mem_filter.mp hp).2
      have hn1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact ⟨K p,J p,hkj.1,by omega,hkj.2.2⟩)
  have hLsplit : (∏ p ∈ L,beta p) = (∏ p ∈ M,beta p)*(∏ p ∈ Z,beta p) := by
    dsimp [M,Z]
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => 257 ∣ p+1) beta, mul_comm]
  have hZsplit : (∏ p ∈ Z,beta p) = (∏ p ∈ Z1,beta p)*((∏ p ∈ Z2,beta p)*(∏ p ∈ Z3,beta p)) := by
    dsimp [Z1,Z2,Z3,Zrest]
    rw [Finset.prod_filter_mul_prod_filter_not (Z.filter (fun p => J p ≠ 1)) (fun p => J p=2) beta]
    exact (Finset.prod_filter_mul_prod_filter_not Z (fun p => J p=1) beta).symm
  rw [hLsplit,hZsplit] at hmain
  have hM0 : 0 ≤ ∏ p ∈ M,beta p := Finset.prod_nonneg fun p hp => (hb p (hmembM hp)).1
  have hZ10 : 0 ≤ ∏ p ∈ Z1,beta p := Finset.prod_nonneg fun p hp => (hb p (hmembZ (hZ1sub hp))).1
  have hZ20 : 0 ≤ ∏ p ∈ Z2,beta p := Finset.prod_nonneg fun p hp => (hb p (hmembZ (hZ2sub hp))).1
  have hZ30 : 0 ≤ ∏ p ∈ Z3,beta p := Finset.prod_nonneg fun p hp => (hb p (hmembZ (hZ3sub hp))).1
  have hM' : (∏ p ∈ M,beta p) ≤ (beta 3 * beta 7 * beta 8191 * beta 131071 * beta 524287) * (2^19:ℚ)/(2^19-2) := by
    norm_num [beta,B,Finset.prod_insert,Finset.prod_singleton] at hM ⊢
    exact hM
  have hZ1' : (∏ p ∈ Z1,beta p) ≤ (beta 4111 * beta 16447 * beta 263167) * (2^10*257:ℚ)/(2^10*257-2) := by
    norm_num [beta,B,Finset.prod_insert,Finset.prod_singleton] at hZ1 ⊢
    exact hZ1
  have htot := mul_le_mul hM' (mul_le_mul hZ1' (mul_le_mul hZ2 hZ3 hZ30 (by norm_num))
    (mul_nonneg hZ20 hZ30) (by norm_num [beta,B]))
    (mul_nonneg hZ10 (mul_nonneg hZ20 hZ30)) (by norm_num [beta,B])
  have hpow : (1:ℚ) + 1/2^m ≤ 1+1/2^24 := by
    have h := one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^24)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hm)
    linarith
  have hkk := kk_le (z:=257) (a:=257) (e:=e) (b:=3) (by norm_num) (by norm_num) he
  have hfront := mul_le_mul hpow hkk (by positivity) (by positivity)
  have hfinal := hmain.trans (mul_le_mul hfront htot
    (mul_nonneg hM0 (mul_nonneg hZ10 (mul_nonneg hZ20 hZ30))) (by positivity))
  norm_num [beta,B] at hfinal
end Hard257


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3.H1 := by
  refine ⟨23, ?_⟩
  intro n hn hS he32 ha16 ha24 h3 h5 h7 h13 h79 h631
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hz : Nat.Prime 257 := by norm_num
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 257).mpr rfl).2.2
  have he3 : 3 ≤ n.factorization 257 := by
    clear * - he2 he32
    omega
  have hdvd_mem : ∀ p, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n →
      p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) := fun p hp h2 h257 hd =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
      Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using h257⟩
  exfalso
  apply Hard257.contradiction hP ha24 he3 E
  intro p hp
  simp only [Hard257.S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact hdvd_mem _ (by norm_num) (by decide) (by decide) (by assumption)

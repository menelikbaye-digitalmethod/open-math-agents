import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H2_R1

/- References:
Mathlib contributors, Nat.fermat_primeFactors_one_lt, https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Fermat.html
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3)

namespace FermatErasure

theorem ratio {a : ℕ} {Q : Finset ℕ} (qp : ∀ p ∈ Q, p.Prime)
    (E : (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p)) :
    (1+1/(2:ℚ)^a) * ∏ p ∈ Q,(1+1/(p:ℚ)) = 243/128 := by
  have hp0 (p : ℕ) (h : p ∈ Q) : (0:ℚ)<p := by exact_mod_cast (qp p h).pos
  have hden : 0 < ∏ p ∈ Q,(p:ℚ) := prod_pos hp0
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  have hx : (∏ p ∈ Q,(1+1/(p:ℚ))) = (∏ p ∈ Q,((p:ℚ)+1)) / ∏ p ∈ Q,(p:ℚ) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl (fun p hp => by have := (hp0 p hp).ne'; field_simp)
  rw [hx]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem interval {x y v : ℚ} (hx : (2:ℚ)^130 ≤ x) (hy : (2:ℚ)^130 ≤ y)
    (hv : 0 < v) (E : (1+1/x)*((1+1/y)*v) = 243/128) :
    (243/128)/(1+1/(2:ℚ)^128) ≤ v ∧ v < 243/128 := by
  have bound (z : ℚ) (hz : (2:ℚ)^130 ≤ z) : 1+1/z ≤ 1+1/(2:ℚ)^130 :=
    add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^130) hz)
  have xp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have yp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have cap := mul_le_mul (bound x hx) (bound y hy) (by positivity : 0 ≤ 1+1/y)
    (by positivity)
  have hcap : (1+1/x)*(1+1/y) ≤ 1+1/(2:ℚ)^128 :=
    cap.trans (by norm_num)
  have hgt : 1 < (1+1/x)*(1+1/y) := by
    apply one_lt_mul_of_lt_of_le <;> linarith [one_div_pos.mpr xp, one_div_pos.mpr yp]
  rw [← mul_assoc] at E
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [← E, mul_comm v]
    exact mul_le_mul_of_nonneg_right hcap hv.le
  · rw [← E]
    simpa using mul_lt_mul_of_pos_right hgt hv

end FermatErasure

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H2_R1.H1 := by
  classical
  intro t Q ht qp b23 b137 b547 E
  have ev : Even (2^t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have f3 : (2^(2^t)+1)%3=2 := by
    obtain ⟨k,hk⟩ := ev
    rw [hk,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨r,rp,rd,res⟩ := exists_prime_mod3 _ f3
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t r (by omega) rp rd
  have kp : 1 ≤ k := by
    by_contra! h
    have := rp.two_le
    simp [show k = 0 by omega] at hk
    omega
  have rb : 2^130 ≤ r := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 130 ≤ t+2 by omega)
    rw [hk]
    nlinarith [Nat.mul_le_mul_right (2^(t+2)) kp]
  have rg : 3 < r := by omega
  obtain ⟨cl,seed,un,sep,_,sq,_⟩ := facts (fun p h => ⟨(qp p h).1,(qp p h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have rm := seed r rp (by omega) (by simp; omega) rd
  have rmQ : r ∈ Q := rm
  refine ⟨Q.erase r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have mem := mem_of_mem_erase hp
    obtain ⟨pr,n2,n3⟩ := qp p mem
    refine ⟨pr, by have := pr.two_le; omega, ?_⟩
    simp only [mem_insert,mem_singleton]
    grind
  · intro c pr h2 h3 p hp hd
    apply mem_erase.mpr
    refine ⟨?_,cl c pr h2 (by simpa using h3) p (mem_of_mem_erase hp) hd⟩
    rintro rfl
    exact sep c pr h2 (by simpa using h3) rd p (mem_of_mem_erase hp) hd
  · intro c pr h2 h3 p hp q hq
    exact un c pr h2 (by simpa using h3) p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)
  · intro c pr h2 h3 p hp
    exact sq c pr h2 (by simpa using h3) p (mem_of_mem_erase hp)
  · intro hd
    have d := mul_dvd_mul (show 3 ∣ r+1 by omega) hd
    rw [mul_prod_erase Q (fun p : ℕ => p+1) rmQ] at d
    have e := d.mul_left ((2^(2^t)+1)*256)
    rw [E] at e
    have dd : 243*3 ∣ 243*(2^(2^t+1)*(∏ p ∈ Q,p)) := by
      rw [mul_left_comm, ← mul_assoc]
      exact e
    have bad := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 243) dd)
    rcases Nat.prime_three.dvd_mul.mp bad with h|h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · obtain ⟨q,hq,dq⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp h
      exact (qp q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (qp q hq).1).mp dq).symm
  · have rat := FermatErasure.ratio (fun p h => (qp p h).1) E
    rw [← mul_prod_erase Q (fun p : ℕ => 1+1/(p:ℚ)) rmQ] at rat
    apply FermatErasure.interval _ _ (prod_pos (fun p hp => by positivity)) rat
    · apply pow_le_pow_right₀ (by norm_num)
      exact le_trans (by decide : 130 ≤ 2^128) (Nat.pow_le_pow_right (by decide) ht)
    · exact_mod_cast rb

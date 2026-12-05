import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2
import Mathlib

/-! Count the sources with an additional odd factor separately from the sources
with one Mersenne factor. In the second case primality restricts the exponent
of two. A square difference also forbids an infinite family of longer paths. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2_H2_R1

open Finset
open scoped Classical

theorem gap_is_composite {p X Y : ℕ} (hXY : Y + 1 < X) (hy : 0 < Y)
    (h : p + Y^2 = X^2) : ¬ p.Prime := by
  let d := X - Y
  have hxd : X = Y + d := by dsimp [d]; omega
  have hd : 1 < d := by dsimp [d]; omega
  have hs : p = d * (d + 2*Y) := by
    rw [hxd] at h
    nlinarith only [h]
  have hgt : d < p := by
    have hh := Nat.mul_le_mul_left d (show 2 ≤ d + 2*Y by omega)
    rw [hs]
    omega
  intro pp
  have div : d ∣ p := ⟨d+2*Y,hs⟩
  rcases (Nat.dvd_prime pp).mp div with h1 | h2 <;> omega

/-- After l successive maps x ↦ 2x-1, the next pure exponent cannot be l+3. -/
theorem no_jump_after_doublings {p q k : ℕ} (l : ℕ) (hk : Odd k) (hlow : 3 ≤ k)
    (hq : 1 + q = 2^k) (hstep : 1+p = 2^(l+3)*(2^l*(q-1)+1)) : ¬ p.Prime := by
  obtain ⟨m, hm⟩ := hk
  let s := 2^m
  let d := 2^l - 1
  have hd : 2^l = d+1 := by
    have hv : 0 < (2:ℕ)^l := pow_pos (by decide) _
    dsimp [d]; omega
  have hs : 2 ≤ s := by
    have hv := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m by omega)
    simpa only [pow_one] using hv
  have hqpow : 1 + q = 2*s^2 := by
    rw [hq,hm,Nat.mul_comm 2 m,pow_add,pow_mul]
    dsimp [s]; ring
  have he : q-1+2 = 2*s^2 := by
    have hsq : 4 ≤ s^2 := by simpa using Nat.pow_le_pow_left hs 2
    omega
  have ht : 1+p = 8*(d+1)*((d+1)*(q-1)+1) := by
    rw [hstep,pow_add,hd]
    ring
  apply gap_is_composite (X := 4*(d+1)*s) (Y := 4*d+3)
  · have hlo := Nat.mul_le_mul_left (4*(d+1)) hs
    nlinarith only [hlo]
  · omega
  · have hsum : (1+p)+(4*d+3)^2 = (4*(d+1)*s)^2+1 := calc
      _ = 8*(d+1)^2*((q-1)+2)+1 := by rw [ht]; ring
      _ = _ := by rw [he]; ring
    omega

theorem pure_exponents {p q k v : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 < q)
    (hpow : 1+q = 2^k) (hpar : 1+p = 2^v*q) : 3 ≤ k ∧ Odd k ∧ Odd v ∧ v ≠ 3 := by
  have hform : q = mersenne k := by unfold mersenne; omega
  have hkp : k.Prime := Nat.Prime.of_mersenne (hform ▸ hq)
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hpow; omega
  have hk3 : 3 ≤ k := by have := hkp.two_le; omega
  have hko := hkp.odd_of_ne_two hk2
  have tw : (2 : ZMod 3) = -1 := by decide
  have qmod : (q : ZMod 3) = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod 3)) hpow
    push_cast at h
    rw [tw,hko.neg_one_pow] at h
    calc
      (q : ZMod 3) = -1-1 := by linear_combination h
      _ = 1 := by decide
  have hvo : Odd v := by
    by_contra hbad
    have ev : Even v := Nat.not_odd_iff_even.mp hbad
    have h := congrArg (fun x : ℕ => (x : ZMod 3)) hpar
    push_cast at h
    rw [tw,ev.neg_one_pow,qmod,one_mul] at h
    have hzero : (p : ZMod 3) = 0 := by linear_combination h
    have pp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      ((ZMod.natCast_eq_zero_iff p 3).mp hzero)
    have qle : q ≤ 1+p := Nat.le_of_dvd (by omega) ⟨2^v,by simpa only [Nat.mul_comm] using hpar⟩
    have qq : q = 4 := by omega
    rw [qq] at hq
    exact (by decide : ¬ Nat.Prime 4) hq
  refine ⟨hk3,hko,hvo,?_⟩
  rintro rfl
  exact (no_jump_after_doublings 0 hko hk3 hpow (by
    simpa only [pow_zero,one_mul,zero_add,Nat.sub_add_cancel (show 1 ≤ q by omega)] using hpar)) hp

def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ D B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p ∧ q < ordCompl[2] (1+p)) ∧
        Nat.Coprime (ordCompl[2] (1+p)) D.factorial)).card ≤ B

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => ∃ q ∈ S, ∃ k v : ℕ, 3 ≤ k ∧ Odd k ∧ Odd v ∧ v ≠ 3 ∧
        1+q = 2^k ∧ 1+p = 2^v*q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2.H2 := by
  classical
  intro branched pureCount c hc hcore
  obtain ⟨D,B₁,h₁⟩ := branched c hc hcore
  obtain ⟨B₂,h₂⟩ := pureCount c hc hcore
  refine ⟨D,B₁+B₂,?_⟩
  intro a S b u ha hs hI supp bal
  let F := S.filter fun p => (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p ∧ q < ordCompl[2] (1+p)) ∧
        Nat.Coprime (ordCompl[2] (1+p)) D.factorial
  let G := S.filter fun p => ∃ q ∈ S, ∃ k v : ℕ, 3 ≤ k ∧ Odd k ∧ Odd v ∧ v ≠ 3 ∧
        1+q = 2^k ∧ 1+p = 2^v*q
  have hF : F.card ≤ B₁ := h₁ a S ha hs hI supp bal
  have hG : G.card ≤ B₂ := h₂ a S ha hs hI supp bal
  refine le_trans ?_ (Nat.add_le_add hF hG)
  refine le_trans ?_ (Finset.card_union_le F G)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpS,occ,rough⟩ := Finset.mem_filter.mp hp
  obtain ⟨q,hq⟩ := occ
  obtain ⟨hqS,hq3,hM,div⟩ := Finset.mem_filter.mp hq
  have qq := (supp q hqS).1
  let k := (1+q).factorization 2
  let v := (1+p).factorization 2
  have qform : 1+q = 2^k := by
    have hw := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    rw [hM,mul_one] at hw
    exact hw.symm
  have pform : 2^v * ordCompl[2] (1+p) = 1+p :=
    Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have hdiv : q ∣ ordCompl[2] (1+p) := by
    rw [← pform] at div
    apply (qq.dvd_mul.mp div).resolve_left
    intro h
    have qle := Nat.le_of_dvd (by decide : 0 < 2) (qq.dvd_of_dvd_pow h)
    omega
  have le := Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)) hdiv
  by_cases heq : q = ordCompl[2] (1+p)
  · apply Finset.mem_union.mpr
    apply Or.inr
    have hpure : 1+p = 2^v*q := by rw [heq]; exact pform.symm
    obtain ⟨hk,hko,hvo,hv3⟩ := pure_exponents (supp p hpS).1 qq hq3 qform hpure
    exact Finset.mem_filter.mpr ⟨hpS,q,hqS,k,v,hk,hko,hvo,hv3,qform,hpure⟩
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hpS,⟨q,hqS,hq3,hM,div,lt_of_le_of_ne le heq⟩,rough⟩))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2_H2_R1

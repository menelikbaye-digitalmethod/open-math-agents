import OMAStatements.S_oeis_a393306
import Mathlib

namespace OMA.R_oeis_a393306_R1

open OMA.S_oeis_a393306

/-- Prime values for the fixed low digits in even bases. -/
def H1 : Prop := ∀ b : ℕ, 4≤b → Even b → ∃ L : List ℕ, L.Perm (List.Ico 2 b) ∧
  (b^2*((Nat.ofDigits b L+1)/(b-1))-(b+1)).Prime

/-- Prime values for the fixed low digits in odd bases. -/
def H2 : Prop := ∀ b : ℕ, 5≤b → Odd b → ∃ L : List ℕ, L.Perm (List.Ico 2 b) ∧
  (b^2*((Nat.ofDigits b L+1)/((b-1)/2))-2*(b+1)).Prime

lemma range_sum (b : ℕ) : 2*(List.range (b+1)).sum=b*(b+1) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [List.range_succ, List.sum_append, List.sum_singleton, Nat.mul_add, ih]
    ring

lemma digits_fixed {b : ℕ} (hb : 3≤b) {L : List ℕ} (hL : L.Perm (List.Ico 2 b)) :
    (1::0::L).Perm (List.range b) ∧ Nat.digits b (1+b^2*Nat.ofDigits b L)=1::0::L := by
  have init : 0::1::List.Ico 2 b=List.range b := by
    calc
      _ = List.Ico 0 2 ++ List.Ico 2 b := rfl
      _ = _ := (List.Ico.append_consecutive (by decide) (by omega)).trans (List.Ico.zero_bot b)
  have perm : (1::0::L).Perm (List.range b) := by
    rw [← init]
    exact (List.Perm.swap _ _ _).trans ((hL.cons 1).cons 0)
  have hn : L≠[] := by
    intro e
    have len := hL.length_eq
    simp [e,List.Ico.length] at len
    omega
  have last : L.getLast hn ≠ 0 := by
    have := List.Ico.mem.mp (hL.mem_iff.mp (List.getLast_mem hn))
    omega
  refine ⟨perm,?_⟩
  have val : Nat.ofDigits b (1::0::L) = 1+b^2*Nat.ofDigits b L := by simp [Nat.ofDigits]; ring
  rw [← val]
  apply Nat.digits_ofDigits _ (by omega)
  · intro x hx
    exact List.mem_range.mp (perm.mem_iff.mp hx)
  · intro _
    simpa [List.getLast_cons,hn] using last

/-- Digit-sum congruence before division, including the information modulo c
retained after division by d. -/
lemma tail_quotient {b c d s : ℕ} (hb : 3≤b) (hd : 0<d) (base : b=d*c+1)
    (hs : (List.range b).sum=d*s) {L : List ℕ} (hL : L.Perm (List.Ico 2 b)) :
    let T := Nat.ofDigits b L
    let q := b^2*((T+1)/d)-c*(b+1)
    d*q=1+b^2*T ∧ q ≡ b^2*s [MOD c] := by
  let T := Nat.ofDigits b L
  have perm := (digits_fixed hb hL).1
  have digitSum : L.sum+1=d*s := by simpa [add_comm] using perm.sum_eq.trans hs
  have rb : b ≡ 1 [MOD d*c] := by rw [base]; exact Nat.add_modEq_left
  have rt : T ≡ L.sum [MOD d*c] := by
    simpa only [Nat.ofDigits_one] using Nat.ofDigits_modEq' b 1 _ rb L
  have modSum : T+1 ≡ d*s [MOD d*c] := digitSum ▸ rt.add_right 1
  have dt : d ∣ T+1 := Nat.modEq_zero_iff_dvd.mp ((modSum.of_mul_right c).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d s)))
  obtain ⟨t,ht⟩ := dt
  rw [ht] at modSum
  have mt := Nat.ModEq.mul_left_cancel' hd.ne' modSum
  change d*(b^2*((T+1)/d)-c*(b+1))=1+b^2*T ∧ _ ≡ _ [MOD c]
  have quot : (T+1)/d=t := by rw [ht,Nat.mul_div_cancel_left _ hd]
  have eq : d*(b^2*t) = 1+b^2*T + d*(c*(b+1)) := by
    calc
      _ = b^2*(d*t) := by ring
      _ = _ := by rw [← ht,base]; ring
  have le : c*(b+1) ≤ b^2*t := Nat.le_of_mul_le_mul_left (by omega) hd
  change d*(b^2*((T+1)/d)-c*(b+1))=1+b^2*T ∧ b^2*((T+1)/d)-c*(b+1) ≡ b^2*s [MOD c]
  rw [quot,Nat.mul_sub]
  refine ⟨by omega,?_⟩
  have div : c ∣ c*(b+1) := dvd_mul_right ..
  have mod : b^2*t-c*(b+1) ≡ b^2*t [MOD c] := by
    conv_rhs => rw [← Nat.sub_add_cancel le]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simpa using div)
  exact mod.trans (mt.mul_left _)

lemma base_data {b : ℕ} (hb : 3≤b) :
    let c := if Even b then 1 else 2
    let d := divisor b
    let s := if Even b then b/2 else b
    0<d ∧ b=d*c+1 ∧ (List.range b).sum=d*s := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
  change b=v+1 at hv
  have sum := range_sum v
  rw [← hv] at sum
  by_cases evenB : Even b
  · simp only [divisor,if_pos evenB,Nat.mul_one]
    obtain ⟨k,hk⟩ := evenB
    refine ⟨by omega,by omega,?_⟩
    have eq : v=b-1 := by omega
    have half : b/2=k := by omega
    rw [half,←eq]
    nlinarith [sum,congrArg (v*·) hk]
  · simp only [divisor,if_neg evenB]
    have oddB := Nat.not_even_iff_odd.mp evenB
    obtain ⟨k,hk⟩ := oddB
    have half : (b-1)/2=k := by omega
    have eq : v=k*2 := by omega
    rw [half]
    exact ⟨by omega,by omega,by rw [eq] at sum; nlinarith⟩

/-- Within the restricted family, swapping digits two and three gives coprime
quotients. In particular this family has no fixed prime divisor. -/
lemma coprime_pair (b : ℕ) (hb : 4≤b) :
    ∃ L K : List ℕ, L.Perm (List.Ico 2 b) ∧ K.Perm (List.Ico 2 b) ∧
      Nat.Coprime ((1+b^2*Nat.ofDigits b L)/divisor b) ((1+b^2*Nat.ofDigits b K)/divisor b) := by
  let R := List.Ico 4 b
  let L := 2::3::R
  let K := 3::2::R
  have eL : L=List.Ico 2 b := List.Ico.append_consecutive (n:=2) (m:=4) (by decide) hb
  have hL : L.Perm (List.Ico 2 b) := eL ▸ List.Perm.refl _
  have hK : K.Perm (List.Ico 2 b) := (List.Perm.swap _ _ _).trans hL
  let d := divisor b
  let c := if Even b then 1 else 2
  let s := if Even b then b/2 else b
  obtain ⟨hd,base,hs⟩ := base_data (b:=b) (by omega)
  let T := Nat.ofDigits b L
  let U := Nat.ofDigits b K
  let p := b^2*((T+1)/d)-c*(b+1)
  let q := b^2*((U+1)/d)-c*(b+1)
  obtain ⟨hp,_⟩ := tail_quotient (by omega) hd base hs hL
  obtain ⟨hq,par⟩ := tail_quotient (by omega) hd base hs hK
  change d*p=1+b^2*T at hp
  change d*q=1+b^2*U at hq
  change q ≡ b^2*s [MOD c] at par
  have gap : T+1=U+b := by simp [T,U,L,K,Nat.ofDigits]; ring
  change b=d*c+1 at base
  change 0<d at hd
  have diff : p=q+c*b^2 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [Nat.mul_add,hp,hq]
    nlinarith only [congrArg (b^2*·) gap, congrArg (·*b^2) base]
  refine ⟨L,K,hL,hK,?_⟩
  change Nat.Coprime ((1+b^2*T)/d) ((1+b^2*U)/d)
  rw [←hp,←hq,Nat.mul_div_cancel_left _ hd,Nat.mul_div_cancel_left _ hd]
  apply Nat.coprime_of_dvd'
  intro r hr rp rq
  rw [diff] at rp
  have divides := (Nat.dvd_add_right rq).mp rp
  rcases hr.dvd_mul.mp divides with dc|db
  · by_cases ev : Even b
    · simpa [c,ev] using dc
    · have rr : r=2 := (Nat.dvd_prime Nat.prime_two).mp (by simpa [c,ev] using dc) |>.resolve_left hr.ne_one
      subst r
      have ob := Nat.not_even_iff_odd.mp ev
      have bm : b%2=1 := Nat.odd_iff.mp ob
      change q%c=(b^2*s)%c at par
      simp [c,s,ev,Nat.mul_mod,Nat.pow_mod,bm] at par
      omega
  · have rb := hr.dvd_of_dvd_pow db
    have dv : r ∣ 1+b^2*U := hq ▸ rq.mul_left d
    have db' : r ∣ b^2*U := (rb.trans (dvd_pow_self b (by decide : 2≠0))).mul_right _
    exact (Nat.dvd_add_left db').mp dv

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393306.main := by
  intro evenCase oddCase b hb
  apply BddAbove.exists_isGreatest_of_nonempty
  · refine ⟨b^b,?_⟩
    rintro k ⟨perm,_⟩
    have len := perm.length_eq
    rw [List.length_range] at len
    have bound := Nat.ofDigits_lt_base_pow_length (by omega : 1<b)
      (fun x hx => List.mem_range.mp (perm.mem_iff.mp hx))
    rw [Nat.ofDigits_digits,len] at bound
    exact bound.le
  by_cases b2 : b=2
  · subst b
    exact ⟨2,by decide,2,Nat.prime_two,by decide⟩
  by_cases b3 : b=3
  · subst b
    exact ⟨19,by decide,19,by decide,by decide⟩
  let c := if Even b then 1 else 2
  let s := if Even b then b/2 else b
  have pick : ∃ L : List ℕ, L.Perm (List.Ico 2 b) ∧
      (b^2*((Nat.ofDigits b L+1)/divisor b)-c*(b+1)).Prime := by
    rcases Nat.even_or_odd b with he|ho
    · simpa [divisor,c,he] using evenCase b (by omega) he
    · have ne := Nat.not_even_iff_odd.mpr ho
      simpa [divisor,c,ne] using oddCase b (by obtain ⟨u,hu⟩ := ho; omega) ho
  obtain ⟨L,hL,prime⟩ := pick
  obtain ⟨hd,base,hs⟩ := base_data (b:=b) (by omega)
  obtain ⟨eq,_⟩ := tail_quotient (by omega) hd base hs hL
  obtain ⟨perm,digs⟩ := digits_fixed (by omega) hL
  exact ⟨_, digs ▸ perm,_,prime,eq.symm⟩

end OMA.R_oeis_a393306_R1

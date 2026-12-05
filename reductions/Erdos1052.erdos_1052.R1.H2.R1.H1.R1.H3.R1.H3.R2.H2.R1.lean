import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2
import Mathlib

/-!
A broken prime link p has prime half-successor (p+1)/2 absent from n and
occurs to an even exponent. Write v₂(p-1)=b+2 and v₂(v_p(n))=k. The odd
part D of 1+p^(2^k) divides n. An actual prime divisor q of D satisfies
k+1 ≤ v₂(q-1) ≤ b+k+1. In the case p ≡ 5 modulo 8, equality holds and
q occurs to odd exponent in D. The simple-prime step forbids the absent
half-successor from dividing q+1. The other step puts q among the repeated
primes, different from p. Both uniform bounds remain open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2_H2_R1
open Finset
theorem lifted {p b u : ℕ} (h : p=1+2^(b+2)*(2*u+1)) (k : ℕ) :
    ∃ c : ℕ, p^(2^k)=1+2^(b+k+2)*(2*c+1) := by
  induction k with
  | zero => exact ⟨u,by simpa using h⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c+2^(b+k)*(2*c+1)^2,?_⟩
    rw [pow_succ 2 k,pow_mul,hc]
    simp only [show b+(k+1)+2=b+k+3 by omega, pow_add, pow_succ]
    ring

-- The order computation for prime divisors of a Fermat factor generalizes
-- the merged binary-base proof in Erdos1052.erdos_1052.R3.H2.R4.H1.
theorem prime_step {p q k : ℕ} (hq : q.Prime) (ne : q≠2) (dvd : q∣1+p^(2^k)) :
    2^(k+1) ∣ q-1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (Ne.symm ne)⟩
  have neg : (p:ZMod q)^(2^k)=-1 := by
    have zero : ((1+p^(2^k):ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
    push_cast at zero
    linear_combination zero
  have ord : orderOf (p:ZMod q)=2^(k+1) := by
    apply orderOf_eq_prime_pow
    · rw [neg]; exact ZMod.neg_one_ne_one
    · rw [pow_succ,pow_mul,neg]; norm_num
  have nz : (p:ZMod q)≠0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ two_ne_zero)] at neg
    exact neg_ne_zero.mpr one_ne_zero neg.symm
  rw [←ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem odd_factor {p b u k : ℕ} (h : p=1+2^(b+2)*(2*u+1)) :
    let D := (1+p^(2^k))/2
    ∃ q∈D.primeFactors, 2^(k+1)∣q-1 ∧ ¬2^(b+k+2)∣q-1 ∧ (b=0 → Odd (D.factorization q)) := by
  dsimp only
  let D := (1+p^(2^k))/2
  change ∃ q∈D.primeFactors, _
  obtain ⟨c,hc⟩ := lifted h k
  let T := 2^(b+k+1)
  have tpos : 0<T := pow_pos (by decide) _
  have top : 2^(b+k+2)=2*T := by dsimp [T]; rw [pow_succ, mul_comm]
  have Dform : D=1+T*(2*c+1) := by
    dsimp [D]
    rw [hc,top]
    have eq : 1+(1+2*T*(2*c+1))=(1+T*(2*c+1))*2 := by ring
    rw [eq,Nat.mul_div_cancel _ (by decide)]
  have Dt : 0<D := by omega
  have Deq : 2*D=1+p^(2^k) := by rw [Dform,hc,top]; ring
  have evenT : 2∣T := dvd_pow_self 2 (by omega)
  have od : Odd D := by
    obtain ⟨z,hz⟩ := evenT
    exact ⟨z*(2*c+1),by rw [Dform,hz]; ring⟩
  have each (q : ℕ) (m : q ∈ D.primeFactors) : 2^(k+1) ∣ q-1 := by
    have d := Nat.dvd_of_mem_primeFactors m
    apply prime_step (Nat.prime_of_mem_primeFactors m) (by rintro rfl; exact od.not_two_dvd_nat d)
    rw [←Deq]; exact d.trans (dvd_mul_left D 2)
  by_contra! none
  have row (q : ℕ) (m : q∈D.primeFactors) : (1:ℕ) ≡ q^(D.factorization q) [MOD 2*T] := by
    have pos := (Nat.prime_of_mem_primeFactors m).one_lt
    by_cases strong : 2^(b+k+2) ∣ q-1
    · rw [top] at strong
      simpa using ((Nat.modEq_iff_dvd' (by omega : 1≤q)).mpr strong).pow (D.factorization q)
    · have bad := none q m (each q m) strong
      have bz : b=0 := bad.1
      have ev : Even (D.factorization q) := Nat.not_odd_iff_even.mp bad.2
      obtain ⟨j,hj⟩ := ev
      have qt := each q m
      have teq : T=2^(k+1) := by simp [T,bz]
      rw [←teq] at qt
      obtain ⟨z,hz⟩ := qt
      have eq : q=1+T*z := by omega
      obtain ⟨s,hs⟩ := evenT
      have sq : 1 ≡ q^2 [MOD 2*T] := by
        apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega) : 1≤q^2)).mpr
        refine ⟨z+s*z^2,?_⟩
        rw [eq,hs]
        exact Nat.sub_eq_of_eq_add (by ring)
      simpa only [hj,←two_mul,pow_mul,one_pow] using sq.pow j
  have all := Nat.ModEq.prod row
  simp only [prod_const_one] at all
  have f : (∏ q∈D.primeFactors,q^D.factorization q)=D := Nat.prod_factorization_pow_eq_self Dt.ne'
  rw [f] at all
  have dp : 2*T ∣ D-1 := (Nat.modEq_iff_dvd' (by omega : 1≤D)).mp all
  rw [Dform,Nat.add_sub_cancel_left] at dp
  obtain ⟨v,hv⟩ := dp
  have cancel : T*(2*c+1)=T*(2*v) := by rw [hv]; ring
  have := Nat.eq_of_mul_eq_mul_left tpos cancel
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

theorem terminal {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (pp : 5<p) (mp : p∈n.primeFactors) (ex : Even (n.factorization p))
    (hr : ((p+1)/2).Prime) (absent : ¬ (p+1)/2∣n) :
    ∃ b u k v : ℕ, 1≤k ∧ p=1+2^(b+2)*(2*u+1) ∧
      n.factorization p=2^k*(2*v+1) ∧
      ∃ q∈n.primeFactors, q≠p ∧ q≠(p+1)/2 ∧ q∈((1+p^(2^k))/2).primeFactors ∧
        2^(k+1)∣q-1 ∧ ¬2^(b+k+2)∣q-1 ∧ (b=0 → Odd (((1+p^(2^k))/2).factorization q)) ∧
        (n.factorization q=1 → ¬ (p+1)/2 ∣ q+1) := by
  obtain ⟨z,hz⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨w,hw⟩ := hr.odd_of_ne_two (by omega)
  obtain ⟨b,y,⟨u,yu⟩,hy⟩ := Nat.exists_eq_two_pow_mul_odd (n := (p-1)/4) (by omega)
  have pc : p=1+2^(b+2)*(2*u+1) := by
    have eq : p=1+4*((p-1)/4) := by omega
    conv_lhs => rw [eq]
    rw [hy,yu,pow_add]; ring
  have ep : n.factorization p≠0 := by rwa [←Finsupp.mem_support_iff,Nat.support_factorization]
  obtain ⟨k,m,om,em⟩ := Nat.exists_eq_two_pow_mul_odd ep
  obtain ⟨v,hv⟩ := om
  have kk : 1≤k := by
    by_contra! zero
    have ek : k=0 := by omega
    rw [ek,pow_zero,one_mul] at em
    obtain ⟨a,ha⟩ := ex
    omega
  let D := (1+p^(2^k))/2
  obtain ⟨q,mq,lo,hi,mid⟩ := odd_factor (k := k) pc
  change q∈D.primeFactors at mq
  have dq := Nat.dvd_of_mem_primeFactors mq
  have qp := Nat.prime_of_mem_primeFactors mq
  have dcore : 1+p^(2^k)∣1+p^n.factorization p := by
    rw [em,pow_mul]
    simpa only [one_pow] using (show Odd m from ⟨v,hv⟩).nat_add_dvd_pow_add_pow (x := 1) (y := p^(2^k))
  have dwhole := dvd_two_mul_of_src hn mp dcore
  have two : 2∣1+p^(2^k) := by
    have h : Odd (p^(2^k)) := (hp.odd_of_ne_two (by omega)).pow
    obtain ⟨l,hl⟩ := h
    exact ⟨l+1,by omega⟩
  have deq : 2*D=1+p^(2^k) := Nat.mul_div_cancel' two
  have dn : D∣n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (deq ▸ dwhole)
  have qn := dq.trans dn
  have qin := Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩
  have diff : q≠p := by
    rintro rfl
    have d : q∣1+q^(2^k) := deq ▸ dq.trans (dvd_mul_left D 2)
    have t := Nat.dvd_sub d (dvd_pow_self q (pow_ne_zero k two_ne_zero))
    simp at t
    exact qp.ne_one t
  have nsrc (one : n.factorization q=1) (hdiv : (p+1)/2∣q+1) : False := by
    have d := dvd_two_mul_of_src hn qin (c := (p+1)/2) (by simpa [one,add_comm] using hdiv)
    apply absent
    exact (hr.dvd_mul.mp d).resolve_left (by intro dt; have := Nat.le_of_dvd (by decide : 0<2) dt; omega)
  exact ⟨b,u,k,v,kk,pc,by rw [em,hv],q,qin,diff,(by rintro rfl; exact absent qn),mq,lo,hi,mid,nsrc⟩

/-- A simple prime delivers the required order. The absent prime cannot divide its successor. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    ∀ p ∈ S, n.factorization p % 2 = 0 → ((p+1)/2).Prime →
      ¬ (p+1)/2 ∣ n →
    ∀ b u k v : ℕ, 1≤k → p=1+2^(b+2)*(2*u+1) → n.factorization p=2^k*(2*v+1) →
    let D := (1+p^(2^k))/2
    ∀ q∈D.primeFactors, q≠p → q≠(p+1)/2 →
      2^(k+1)∣q-1 → ¬2^(b+k+2)∣q-1 → (b=0 → Odd (D.factorization q)) →
      n.factorization q=1 → ¬ (p+1)/2∣q+1 → p≤A

/-- A different repeated prime delivers the required order. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    ∀ p ∈ S, n.factorization p % 2 = 0 → ((p+1)/2).Prime →
      ¬ (p+1)/2 ∣ n →
    ∀ b u k v : ℕ, 1≤k → p=1+2^(b+2)*(2*u+1) → n.factorization p=2^k*(2*v+1) →
    let D := (1+p^(2^k))/2
    ∀ q∈D.primeFactors, q≠p → q≠(p+1)/2 →
      2^(k+1)∣q-1 → ¬2^(b+k+2)∣q-1 → (b=0 → Odd (D.factorization q)) →
      q∈S → p≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 5 (max A B),?_⟩
  intro n hn S hS size test three even unique p mp ep hr absent
  by_cases sm : p≤5
  · exact sm.trans (le_max_left _ _)
  have ⟨pp,p2,psq⟩ := (hS p).mp mp
  have dp : p∣n := (dvd_pow_self p (by decide : 2≠0)).trans psq
  have pn := Nat.mem_primeFactors.mpr ⟨pp,dp,hn.2.ne'⟩
  obtain ⟨b,u,k,v,kk,pc,em,q,mq,qp,qr,qD,lo,hi,mid,nsrc⟩ :=
    terminal hn pp (by omega) pn (Nat.even_iff.mpr ep) hr absent
  by_cases one : n.factorization q=1
  · have bound := hA n hn S hS size test three even unique p mp ep hr absent b u k v kk pc em
      q qD qp qr lo hi mid one (nsrc one)
    exact bound.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have pos : n.factorization q≠0 := by rwa [←Finsupp.mem_support_iff,Nat.support_factorization]
    have neq : q≠2 := by
      rintro rfl
      exact Nat.prime_two.not_dvd_one ((dvd_pow_self 2 (by omega : k+1≠0)).trans lo)
    have qt := Nat.prime_of_mem_primeFactors mq
    have member :=  (hS q).mpr ⟨qt,neq,(qt.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have bound := hB n hn S hS size test three even unique p mp ep hr absent b u k v kk pc em
      q qD qp qr lo hi mid member
    exact bound.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2_H2_R1

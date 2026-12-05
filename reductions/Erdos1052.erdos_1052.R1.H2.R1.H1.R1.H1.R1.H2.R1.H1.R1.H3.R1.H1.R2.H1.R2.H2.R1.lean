import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R2.H2
-- Credit: @AlfredMelson

/-!
The primes of the dyadic source are all 1 modulo the multiplier p.
Their successor product therefore has a second-order approximation known
from the source product and the number of its prime factors. This gives
a congruence on the remaining forest without computing the individual
source-prime successors. If the multiplier belongs to that forest, one
more p divides the error, and a non-source vertex must be its supplier.
-/
namespace E11SourceLinearization
open Finset

private theorem expand {p : ℕ} (F : Finset ℕ)
    (cong : ∀ q ∈ F, (p : ℤ) ∣ (q : ℤ) - 1) :
    (p : ℤ) ∣ (∏ q ∈ F, (q : ℤ)) - 1 ∧
    (p : ℤ)^2 ∣ 2 * (∏ q ∈ F, ((q : ℤ)+1)) -
      2^F.card * ((∏ q ∈ F, (q : ℤ)) + 1) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert q F hq ih =>
    obtain ⟨a,ha⟩ := cong q (mem_insert_self _ _)
    obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := ih fun t ht => cong t (mem_insert_of_mem ht)
    rw [prod_insert hq,prod_insert hq,card_insert_of_notMem hq,pow_succ]
    constructor
    · exact ⟨a * (∏ t ∈ F, (t : ℤ)) + b, by linear_combination (∏ t ∈ F, (t : ℤ)) * ha + hb⟩
    · refine ⟨((q:ℤ)+1)*c - 2^F.card*a*b, ?_⟩
      have hx : ((q:ℤ)-1)*((∏ t ∈ F,(t:ℤ))-1) = (p:ℤ)^2*a*b := by rw [ha,hb]; ring
      linear_combination ((q:ℤ)+1)*hc - (2:ℤ)^F.card*hx

-- The multiplicative-order argument refines the parent’s exponent_lt_root.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem prime_congruence {p q : ℕ} (pp : p.Prime) (odd : Odd p) (qp : q.Prime)
    (not257 : q ≠ 257) (divisor : q ∣ 2^(8*p)+1) : p ∣ q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := -(2:ZMod q)^8
  have hx : x^p=1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr divisor
    push_cast at h
    rw [pow_mul] at h
    dsimp only [x]
    rw [odd.neg_pow]
    linear_combination -h
  have nontrivial : x ≠ 1 := by
    intro eq
    have div : q ∣ 257 := (ZMod.natCast_eq_zero_iff _ q).mp (by
      dsimp only [x] at eq
      norm_num at eq ⊢
      linear_combination -eq)
    exact not257 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 257)).mp div)
  have nz : x ≠ 0 := by
    intro zero
    rw [zero,zero_pow pp.ne_zero] at hx
    exact zero_ne_one hx
  have ord : orderOf x = p := by
    rcases (Nat.dvd_prime pp).mp (orderOf_dvd_iff_pow_eq_one.mpr hx) with small | full
    · have div : orderOf x ∣ 1 := by rw [small]
      exact False.elim (nontrivial (by simpa using orderOf_dvd_iff_pow_eq_one.mp div))
    · exact full
  have r := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at r
  exact r

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem core_congruences {p S : ℕ} {R : Finset ℕ} (pp : p.Prime)
    (large : 2^60≤p) (f : ((∀ q∈R, q.Prime ∧ q≠2 ∧ q≠3) ∧
    Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧ 5∈R ∧
    S*257=2^(8*p)+1 ∧
    S*2^18*(∏ q∈R,(q+1))=2^(8*p+1)*3^6*(∏ q∈R,q) ∧
    (∑ q∈R,(q+1).factorization 3)≤6))
    (zero : (S.primeFactors.filter (fun q=>3∣q+1)).card=0) :
    let T := R \ S.primeFactors
    (let k := S.primeFactors.card
     let A := 2^18 * (∏ q∈T, (q+1))
     let B := 2^(8*p+1)*3^6*(∏ q∈T,q)
     (p+1)^k ≤ S ∧ A*S ≤ B ∧ B*p^k ≤ (A*S)*(p+1)^k) ∧ ((3*(p:ℤ))^2 ∣ (2 * (2^(8*p+1)*3^6*(∏ q∈T,(q:ℤ))) -
    (2^18*(∏ q∈T,((q:ℤ)+1))) * 2^S.primeFactors.card * ((S:ℤ)+1))) ∧
    (p ∉ T → ∀ t∈T, ¬p∣t+1) ∧
    (p ∈ T → ∃ t∈T, p∣t+1 ∧ ¬p^2∣t+1 ∧
      (∀ u∈T, p∣u+1 → u=t) ∧ ((3*(p:ℤ))^2*(p:ℤ)) ∣ (2 * (2^(8*p+1)*3^6*(∏ q∈T,(q:ℤ))) -
    (2^18*(∏ q∈T,((q:ℤ)+1))) * 2^S.primeFactors.card * ((S:ℤ)+1))) := by
  classical
  let F := S.primeFactors
  let T := R \ F
  change (let k := S.primeFactors.card
     let A := 2^18 * (∏ q∈T, (q+1))
     let B := 2^(8*p+1)*3^6*(∏ q∈T,q)
     (p+1)^k ≤ S ∧ A*S ≤ B ∧ B*p^k ≤ (A*S)*(p+1)^k) ∧ _
  obtain ⟨root,closed,unique,separate,square,simple,supplied⟩ := E11EightMod48.ElevenEight.forest_rules f
  have src := f.2.2.2.1
  obtain ⟨sf,_,roots,_⟩ := E11PrimeRootArithmetic.normalized_source_data pp src root separate square
  have sub : F ⊆ R := fun q hq => roots q hq
  have nz : 0<S := by omega
  have cg (q : ℕ) (hq : q∈F) : p ∣ q-1 := by
    have qn : q ≠ 257 := by
      intro h; subst q
      exact Finset.disjoint_left.mp f.2.1 (sub hq) (by decide)
    exact prime_congruence pp (pp.odd_of_ne_two (by omega)) (Nat.prime_of_mem_primeFactors hq)
      qn ((Nat.dvd_of_mem_primeFactors hq).trans (src ▸ dvd_mul_right S 257))
  have iz (q : ℕ) (hq : q∈F) : ((3*p:ℕ):ℤ) ∣ (q:ℤ)-1 := by
    have qp := Nat.prime_of_mem_primeFactors hq
    have nq : q≠3 := (f.1 q (sub hq)).2.2
    have no3 : ¬3∣q := fun h => nq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h).symm
    have noNext : ¬3∣q+1 := by
      intro h
      have hm : q∈S.primeFactors.filter (fun r=>3∣r+1) := mem_filter.mpr ⟨hq,h⟩
      rw [card_eq_zero.mp zero] at hm
      simp at hm
    have d3 : 3∣q-1 := by omega
    have cp := (Nat.coprime_primes Nat.prime_three pp).mpr (by omega)
    have h : ((3*p:ℕ):ℤ) ∣ ((q-1:ℕ):ℤ) := by
      exact_mod_cast cp.mul_dvd_of_dvd_of_dvd d3 (cg q hq)
    simpa only [Nat.cast_sub qp.one_le,Nat.cast_one] using h
  obtain ⟨_,w,hw⟩ := expand F iz
  push_cast at hw
  have Fprod : (∏ q∈F,q) = S := Nat.prod_primeFactors_of_squarefree sf
  have Fi : (∏ q∈F,(q:ℤ)) = (S:ℤ) := by
    simpa only [Nat.cast_prod] using congrArg (fun u : ℕ => (u:ℤ)) Fprod
  rw [Fi] at hw
  have P := prod_sdiff sub (f:=fun q : ℕ => q)
  have U := prod_sdiff sub (f:=fun q : ℕ => q+1)
  change (∏ q∈T,q)*(∏ q∈F,q)=_ at P
  change (∏ q∈T,(q+1))*(∏ q∈F,(q+1))=_ at U
  rw [Fprod] at P
  have raw := f.2.2.2.2.1
  rw [←P,←U] at raw
  have cancel : 2^18*(∏ q∈T,(q+1))*(∏ q∈F,(q+1)) =
      2^(8*p+1)*3^6*(∏ q∈T,q) := by
    apply Nat.eq_of_mul_eq_mul_left nz
    linear_combination raw
  have ci : (2^18*(∏ q∈T,((q:ℤ)+1)))*(∏ q∈F,((q:ℤ)+1))=
      2^(8*p+1)*3^6*(∏ q∈T,(q:ℤ)) := by
    simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun u : ℕ => (u:ℤ)) cancel
  let A : ℤ := 2^18*(∏ q∈T,((q:ℤ)+1))
  have identity : (2 * (2^(8*p+1)*3^6*(∏ q∈T,(q:ℤ))) -
    (2^18*(∏ q∈T,((q:ℤ)+1))) * 2^S.primeFactors.card * ((S:ℤ)+1)) = (3*(p:ℤ))^2 * (A*w) := by
    change 2*_ - A*2^F.card*((S:ℤ)+1) = _
    change A*_=_ at ci
    linear_combination A*hw - 2*ci
  have high (q : ℕ) (hq : q∈F) : p+1≤q := by
    have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
    have := Nat.le_of_dvd (by omega : 0<q-1) (cg q hq)
    omega
  have window : (let k := S.primeFactors.card
     let A := 2^18 * (∏ q∈T, (q+1))
     let B := 2^(8*p+1)*3^6*(∏ q∈T,q)
     (p+1)^k ≤ S ∧ A*S ≤ B ∧ B*p^k ≤ (A*S)*(p+1)^k) := by
    refine ⟨(Finset.pow_card_le_prod F id (p+1) high).trans_eq Fprod, ?_, ?_⟩
    · rw [←cancel,←Fprod]
      exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun q (_ : q∈F) => Nat.le_succ q))
    · have le : (∏ q∈F,((q+1)*p)) ≤ ∏ q∈F,(q*(p+1)) := by
        apply Finset.prod_le_prod'
        intro q hq
        have := high q hq
        nlinarith
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Fprod] at le
      rw [←cancel]
      change _ * _ * p^F.card ≤ _ * _ * (p+1)^F.card
      nlinarith only [Nat.mul_le_mul_left (2^18*(∏ q∈T,(q+1))) le]
  have noSource : p∉F := fun mem => (Nat.not_succ_le_self p) (high p mem)
  refine ⟨window,⟨_,identity⟩,?_,?_⟩
  · intro outside t ht dt
    exact outside (mem_sdiff.mpr ⟨closed t (mem_sdiff.mp ht).1 p pp (by omega) (by omega) dt,noSource⟩)
  intro inside
  change p∈T at inside
  have hpR := (mem_sdiff.mp inside).1
  have hnF := (mem_sdiff.mp inside).2
  have no : ¬p∣S := fun h => hnF (Nat.mem_primeFactors.mpr ⟨pp,h,nz.ne'⟩)
  obtain ⟨t,ht,dt⟩ := (supplied p hpR).resolve_left no
  have notroot : t∉F := by
    intro htF
    have htpos := (Nat.prime_of_mem_primeFactors htF).pos
    have d2 := Nat.dvd_sub dt (cg t htF)
    have : p∣2 := by simpa only [show t+1-(t-1)=2 by omega] using d2
    have := Nat.le_of_dvd (by decide : 0<2) this
    omega
  have htT : t∈T := mem_sdiff.mpr ⟨ht,notroot⟩
  refine ⟨t,htT,dt,simple t ht p pp (by omega) (by omega) dt,?_,?_⟩
  · intro u hu du
    exact unique p hpR u (mem_sdiff.mp hu).1 t ht du dt
  have dn := dt.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) htT)
  have di : (p:ℤ) ∣ (∏ q∈T,((q:ℤ)+1)) := by exact_mod_cast dn
  obtain ⟨v,hv⟩ := di
  refine ⟨2^18*v*w,?_⟩
  rw [identity]
  dsimp [A]
  rw [hv]
  ring
end E11SourceLinearization

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2_H2_R1

open Finset E11SourceLinearization

/-- The multiplier is absent from the root-deleted forest. The integer
congruence has precision 9p² even if the number of source factors grows. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (p S : ℕ) (R : Finset ℕ), p.Prime → p%3=1 → 2^60≤p →
    ((∀ q∈R, q.Prime ∧ q≠2 ∧ q≠3) ∧
    Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧ 5∈R ∧
    S*257=2^(8*p)+1 ∧
    S*2^18*(∏ q∈R,(q+1))=2^(8*p+1)*3^6*(∏ q∈R,q) ∧
    (∑ q∈R,(q+1).factorization 3)≤6) → (S.primeFactors.filter (fun q=>3∣q+1)).card=0 →
    let T := R \ S.primeFactors
    (let k := S.primeFactors.card
     let A := 2^18 * (∏ q∈T, (q+1))
     let B := 2^(8*p+1)*3^6*(∏ q∈T,q)
     (p+1)^k ≤ S ∧ A*S ≤ B ∧ B*p^k ≤ (A*S)*(p+1)^k) → p∉T → (∀ t∈T, ¬p∣t+1) → (3*(p:ℤ))^2 ∣ (2 * (2^(8*p+1)*3^6*(∏ q∈T,(q:ℤ))) -
    (2^18*(∏ q∈T,((q:ℤ)+1))) * 2^S.primeFactors.card * ((S:ℤ)+1)) → p≤B

/-- If the multiplier is present, a second core vertex supplies it.
Both sides of the successor balance then carry an additional p, so the
uncancelled integer congruence has precision 9p³. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (p S : ℕ) (R : Finset ℕ), p.Prime → p%3=1 → 2^60≤p →
    ((∀ q∈R, q.Prime ∧ q≠2 ∧ q≠3) ∧
    Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧ 5∈R ∧
    S*257=2^(8*p)+1 ∧
    S*2^18*(∏ q∈R,(q+1))=2^(8*p+1)*3^6*(∏ q∈R,q) ∧
    (∑ q∈R,(q+1).factorization 3)≤6) → (S.primeFactors.filter (fun q=>3∣q+1)).card=0 →
    let T := R \ S.primeFactors
    (let k := S.primeFactors.card
     let A := 2^18 * (∏ q∈T, (q+1))
     let B := 2^(8*p+1)*3^6*(∏ q∈T,q)
     (p+1)^k ≤ S ∧ A*S ≤ B ∧ B*p^k ≤ (A*S)*(p+1)^k) → p∈T →
    (∃ t∈T, p∣t+1 ∧ ¬p^2∣t+1 ∧ ∀ u∈T, p∣u+1 → u=t) → ((3*(p:ℤ))^2*(p:ℤ)) ∣ (2 * (2^(8*p+1)*3^6*(∏ q∈T,(q:ℤ))) -
    (2^18*(∏ q∈T,((q:ℤ)+1))) * 2^S.primeFactors.card * ((S:ℤ)+1)) → p≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2.H2 := by
  classical
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨8*max B C,?_⟩
  intro n p a exponent perfect repeated eleven level _ _ _ _ prime mod3 form large zero
  obtain ⟨S,R,f⟩ := E11PrimeSourceBridge.normalized_from_unitary perfect repeated eleven
    (by simpa only [←exponent] using level)
  rw [←exponent,form] at f
  have src := f.2.2.2.1
  have name : (2^a+1)/257=S := by rw [form,←src]; exact Nat.mul_div_cancel _ (by decide)
  rw [name] at zero
  obtain ⟨win,cong,absent,singular⟩ := core_congruences prime large f zero
  have bound : p ≤ max B C := by
    by_cases inside : p ∈ R \ S.primeFactors
    · obtain ⟨t,ht,dt,simple,unique,cube⟩ := singular inside
      exact (hC p S R prime mod3 large f zero win inside ⟨t,ht,dt,simple,unique⟩ cube).trans (le_max_right _ _)
    · exact (hB p S R prime mod3 large f zero win inside (absent inside) cong).trans (le_max_left _ _)
  simpa only [form] using Nat.mul_le_mul_left 8 bound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2_H2_R1


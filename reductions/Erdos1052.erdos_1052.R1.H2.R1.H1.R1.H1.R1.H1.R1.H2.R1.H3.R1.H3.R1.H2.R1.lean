import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

/-! A prime Fermat seed gives an odd Mersenne-exponent equation, while a composite seed has two large roots. Credit: @ryansolves. Uses the prime-forest identities and Mathlib’s Fermat divisor theorem. -/

/- A divisor of the second binary seed forces a prime in the successor set of a prime Fermat seed. -/
namespace SevenFermatSeedBase
theorem shift_dvd {m t d q : ℕ} (ht : 0<t) (multiple : m∣t) (period : d∣2^m-1)
    (root : q∣2^d+1) : q∣(2^(2^t)+1)+1 := by
  have divides:=period.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 multiple)
  obtain ⟨u,hu⟩:=divides
  have even : 2∣2^t := dvd_pow_self 2 ht.ne'
  have powpos : 0<2^t := by positivity
  have odd : Odd (2^t-1) := Nat.odd_iff.mpr (by omega)
  have ou : Odd u := Odd.of_dvd_nat odd (hu ▸ dvd_mul_left _ _)
  have sub : 2^d+1∣2^(2^t-1)+1 := by
    rw [hu,pow_mul]
    simpa using ou.nat_add_dvd_pow_add_pow (2^d) 1
  have shape : (2^(2^t)+1)+1 = (2^(2^t-1)+1)*2 := by
    conv_lhs => rw [show 2^t=(2^t-1)+1 by omega,pow_succ]
    ring
  exact shape ▸ dvd_mul_of_dvd_left (root.trans sub) _
end SevenFermatSeedBase

/- A composite Fermat seed has two distinct simple sources in the residual equation. -/
namespace SevenFermatTwoSeeds
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3)
theorem roots {t : ℕ} {Q : Finset ℕ} (ht : 2≤t)
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^(2^t)+1)*256*(∏p∈Q,(p+1))=2^(2^t+1)*243*(∏p∈Q,p))
    (composite : ¬(2^(2^t)+1).Prime) :
    let F:=2^(2^t)+1
    ∃r∈Q, ∃s∈Q, r≠s ∧ r∣F ∧ s∣F ∧ 2^(t+2)∣r-1 ∧ 2^(t+2)∣s-1 ∧ r%3=2 := by
  intro F
  have ev : Even (2^t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have f3 : F%3=2 := by
    obtain ⟨k,hk⟩:=ev
    dsimp [F]
    rw [hk,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  have fodd : ¬2∣F := by
    have two : 2∣2^(2^t) := dvd_pow_self 2 (by positivity)
    dsimp [F]; omega
  have info (r : ℕ) (rp : r.Prime) (div : r∣F) : 3<r := by
    have := rp.two_le
    by_contra! low
    rcases (show r=2 ∨ r=3 by omega) with rfl|rfl
    · exact fodd div
    · omega
  obtain ⟨_,seed,_,_,simple,_⟩:=facts (fun p h => ⟨(qp p h).1,(qp p h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have mem (r : ℕ) (rp : r.Prime) (div : r∣F) : r∈Q := by
    have l:=info r rp div
    exact seed r rp (by omega) (by simp; omega) div
  have prog (r : ℕ) (rp : r.Prime) (div : r∣F) : 2^(t+2)∣r-1 := by
    obtain ⟨k,hk⟩:=Nat.fermat_primeFactors_one_lt t r (by omega) rp div
    exact ⟨k,by rw [hk,Nat.add_sub_cancel,Nat.mul_comm]⟩
  obtain ⟨r,rp,rd,res⟩:=exists_prime_mod3 _ f3
  have l:=info r rp rd
  obtain ⟨u,hu⟩:=rd
  have un : u≠1 := by
    intro h
    have er : F=r := by simpa [h] using hu
    apply composite
    change F.Prime
    rwa [er]
  obtain ⟨s,sp,sd⟩:=Nat.exists_prime_and_dvd un
  have ds : s∣F := hu ▸ dvd_mul_of_dvd_right sd r
  have diff : r≠s := by
    rintro rfl
    apply simple r rp (by omega) (by simp; omega)
    obtain ⟨k,hk⟩:=sd
    exact ⟨k,by change F=r*r*k; rw [hu,hk]; ring⟩
  exact ⟨r,mem r rp ⟨u,hu⟩,s,mem s sp ds,diff,⟨u,hu⟩,ds,prog r rp ⟨u,hu⟩,prog s sp ds,res⟩
end SevenFermatTwoSeeds

/- The Fermat seed must split in eight infinite families of high levels. -/
namespace SevenFermatRestrictions
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem composite {t : ℕ} {Q : Finset ℕ} (ht : 512≤t)
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (b : 23∉Q ∧ 137∉Q ∧ 547∉Q)
    (E : (2^(2^t)+1)*256*(∏p∈Q,(p+1))=2^(2^t+1)*243*(∏p∈Q,p))
    (levels : (4∣t ∧ 13∈Q) ∨ 6∣t ∨ 9∣t ∨ 14∣t ∨ 22∣t ∨ (55∣t ∧ 13∈Q) ∨ (58∣t ∧ 13∈Q) ∨ 69∣t) : ¬(2^(2^t)+1).Prime := by
  intro fp
  obtain ⟨cl,seed,un,_,_,sq,_,_⟩:=facts (fun p h => ⟨(qp p h).1,(qp p h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  let F : ℕ := 2^(2^t)+1
  have low : 3<F := by
    have x : 2≤2^t := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤t))
    have y := Nat.pow_le_pow_right (by decide : 0<2) x
    dsimp [F]
    omega
  have off {c : ℕ} (h : 3<c) : c∉({3}:Finset ℕ) := by simp; omega
  have fm : F∈Q := seed F fp (by omega) (off low) (dvd_refl _)
  have forced (q d m : ℕ) (pr : q.Prime) (l : 3<q) (mult : m∣t)
      (period : d∣2^m-1) (div : q∣2^d+1) : q∈Q :=
    cl q pr (by omega) (off l) F fm (SevenFermatSeedBase.shift_dvd (by omega) mult period div)
  have down (q s : ℕ) (mem : q∈Q) (pr : s.Prime) (l : 3<s) (dvd : s∣q+1) : s∈Q :=
    cl s pr (by omega) (off l) q mem dvd
  have collision (s q r : ℕ) (pr : s.Prime) (l : 3<s) (ne : q≠r)
      (qm : q∈Q) (rm : r∈Q) (dq : s∣q+1) (dr : s∣r+1) : False :=
    ne (un s pr (by omega) (off l) q qm r rm dq dr)
  rcases levels with h|h|h|h|h|h|h|h
  · obtain ⟨h,h13⟩:=h
    have h331 := forced 331 15 4 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    have h83 := down 331 83 h331 (by norm_num) (by decide) (by decide)
    exact collision 7 13 83 (by decide) (by decide) (by decide) h13 h83 (by decide) (by decide)
  · have h19 := forced 19 9 6 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    have h5419 := forced 5419 21 6 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    exact collision 5 19 5419 (by decide) (by decide) (by decide) h19 h5419 (by decide) (by decide)
  · have h43 := forced 43 7 9 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    have h1753 := forced 1753 73 9 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    have h877 := down 1753 877 h1753 (by norm_num) (by decide) (by decide)
    have h439 := down 877 439 h877 (by norm_num) (by decide) (by decide)
    exact collision 11 43 439 (by decide) (by decide) (by decide) h43 h439 (by decide) (by decide)
  · have h3049 := forced 3049 381 14 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    exact sq 5 (by decide) (by decide) (by decide) 3049 h3049 (by decide)
  · have h4099 := forced 4099 2049 22 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    exact sq 5 (by decide) (by decide) (by decide) 4099 h4099 (by decide)
  · obtain ⟨h,h13⟩:=h
    have h1427 := forced 1427 713 55 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    exact collision 7 13 1427 (by decide) (by decide) (by decide) h13 h1427 (by decide) (by decide)
  · obtain ⟨h,h13⟩:=h
    have h6619 := forced 6619 3309 58 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    have h331 := down 6619 331 h6619 (by norm_num) (by decide) (by decide)
    have h83 := down 331 83 h331 (by norm_num) (by decide) (by decide)
    exact collision 7 13 83 (by decide) (by decide) (by decide) h13 h83 (by decide) (by decide)
  · have h43 := forced 43 7 69 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    have h659 := forced 659 329 69 (by norm_num) (by decide) h (by decide) (by decide +kernel)
    exact collision 11 43 659 (by decide) (by decide) (by decide) h43 h659 (by decide) (by decide)
end SevenFermatRestrictions

/- A prime Fermat seed shifts the same seventh-power balance to an odd Mersenne exponent. -/
namespace SevenFermatStrip
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

theorem descend {t : ℕ} {Q : Finset ℕ} (ht : 1≤t)
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^(2^t)+1)*256*(∏p∈Q,(p+1))=2^(2^t+1)*243*(∏p∈Q,p))
    (fp : (2^(2^t)+1).Prime) :
    let F:=2^(2^t)+1
    let M:=2^t-1
    F∈Q ∧ Odd M ∧
      (2^M+1)*256*(∏p∈Q.erase F,(p+1))=2^(M+1)*243*(∏p∈Q.erase F,p) := by
  intro F M
  have a : 1≤2^t := Nat.one_le_two_pow
  have ae : 2∣2^t := dvd_pow_self 2 (by omega)
  have mo : Odd M := Nat.odd_iff.mpr (by dsimp [M]; omega)
  have fm : F∈Q := by
    have x : 2≤2^t := by simpa using Nat.pow_le_pow_right (by decide : 0<2) ht
    have y:=Nat.pow_le_pow_right (by decide : 0<2) x
    have l : 3<F := by dsimp [F]; omega
    obtain ⟨_,seed,_⟩:=facts (fun p h => ⟨(qp p h).1,(qp p h).2.1⟩)
      (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
    exact seed F fp (by omega) (by simp; omega) (dvd_refl _)
  refine ⟨fm,mo,?_⟩
  have shift:=Finset.mul_prod_erase Q (fun q : ℕ => q+1) fm
  have prod:=Finset.mul_prod_erase Q (fun q : ℕ => q) fm
  change F*256*(∏p∈Q,(p+1))=2^(2^t+1)*243*(∏p∈Q,p) at E
  rw [←shift,←prod] at E
  have cancel : 256*((F+1)*(∏p∈Q.erase F,(p+1))) = 2^(2^t+1)*243*(∏p∈Q.erase F,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<F from fp.pos)
    convert E using 1 <;> ac_rfl
  have M1 : M+1=2^t := by dsimp [M]; omega
  have fs : F+1=(2^M+1)*2 := by
    dsimp [F]
    rw [←M1,pow_succ]
    ring
  rw [fs,pow_succ] at cancel
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [M1]
  convert cancel using 1 <;> ac_rfl

end SevenFermatStrip

/- Multiples of five force a collision at 5 when the Fermat seed itself is prime. -/
namespace SevenFermatFive
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem composite {t : ℕ} {Q : Finset ℕ} (ht : 2≤t) (level : 5∣t)
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^(2^t)+1)*256*(∏p∈Q,(p+1))=2^(2^t+1)*243*(∏p∈Q,p)) :
    ¬(2^(2^t)+1).Prime := by
  intro fp
  obtain ⟨cl,seed,un,_⟩:=facts (fun p h => ⟨(qp p h).1,(qp p h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  let F : ℕ := 2^(2^t)+1
  have x : 2≤2^t := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤t)
  have y:=Nat.pow_le_pow_right (by decide : 0<2) x
  have l : 3<F := by dsimp [F]; omega
  have fm:=seed F fp (by omega) (by simp; omega) (dvd_refl _)
  have d : 715827883∣F+1 := SevenFermatSeedBase.shift_dvd (by omega) level
    (by decide : 31∣2^5-1) (by decide)
  have m:=cl 715827883 (by norm_num) (by decide) (by decide) F fm d
  have a:=cl 59 (by norm_num) (by decide) (by decide) _ m (by decide)
  have b:=cl 3033169 (by norm_num) (by decide) (by decide) _ m (by decide)
  have bad:=un 5 (by decide) (by decide) (by decide) _ a _ b (by decide) (by decide)
  omega
end SevenFermatFive

/- Separate the two-source Fermat case from the odd Mersenne-exponent equation. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
open Finset

/-- Bound levels with two distinct large sources of the residual prime forest. -/
def H1 : Prop :=
  ∃B : ℕ, ∀t : ℕ, ∀Q : Finset ℕ, 512≤t →
    (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) → 23∉Q → 137∉Q → 547∉Q →
    let F:=2^(2^t)+1
    F*256*(∏q∈Q,(q+1))=2^(2^t+1)*243*(∏q∈Q,q) →
    (∃r∈Q, ∃s∈Q, r≠s ∧ r∣F ∧ s∣F ∧ 2^(t+2)∣r-1 ∧ 2^(t+2)∣s-1 ∧ r%3=2) → t≤B

/-- Bound the odd-exponent balance after removing a prime Fermat seed. Its level
avoids six unconditional divisibility classes and two further classes when 13 occurs. -/
def H2 : Prop :=
  ∃B : ℕ, ∀t : ℕ, ∀P : Finset ℕ, 512≤t →
    (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) → 23∉P → 137∉P → 547∉P →
    (2^(2^t)+1).Prime → 2^(2^t)+1∉P →
    ¬((4∣t ∧ 13∈P) ∨ 6∣t ∨ 9∣t ∨ 14∣t ∨ 22∣t ∨ 5∣t ∨ (58∣t ∧ 13∈P) ∨ 69∣t) →
    let M:=2^t-1
    (2^M+1)*256*(∏q∈P,(q+1))=2^(M+1)*243*(∏q∈P,q) → t≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨B,compos⟩ ⟨C,primeCase⟩
  refine ⟨max 511 (max B C),?_⟩
  intro t Q _ qpr no23 no137 no547 E
  by_cases large : 512≤t
  · let F:=2^(2^t)+1
    by_cases fp : F.Prime
    · obtain ⟨_,_,desc⟩:=SevenFermatStrip.descend (by omega) qpr E fp
      have sub : Q.erase F⊆Q := Finset.erase_subset _ _
      have forbid := fun x : ℕ => fun h : x∉Q => fun hx : x∈Q.erase F => h (sub hx)
      have restricted : ¬((4∣t ∧ 13∈Q.erase F) ∨ 6∣t ∨ 9∣t ∨ 14∣t ∨ 22∣t ∨
          5∣t ∨ (58∣t ∧ 13∈Q.erase F) ∨ 69∣t) := by
        intro bad
        by_cases h5 : 5∣t
        · exact SevenFermatFive.composite (by omega) h5 qpr E fp
        apply SevenFermatRestrictions.composite large qpr ⟨no23,no137,no547⟩ E _ fp
        have lift13 : 13∈Q.erase F → 13∈Q := fun h => sub h
        tauto
      have lim:=primeCase t (Q.erase F) large (fun q h => qpr q (sub h))
        (forbid 23 no23) (forbid 137 no137) (forbid 547 no547) fp (Finset.notMem_erase _ _) restricted desc
      exact lim.trans ((le_max_right B C).trans (le_max_right _ _))
    · have data:=SevenFermatTwoSeeds.roots (by omega) qpr E fp
      have bound:=compos t Q large qpr no23 no137 no547 E data
      exact bound.trans ((le_max_left B C).trans (le_max_right _ _))
  · exact (show t≤511 by omega).trans (le_max_left _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1

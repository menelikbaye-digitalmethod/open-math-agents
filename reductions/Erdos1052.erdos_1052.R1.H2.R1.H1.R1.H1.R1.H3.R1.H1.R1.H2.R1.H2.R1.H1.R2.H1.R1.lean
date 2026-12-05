import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-! Let a be the exponent of 2 and U = 2^(a/4+1). If q+1 is a proper multiple of U
for a simple prime divisor q of n, then a/2 ≤ 2405. Following a larger prime that supplies q
preserves r+c=U*b with 0<c<b. Such a prime cannot divide either binary factor U*J+1,
since J+1<U. Its source must therefore divide 1+3^764.

H1 treats the boundary q=U−1. H2 asks for the prime-size bound when no q+1 is divisible by U.
The factorization uses IBaklanov's halves_prod from PR 48513 and the one-repeated-prime
balance and prime growth estimate from the merged ancestor reductions. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2 (halves_prod)

/-- Locate a source for the boundary prime 2^L−1 in the balance. -/
def H1 : Prop := ∀ L K M : ℕ, ∀ P : Finset ℕ, 11 ≤ L →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    ((2^L*(2^(L-1)-1)+1)*(2^L*(2^(L-1)+1)+1))*K*(∏ p ∈ P, (p+1)) = M*(∏ p ∈ P,p) →
    2^L-1 ∈ P → ∃ r ∈ P, 2^L-1 ≤ r ∧ r ∣ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ n → ¬ 2^(padicValNat 2 n/4+1) ∣ q+1) →
    ∀ p : ℕ, p.Prime → p ∣ (padicValNat 2 n / 2) →
      ¬ p^2 ∣ (padicValNat 2 n / 2) → p ≤ K

theorem excluded_half {U J r : ℕ} (large : 2 ≤ U) (short : J+1 < U)
    (window : ∃ b c : ℕ, 0<c ∧ c<b ∧ r+c=U*b) : ¬ r ∣ U*J+1 := by
  obtain ⟨b,c,cpos,cb,near⟩ := window
  rintro ⟨s,source⟩
  have spos : 0 < s := by
    by_contra! zero
    have s0 : s=0 := by omega
    simp [s0] at source
  have identity : U*(s*b) = U*J + (s*c+1) := by
    calc U*(s*b) = (r+c)*s := by rw [near]; ring
         _ = U*J + (s*c+1) := by rw [add_mul, ←source]; ring
  have divisible : U ∣ U*J+(s*c+1) := ⟨s*b,identity.symm⟩
  obtain ⟨d,hd⟩ := (Nat.dvd_add_iff_right (dvd_mul_right U J)).mpr divisible
  have sb : s*b=J+d := Nat.eq_of_mul_eq_mul_left (by omega : 0<U) (by rw [mul_add,identity,hd])
  have separated := Nat.mul_le_mul_left s (show c+1 ≤ b by omega)
  rw [Nat.mul_add,Nat.mul_one] at separated
  have dpos : 0<d := by
    by_contra! zero
    have d0 : d=0 := by omega
    simp [d0] at hd
  have growth : U+d ≤ U*d+1 := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 1 ≤ U by omega)
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    rw [hx,hy]
    nlinarith
  omega

/-- A proper multiple of U at q+1 forces a prime at least q from the other source. -/
theorem reach_other_seed {U A B M K : ℕ} {P : Finset ℕ}
    (large : 2 ≤ U) (smallA : A+1 < U) (smallB : B+1 < U)
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : ((U*A+1)*(U*B+1))*K*(∏ p ∈ P, (p+1)) = M*(∏ p ∈ P,p))
    {q : ℕ} (hq : q ∈ P) (divides : U ∣ q+1) (proper : U < q+1) :
    ∃ r ∈ P, q ≤ r ∧ r ∣ K := by
  classical
  let S := P.filter fun r => q ≤ r ∧ ∃ b c : ℕ, 0<c ∧ c<b ∧ r+c=U*b
  obtain ⟨b,hb⟩ := divides
  have b2 : 2 ≤ b := by
    by_contra! low
    interval_cases b <;> simp_all
  have start : q ∈ S := mem_filter.mpr ⟨hq,le_rfl,b,1,by decide,by omega,hb⟩
  let r := S.max' ⟨q,start⟩
  obtain ⟨hr,qr,window⟩ := mem_filter.mp (S.max'_mem ⟨q,start⟩)
  have rp := primes r hr
  have src : r ∣ M*(∏ p ∈ P,p) := (dvd_prod_of_mem (fun p : ℕ => p) hr).mul_left _
  rw [←balance] at src
  rcases rp.1.dvd_mul.mp src with seeds | shifted
  · rcases rp.1.dvd_mul.mp seeds with binary | other
    · exact False.elim ((rp.1.dvd_mul.mp binary).elim (excluded_half large smallA window)
        (excluded_half large smallB window))
    · exact ⟨r,hr,qr,other⟩
  · obtain ⟨p,hp,edge⟩ := (Prime.dvd_finsetProd_iff rp.1.prime _).mp shifted
    have twice := two_mul_le rp.1 rp.2 (primes p hp).1 (primes p hp).2 edge
    have rise : r < p := by have := rp.1.two_le; omega
    obtain ⟨k,hk⟩ := edge
    have k2 : 2 ≤ k := by
      by_contra! low
      interval_cases k <;> simp only [Nat.mul_zero, Nat.mul_one] at hk <;> omega
    obtain ⟨v,c,cpos,cv,near⟩ := window
    have next : p ∈ S := by
      refine mem_filter.mpr ⟨hp,qr.trans rise.le,k*v,k*c+1,by omega,?_,?_⟩
      · have sep := Nat.mul_le_mul_left k (show c+1 ≤ v by omega)
        rw [Nat.mul_add,Nat.mul_one] at sep
        omega
      · calc p+(k*c+1) = (p+1)+k*c := by ring
             _ = k*(r+c) := by rw [hk]; ring
             _ = U*(k*v) := by rw [near]; ring
    exact False.elim ((not_lt_of_ge (Finset.le_max' S p next)) rise)

/-- The parent balance, retaining the set of primes so an actual divisor of n can be followed. -/
theorem simple_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (e764 : n.factorization 3=764) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2^padicValNat 2 n+1)*(1+3^764)*(∏ p ∈ P, (p+1)) =
      (2^(padicValNat 2 n+1)*3^764)*(∏ p ∈ P, p) := by
  have d3 := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((single 3).mpr rfl).2.2
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) : n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have small := mt (pr.pow_dvd_iff_le_factorization h.2.ne').mpr
      (show ¬ p^2 ∣ n from fun hs => h3 ((single p).mp ⟨pr,h2,hs⟩))
    omega
  obtain ⟨pr,eq⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,h.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two,e764] at eq
  exact ⟨pr,eq⟩

theorem binary_halves {a : ℕ} (h4 : a%4=2) :
    let x := 2^(a/4); let U := 2^(a/4+1)
    (U*(x-1)+1)*(U*(x+1)+1) = 2^a+1 := by
  let m := a/2
  let x := 2^(a/4)
  let U := 2^(a/4+1)
  change (U*(x-1)+1)*(U*(x+1)+1) = 2^a+1
  have mform : m=2*(a/4)+1 := by dsimp [m]; omega
  have hm : Odd m := ⟨a/4,by omega⟩
  have mid : 2^m=U*x := by
    change 2^m=2^(a/4+1)*2^(a/4)
    rw [←pow_add]; congr 1; omega
  have smallPow : 2^((m+1)/2)=U := by
    change 2^((m+1)/2)=2^(a/4+1)
    congr 1; omega
  have xpos : 1≤x := Nat.succ_le_of_lt (pow_pos (by decide : 0<(2:ℕ)) _)
  have difference : U*(x-1)+U=U*x := by
    simpa [Nat.mul_add] using congrArg (fun t : ℕ => U*t) (Nat.sub_add_cancel xpos)
  have left : 2^m+1-2^((m+1)/2)=U*(x-1)+1 := by rw [mid,smallPow]; omega
  have right : 2^m+1+2^((m+1)/2)=U*(x+1)+1 := by rw [mid,smallPow]; ring
  have halves := halves_prod hm
  rwa [left,right,show 2*m=a by dsimp [m]; omega] at halves

theorem proper_shift_bound {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (e764 : n.factorization 3=764)
    (h4 : padicValNat 2 n%4=2) (prime : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3) (qd : q ∣ n)
    (shift : 2^(padicValNat 2 n/4+1) ∣ q+1) (proper : 2^(padicValNat 2 n/4+1)<q+1) :
    padicValNat 2 n/2 ≤ 2405 := by
  let a := padicValNat 2 n
  let x := 2^(a/4)
  let U := 2^(a/4+1)
  change a/2 ≤ 2405
  change a%4=2 at h4
  by_contra! high
  have x4 : 4 ≤ x := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤a/4 by omega)
  have uEq : U=x*2 := pow_succ 2 (a/4)
  obtain ⟨primes,balance⟩ := simple_balance h single e764
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  change (2^a+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = (2^(a+1)*3^764)*(∏ p ∈ P, p) at balance
  have qP : q∈P := by simp [P,Nat.mem_primeFactors,prime,q2,q3,qd,h.2.ne']
  have halves : (U*(x-1)+1)*(U*(x+1)+1)=2^a+1 := binary_halves h4
  rw [←halves] at balance
  obtain ⟨r,hr,qr,source⟩ := reach_other_seed (U:=U) (A:=x-1) (B:=x+1)
    (by omega) (by omega) (by omega) primes balance qP shift proper
  let C : ℕ := (1+3^764)/82
  have fact : 1+3^764=82*C := by decide +kernel
  have rle : r ≤ C := by
    rw [fact] at source
    rcases (primes r hr).1.dvd_mul.mp source with small | big
    · exact (Nat.le_of_dvd (by decide : 0<82) small).trans (by decide +kernel)
    · exact Nat.le_of_dvd (by decide +kernel : 0<C) big
  have twoU : 2*U ≤ q+1 := by
    obtain ⟨b,hb⟩ := shift
    change q+1=U*b at hb
    change U<q+1 at proper
    have b2 : 2≤b := by
      by_contra! low
      interval_cases b <;> simp only [Nat.mul_zero,Nat.mul_one] at hb <;> omega
    rw [hb,Nat.mul_comm 2 U]
    exact Nat.mul_le_mul_left U b2
  have stretch : (2:ℕ)^1205 ≤ 2*U := by
    have t := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1205≤a/4+2 by omega)
    simpa only [show a/4+2=(a/4+1)+1 by omega, pow_succ 2 (a/4+1), Nat.mul_comm, U] using t
  have limit : C+1 < 2^1205 := by decide +kernel
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  rintro terminal ⟨K, restricted⟩
  refine ⟨max 2407 K, ?_⟩
  intro n h single e764 h4 h12 sieve p prime divides once
  let a := padicValNat 2 n
  change a%4=2 at h4
  by_cases small : a/2 ≤ 2407
  · have positive : 0 < a/2 := by omega
    exact ((Nat.le_of_dvd positive divides).trans small).trans (le_max_left _ _)
  apply le_trans (restricted n h single e764 h4 h12 sieve ?_ p prime divides once) (le_max_right _ _)
  intro q qp q2 q3 qd shift
  let L := a/4+1
  let U := 2^L
  change U ∣ q+1 at shift
  have lower := Nat.le_of_dvd (Nat.succ_pos q) shift
  by_cases proper : U < q+1
  · have cutoff := proper_shift_bound h single e764 h4 qp q2 q3 qd shift proper
    exact small (cutoff.trans (by decide : 2405 ≤ 2407))
  have equality : q+1 = U := by omega
  have large : 1205 ≤ L := by dsimp [L]; omega
  obtain ⟨primes, balance⟩ := simple_balance h single e764
  let P := (n.primeFactors.erase 2).filter (fun t => t ∉ ({3} : Finset ℕ))
  have qP : q ∈ P := by simp [P,Nat.mem_primeFactors,qp,q2,q3,qd,h.2.ne']
  have root : 2^L-1 ∈ P := by change U-1 ∈ P; rwa [←equality, Nat.add_sub_cancel]
  change (2^a+1)*(1+3^764)*(∏ t ∈ P, (t+1)) = (2^(a+1)*3^764)*(∏ t ∈ P,t) at balance
  have halves := binary_halves h4
  rw [←halves] at balance
  have lhalf : L-1=a/4 := by simp [L]
  obtain ⟨r,hr,rising,source⟩ := terminal L (1+3^764) (2^(a+1)*3^764) P (by omega) primes
    (by simpa only [lhalf, L] using balance) root
  let C : ℕ := (1+3^764)/82
  have factor : 1+3^764=82*C := by decide +kernel
  rw [factor] at source
  have cap : r ≤ C := by
    rcases (primes r hr).1.dvd_mul.mp source with low | high
    · exact (Nat.le_of_dvd (by decide : 0 < 82) low).trans (by decide +kernel)
    · exact Nat.le_of_dvd (by decide +kernel : 0 < C) high
  have power : (2 : ℕ)^1205 ≤ 2^L := Nat.pow_le_pow_right (by decide) large
  have strict : C+1 < 2^1205 := by decide +kernel
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1

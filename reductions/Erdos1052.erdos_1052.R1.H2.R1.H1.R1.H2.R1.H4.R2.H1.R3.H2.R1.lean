import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3

/-!
This reduction restricts the exponent e of the only repeated odd prime, 257.
The odd part of 257^e+1 has only prime factors congruent to one modulo three.
A factor in the other residue class would give a repeated simple prime or
two distinct simple prime successors divisible by three. Modular powers and
short successor chains therefore exclude the listed dyadic levels of e.

The kernel balance, successor uniqueness and residue-prime lemmas are from
the imported reductions by adammcarter and earlier contributors. The modular
factors below can be checked by repeated squaring, independently of how they
were found. FactorDB supplied candidate divisors at indices through 17.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1

/-- Bound the binary exponent when the power of two dividing e is exactly 1024. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E → n.factorization 257 % 2048 = 1024 →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent at the remaining higher dyadic levels of e. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E → 524288 ∣ n.factorization 257 →
    padicValNat 2 (n.factorization 257) ∉ ({20,21,24,28,36}:Finset ℕ) →
    padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem prime2717908993 : Nat.Prime 2717908993 := by
  refine lucas_primality 2717908993 (5 : ZMod 2717908993) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2717908993 - 1 = 2^25*3^4 by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
private theorem prime66035122177 : Nat.Prime 66035122177 := by
  refine lucas_primality 66035122177 (5 : ZMod 66035122177) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 66035122177 - 1 = 2^29*3^1*41^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
private theorem prime53862253 : Nat.Prime 53862253 := by
  refine lucas_primality 53862253 (5 : ZMod 53862253) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 53862253 - 1 = 2^2*3^1*31^1*144791^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 144791)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem period (b a d t : ℕ) (ht : 1<t) (h : b^d%t=1) :
    b^a%t=b^(a%d)%t := by
  conv_lhs => rw [←Nat.mod_add_div a d,pow_add,pow_mul]
  rw [Nat.mul_mod,Nat.pow_mod (b^d) (a/d) t,h,one_pow,Nat.one_mod_eq_one.mpr (by omega),
    Nat.mul_one,Nat.mod_mod]

private lemma root_free {K : ℕ} {P : Finset ℕ} (hK : K%12=2) (h257 : ¬257∣K)
    (root : ∀ p, p.Prime → p≠2 → p≠257 → p∣K → p∈P)
    (sq : ∀ p, p.Prime → p≠2 → p≠257 → ¬p*p∣K)
    (uniq : ∀ p∈P, ∀ q∈P, 3∣p+1 → 3∣q+1 → p=q) :
    ∀ d : ℕ, d%2=1 → d%3=2 → ¬d∣K := by
  intro d hdo hdr hd
  obtain ⟨p,hp,hpd,hr⟩ := exists_prime_mod3 d hdr
  have hpK := hpd.trans hd
  have h2 : p≠2 := by intro h; subst p; omega
  have hp257 : p≠257 := fun h => h257 (h ▸ hpK)
  have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr h2.symm
  obtain ⟨s,hs⟩ := hcop.mul_dvd_of_dvd_of_dvd (show 2∣K by omega) hpK
  have h2p : (2*p)%3=1 := by rw [Nat.mul_mod,hr]
  have hmod : (2*p*s)%3=s%3 := by rw [Nat.mul_mod,h2p,one_mul,Nat.mod_mod]
  have hs3 : s%3=2 := by omega
  obtain ⟨q,hq,hqs,hq3⟩ := exists_prime_mod3 s hs3
  have hqK : q∣K := hs ▸ hqs.trans (dvd_mul_left ..)
  have hq2 : q≠2 := by
    rintro rfl
    obtain ⟨t,ht⟩ := hqs
    have hh : 4∣K := ⟨p*t,by rw [hs,ht];ring⟩
    omega
  have hq257 : q≠257 := fun h => h257 (h ▸ hqK)
  have e := uniq p (root p hp h2 hp257 hpK) q (root q hq hq2 hq257 hqK) (by omega) (by omega)
  subst q
  obtain ⟨t,ht⟩ := hqs
  exact sq p hp h2 hp257 ⟨2*t,by rw [hs,ht];ring⟩

private theorem dyadic {d k : ℕ}
    (h : (fun r : ℕ => r^2%d)^[k] (257%d)+1=d) : d ∣ 257^(2^k)+1 := by
  have it (j : ℕ) : (fun r : ℕ => r^2%d)^[j] (257%d)=257^(2^j)%d := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,←Nat.pow_mod,←pow_mul,←pow_succ]
  rw [it] at h
  have H := Nat.div_add_mod (257^(2^k)) d
  refine ⟨257^(2^k)/d+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]; omega

/-- Where the exponent has a tabulated dyadic part, no such number exists. -/
theorem excluded {n k t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (heven : Even (n.factorization 257))
    (ht : Odd t) (he : n.factorization 257=2^k*t)
    (hk : k∈({1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,20,21,24,28,36} : Finset ℕ)) : False := by
  let e := n.factorization 257
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by decide) hsimple
  have hK := prime_dvd_prime_pow (e:=e) hz
  obtain ⟨step,-,unique,-,-,-,kern,-⟩ := facts hP hK E
  let K := 1+257^e
  have hK12 : K%12=2 := by
    have he2 : e%2=0 := Nat.even_iff.mp heven
    dsimp only [K]
    rw [Nat.add_mod,period 257 e 2 12 (by decide) (by decide),he2]; decide
  have hnot : ¬257∣K := by
    have hepos := hz.factorization_pos_of_dvd hn.2.ne' hzn
    have hd : 257∣257^e := dvd_pow_self _ hepos.ne'
    dsimp only [K];omega
  have free := root_free hK12 hnot
    (fun p hp hp2 hp257 => kern p hp hp2 (by simpa using hp257))
    (fun p hp hp2 hp257 h => S_sq hP hK E hp hp2 (by simpa using hp257) ((h.mul_left _).mul_right _))
    (unique 3 (by decide) (by decide) (by decide))
  have layer (d : ℕ) (hr : (fun r : ℕ => r^2%d)^[k] (257%d)+1=d) : d∣K := by
    apply (dyadic hr).trans
    change 257^(2^k)+1 ∣ 1+257^(n.factorization 257)
    rw [he,Nat.add_comm 1,pow_mul]
    simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (257^(2^k)) 1
  have bad (d : ℕ) (ho : d%2=1) (hm : d%3=2)
      (hr : (fun r : ℕ => r^2%d)^[k] (257%d)+1=d) := free d ho hm (layer d hr)
  have collision (d p q : ℕ) (hpd : d.Prime) (hd2 : d≠2) (hdz : d≠257)
      (hpp : p.Prime) (hp2 : p≠2) (hpz : p≠257) (hp : p∣d+1)
      (hqq : q.Prime) (hq2 : q≠2) (hqz : q≠257) (hq : q∣d+1)
      (hmodp : 3∣p+1) (hmodq : 3∣q+1) (hne : p≠q)
      (hr : (fun r : ℕ => r^2%d)^[k] (257%d)+1=d) : False := by
    have hd := kern d hpd hd2 (by simpa using hdz) (layer d hr)
    have hpP := step p hpp hp2 (by simpa using hpz) d hd hp
    have hqP := step q hqq hq2 (by simpa using hqz) d hd hq
    exact hne (unique 3 (by decide) (by decide) (by decide) p hpP q hqP hmodp hmodq)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k
  · exact bad 5 (by decide) (by decide) (by decide +kernel)
  · exact bad 17 (by decide) (by decide) (by decide +kernel)
  · exact bad 1601 (by decide) (by decide) (by decide +kernel)
  · exact bad 25409 (by decide) (by decide) (by decide +kernel)
  · exact bad 65537 (by decide) (by decide) (by decide +kernel)
  · apply collision 769 5 11 <;> decide +kernel
  · exact bad 19978241 (by decide) (by decide) (by decide +kernel)
  · exact bad 25601 (by decide) (by decide) (by decide +kernel)
  · exact bad 40961 (by decide) (by decide) (by decide +kernel)
  · exact bad 114689 (by decide) (by decide) (by decide +kernel)
  · apply collision 319489 5 743 <;> first | decide +kernel | norm_num
  · exact bad 124665857 (by decide) (by decide) (by decide +kernel)
  · exact bad 163841 (by decide) (by decide) (by decide +kernel)
  · exact bad 11272193 (by decide) (by decide) (by decide +kernel)
  · apply collision 786433 11 35747 <;> first | decide +kernel | norm_num
  · exact bad 409993217 (by decide) (by decide) (by decide +kernel)

  · exact bad 26214401 (by decide) (by decide) (by decide +kernel)

  · exact bad 715128833 (by decide) (by decide) (by decide +kernel)

  · exact bad 10410262529 (by decide) (by decide) (by decide +kernel)

  · exact collision 2717908993 281 4793 prime2717908993 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · have hr := kern 66035122177 prime66035122177 (by decide) (by decide)
        (layer 66035122177 (by decide +kernel))
    have h1 := step 53862253 prime53862253 (by decide) (by decide) 66035122177 hr (by decide)
    have h2 := step 7417 (by norm_num) (by decide) (by decide) 53862253 h1 (by decide)
    have h3 := step 3709 (by norm_num) (by decide) (by decide) 7417 h2 (by decide)
    have hp := step 5 (by decide) (by decide) (by decide) 3709 h3 (by decide)
    have hq := step 53 (by decide) (by decide) (by decide) 3709 h3 (by decide)
    exact (by decide : (5:ℕ)≠53) (unique 3 (by decide) (by decide) (by decide) 5 hp 53 hq (by decide) (by decide))
  · exact bad 762236435955713 (by decide) (by decide) (by decide +kernel)

/-- Every even kernel exponent equals 1024 modulo 2048 or is divisible by 524288 with five further dyadic levels excluded. -/
theorem remaining {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (heven : Even (n.factorization 257)) :
    n.factorization 257%2048=1024 ∨
    (524288∣n.factorization 257 ∧
      padicValNat 2 (n.factorization 257)∉({20,21,24,28,36}:Finset ℕ)) := by
  let e := n.factorization 257
  let k := padicValNat 2 e
  let t := Nat.divMaxPow e 2
  have hz : Nat.Prime 257 := by norm_num
  have he0 : e≠0 := (hz.factorization_pos_of_dvd hn.2.ne' ((simple_of_unique_repeated hn.2.ne' hs).1)).ne'
  have he : e=2^k*t := (Nat.pow_padicValNat_mul_divMaxPow 2 e).symm
  have ht : Odd t := Nat.not_even_iff_odd.mp (fun hh => Nat.not_dvd_divMaxPow (by decide : 1<2) he0 (even_iff_two_dvd.mp hh))
  have hpos : 0<k := by
    by_contra! hk
    have hh : e=t := by simpa [show k=0 by omega] using he
    have hh' : Even e := heven
    exact (Nat.not_even_iff_odd.mpr ht) (hh ▸ hh')
  have banned := excluded hn hs heven ht he
  by_cases high : 19≤k
  · right
    constructor
    · change 2^19∣e
      rw [he]
      exact (pow_dvd_pow _ high).trans (dvd_mul_right ..)
    · intro h
      apply banned
      change k∈({20,21,24,28,36}:Finset ℕ) at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
      omega
  · have hk10 : k=10 := by
      by_contra hne
      apply banned
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    left
    change e%2048=1024
    rw [he,hk10]
    have hh := Nat.odd_iff.mp ht
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3.H2 := by
  intro compact deep E
  obtain ⟨A,hA⟩ := compact E
  obtain ⟨B,hB⟩ := deep E
  refine ⟨max A B,?_⟩
  intro n hn hs ha he hcap
  rcases remaining hn hs he with low | ⟨high,classes⟩
  · exact (hA n hn hs ha he hcap low).trans (Nat.le_max_left _ _)
  · exact (hB n hn hs ha he hcap high classes).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1

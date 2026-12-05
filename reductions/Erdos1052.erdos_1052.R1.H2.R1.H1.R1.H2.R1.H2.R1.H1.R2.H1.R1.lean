import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-!
In the sole repeated odd prime case with exponent four at five, exactly one
factor of five divides the binary component. Its other prime divisors must
all be one modulo three. Aurifeuillean factors then exclude two entire
residue classes of odd divisors of the binary exponent. This last argument
adapts the odd-exponent calculation of @leirosario97-debug and the factor
identities of @Progren. The analytic child isolates the contribution of 19.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1

namespace FiveBinary
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem period (b a d t : ℕ) (ht : 1<t) (h : b^d%t=1) :
    b^a%t=b^(a%d)%t := by
  conv_lhs => rw [←Nat.mod_add_div a d, pow_add, pow_mul]
  rw [Nat.mul_mod,Nat.pow_mod (b^d) (a/d) t,h,one_pow,
    Nat.one_mod_eq_one.mpr (by omega),Nat.mul_one,Nat.mod_mod]

theorem seed_once {a : ℕ} (ha' : a%4=2) (h5 : ¬5∣a) :
    5∣2^a+1 ∧ ¬25∣2^a+1 := by
  let x := 2^a+1
  have h5X : 5∣x := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp [x]
    rw [Nat.add_mod,period 2 a 4 5 (by decide) (by decide),ha']
    decide
  have h25 : ¬25∣x := by
    intro h
    have hzero := Nat.mod_eq_zero_of_dvd h
    change (2^a+1)%25=0 at hzero
    rw [Nat.add_mod,period 2 a 20 25 (by decide) (by decide)] at hzero
    have all : ∀ i : Fin 20, (2^(i:ℕ)%25+1%25)%25=0 → 5∣(i:ℕ) := by decide
    have := all ⟨a%20,Nat.mod_lt _ (by decide)⟩ hzero
    change 5∣a%20 at this
    omega
  exact ⟨h5X,h25⟩

theorem nonfive {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : padicValNat 2 n%4=2) (h5 : ¬5 ∣ padicValNat 2 n)
    (hq : q.Prime) (hq5 : q≠5) (hd : q∣2^padicValNat 2 n+1) : q%3=1 := by
  let a := padicValNat 2 n
  let x := 2^a+1
  have ha' : a%4=2 := ha
  have ha0 : 0<a := by omega
  have hX3 : x%3=2 := by
    dsimp [x]
    rw [Nat.add_mod,period 2 a 2 3 (by decide) (by decide),show a%2=0 by omega]
    decide
  obtain ⟨h5X,h25⟩ : 5∣x ∧ ¬25∣x := seed_once ha' h5
  have h2pf : 2 ∈ n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,Nat.factorization_def _ Nat.prime_two]
    omega
  have hXn : x∣2*n := by
    rw [←prod_eq_two_mul hn]
    have hsrc := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) h2pf
    simpa [x,a,Nat.factorization_def _ Nat.prime_two,Nat.add_comm] using hsrc
  have twoX : ¬2∣x := by
    have hpow : 2∣2^a := dvd_pow_self 2 ha0.ne'
    dsimp [x]; omega
  have simple {r : ℕ} (hr : r.Prime) (hr5 : r≠5) (hrd : r∣x) :
      r∈n.primeFactors ∧ n.factorization r=1 ∧ ¬ r^2∣x := by
    have hr2 : r≠2 := fun h => twoX (h ▸ hrd)
    have hcop := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
    have hv := hcop.dvd_of_dvd_mul_left (hrd.trans hXn)
    have hns : ¬r^2∣n := fun h => hr5 ((hS r).mp ⟨hr,hr2,h⟩)
    have hpos := hr.factorization_pos_of_dvd hn.2.ne' hv
    have hle := mt (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr hns
    refine ⟨Nat.mem_primeFactors.mpr ⟨hr,hv,hn.2.ne'⟩,by omega,?_⟩
    intro hh
    exact hns ((hcop.pow_left 2).dvd_of_dvd_mul_left (hh.trans hXn))
  have hqx : q∣x := hd
  have hq0 : q%3≠0 := by
    intro hh
    have h := (Nat.dvd_of_mod_eq_zero hh).trans hqx
    omega
  by_contra hbad
  have hq3 : q%3=2 := by omega
  obtain ⟨hqf,hqe,hq2x⟩ := simple hq hq5 hqx
  have hcop : Nat.Coprime 5 q := (Nat.coprime_primes (by decide) hq).mpr hq5.symm
  obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd h5X hqx
  have h5q : (5*q)%3=1 := by rw [Nat.mul_mod,hq3]
  have hmod : (5*q*k)%3=k%3 := by rw [Nat.mul_mod,h5q,one_mul,Nat.mod_mod]
  have hk3 : k%3=2 := by rw [←hmod,←hk]; exact hX3
  obtain ⟨r,hr,hrk,hr3⟩ := exists_prime_mod3 k hk3
  have hrx : r∣x := hk ▸ hrk.trans (dvd_mul_left _ _)
  have hr5 : r≠5 := by
    rintro rfl
    obtain ⟨t,ht⟩ := hrk
    exact h25 ⟨q*t,by rw [hk,ht]; ring⟩
  have hrq : r≠q := by
    rintro rfl
    obtain ⟨t,ht⟩ := hrk
    exact hq2x ⟨5*t,by rw [hk,ht]; ring⟩
  obtain ⟨hrf,hre,_⟩ := simple hr hr5 hrx
  have h9 : 3*3∣2*n := by
    rw [←prod_eq_two_mul hn,←Finset.mul_prod_erase _ _ hqf,
      ←Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hrq,hrf⟩),←mul_assoc]
    apply Dvd.dvd.mul_right (mul_dvd_mul (show 3∣1+q^n.factorization q by rw [hqe,pow_one]; omega)
      (show 3∣1+r^n.factorization r by rw [hre,pow_one]; omega))
  have nd : 3^2∣n := (show Nat.Coprime (3^2) 2 by decide).dvd_of_dvd_mul_left (by simpa using h9)
  have := (hS 3).mp ⟨by decide,by decide,nd⟩
  omega

theorem divisor {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : padicValNat 2 n%4=2) (h5 : ¬5 ∣ padicValNat 2 n)
    (hd : z∣2^padicValNat 2 n+1) (hz3 : z%3=2) : 5∣z := by
  obtain ⟨q,hq,hqz,hq3⟩ := exists_prime_mod3 _ hz3
  by_contra h
  have hne : q≠5 := fun heq => h (heq ▸ hqz)
  have := nonfive hn hS ha h5 hq hne (hqz.trans hd)
  omega
end FiveBinary

namespace NovemberFiveIndex

private lemma two_pow_mod3 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

private lemma two_pow_mod5 (n : ℕ) :
    2 ^ n % 5 = match n % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, Nat.add_mod]

private lemma aurifeuillean_prod (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) =
      2 ^ (2 * (2 * k + 1)) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [show 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 by omega]
  have hsq : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2d : (2 : ℤ) ^ (2 * (2 * k + 1)) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  linarith [hsq, h2d]

private theorem mod_of_dvd_two_mod_four {d m : ℕ} (hd : d ∣ m) (hd2 : d % 2 = 1) (hm : m % 4 = 2) :
    m % (2 * (2 * d)) = 2 * d := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k % 4 = 2 := by
    have h1 := Nat.mul_mod d k 4
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have hk4 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases hd4 with h | h <;> interval_cases hkk : k % 4 <;> simp_all
  have hd0 : 0 < d := by omega
  have hk' : k = 4 * (k / 4) + 2 := by omega
  rw [hk', show d * (4 * (k / 4) + 2) = 2 * d + 2 * (2 * d) * (k / 4) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]


private theorem aurif_witness {d : ℕ} (h8 : d%8=5 ∨ d%8=7) :
    ∃ p : ℕ, p.Prime ∧ p≠5 ∧ p%3=2 ∧ p ∣ 2^(2*d)+1 := by
  let k := d/2
  have hdk : d=2*k+1 := by dsimp [k]; omega
  let L := 2^(2*k+1)+1-2^(k+1)
  let M := 2^(2*k+1)+1+2^(k+1)
  have hprod : L*M=2^(2*d)+1 := by rw [hdk]; exact aurifeuillean_prod k
  have hle : 2^(k+1) ≤ 2^(2*k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2^(2*k+1)%3=2 := by rw [two_pow_mod3]; simp
  have hex : ∃ A : ℕ, A%3=2 ∧ ¬5∣A ∧ A∣L*M := by
    rcases h8 with hb | hb
    · have ht3 : 2^(k+1)%3=2 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hd5 : 2^(2*k+1)%5=2 := by
        rw [two_pow_mod5,show (2*k+1)%4=1 by omega]; rfl
      have ht5 : 2^(k+1)%5=3 := by
        rw [two_pow_mod5,show (k+1)%4=3 by omega]; rfl
      exact ⟨M,by dsimp [M]; omega,by dsimp [M]; omega,dvd_mul_left M L⟩
    · have ht3 : 2^(k+1)%3=1 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hd5 : 2^(2*k+1)%5=3 := by
        rw [two_pow_mod5,show (2*k+1)%4=3 by omega]; rfl
      have ht5 : 2^(k+1)%5=1 := by
        rw [two_pow_mod5,show (k+1)%4=0 by omega]; rfl
      exact ⟨L,by dsimp [L]; omega,by dsimp [L]; omega,dvd_mul_right L M⟩
  obtain ⟨A,hm,h5,hd⟩ := hex
  obtain ⟨p,hp,hpa,hp3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 A hm
  exact ⟨p,hp,fun eq => h5 (eq ▸ hpa),hp3,hpa.trans (hprod ▸ hd)⟩

theorem divisor_residue {a d : ℕ} (ha : a%4=2) (hd : d∣a) (ho : Odd d)
    (hseed : ∀ p : ℕ, p.Prime → p≠5 → p∣2^a+1 → p%3=1) :
    d%8=1 ∨ d%8=3 := by
  by_contra h
  have hodd := Nat.odd_iff.mp ho
  have hx : d%8=5 ∨ d%8=7 := by omega
  obtain ⟨p,hp,h5,h3,hpdiv⟩ := aurif_witness hx
  have he := mod_of_dvd_two_mod_four hd hodd ha
  have hk : a=(2*d)*(2*(a/(2*(2*d)))+1) := by
    calc
      a=a%(2*(2*d))+(2*(2*d))*(a/(2*(2*d))) := (Nat.mod_add_div ..).symm
      _=_ := by rw [he]; ring
  have hu : Odd (2*(a/(2*(2*d)))+1) := ⟨a/(2*(2*d)),by ring⟩
  have hb : 2^(2*d)+1 ∣ 2^a+1 := by
    rw [hk,pow_mul 2 (2*d) (2*(a/(2*(2*d)))+1)]
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2^(2*d)) 1
  have hnew := hseed p hp h5 (hpdiv.trans hb)
  omega

theorem unitary_divisor_residue {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : padicValNat 2 n%4=2) (h5 : ¬5∣padicValNat 2 n)
    (hd : d∣padicValNat 2 n) (ho : Odd d) : d%8=1 ∨ d%8=3 :=
  divisor_residue ha hd ho (fun _ hp hne hdiv => FiveBinary.nonfive hn hS ha h5 hp hne hdiv)
end NovemberFiveIndex

namespace FiveLedger
theorem value {x k : ℕ} (hx : x≠0) (hd : 5^k∣x) (hu : ¬5^(k+1)∣x) :
    x.factorization 5 = k := by
  have lo := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hx).mp hd
  have hi := mt ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hx).mpr hu
  omega
theorem remaining {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hx : 5 ∉ P)
    (E : (2^a+1)*626*∏ p ∈ P,(p+1) = 2^(a+1)*625*∏ p ∈ P,p)
    (hbin : (2^a+1).factorization 5=1) (h19 : 19∈P) (h79 : 79∈P) :
    ∑ p ∈ (P.erase 19).erase 79, (p+1).factorization 5 = 1 := by
  classical
  have h0 : (∏ p ∈ P,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hs : (∏ p ∈ P,(p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hfree : ¬5 ∣ ∏ p ∈ P,p := by
    intro h
    obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by decide : Nat.Prime 5)) _).mp h
    exact hx (((Nat.prime_dvd_prime_iff_eq (by decide) (hP p hp).1).mp hd) ▸ hp)
  have hp2 : ¬5 ∣ 2^(a+1) := fun h => (by decide : ¬5 ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide) h)
  have h := congrArg (fun z : ℕ => z.factorization 5) E
  rw [Nat.factorization_mul (by positivity) hs, Nat.factorization_mul (by positivity) (by decide),
    Nat.factorization_mul (by positivity) h0, Nat.factorization_mul (by positivity) (by decide)] at h
  simp only [Finsupp.add_apply, hbin, Nat.factorization_eq_zero_of_not_dvd hp2,
    Nat.factorization_eq_zero_of_not_dvd hfree,
    show (626:ℕ).factorization 5=0 by exact value (by decide) (by decide) (by decide), show (625:ℕ).factorization 5=4 by exact value (by decide) (by decide) (by decide)] at h
  rw [Nat.factorization_prod (fun p (_ : p∈P) => Nat.succ_ne_zero p), Finsupp.finsetSum_apply] at h
  have h79' : 79 ∈ P.erase 19 := Finset.mem_erase.mpr ⟨by decide,h79⟩
  have s1 := Finset.sum_erase_add P (fun p : ℕ => (p+1).factorization 5) h19
  have s2 := Finset.sum_erase_add (P.erase 19) (fun p : ℕ => (p+1).factorization 5) h79'
  try dsimp only at s1 s2
  simp only [show ((19:ℕ)+1).factorization 5=1 by exact value (by decide) (by decide) (by decide),
    show ((79:ℕ)+1).factorization 5=1 by exact value (by decide) (by decide) (by decide)] at s1 s2
  rw [← s1, ← s2] at h
  omega
end FiveLedger

/-- Abundance forces 19 in the sole repeated prime case with an unlifted binary factor of five. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n → 19 ∣ n

/-- Bound the exponent primes after the residue restriction and the five-adic count. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 5 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ d, d ∣ padicValNat 2 n → Odd d → d%8=1 ∨ d%8=3) →
    (∀ q, q.Prime → q≠5 → q∣2^padicValNat 2 n+1 → q%3=1) →
    (19 ∣ n ∧ ∑ p ∈ (((n.primeFactors.erase 2).filter (fun r => r ≠ 5)).erase 19).erase 79,
        (p+1).factorization 5 = 1) →
    ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  rintro analytic ⟨B,bound⟩
  refine ⟨B,?_⟩
  intro n hn hS he ha hbig hsieve h5 h27
  apply bound n hn hS he ha hbig hsieve h5 h27
  · exact fun _ hd ho => NovemberFiveIndex.unitary_divisor_residue hn hS ha h5 hd ho
  · exact fun _ hp hne hd => FiveBinary.nonfive hn hS ha h5 hp hne hd
  · have h19 := analytic n hn hS he ha hbig h5
    refine ⟨h19,?_⟩
    obtain ⟨hP,no5,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hS
    rw [he] at E
    obtain ⟨F1,_,_,_,_,_,F7,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 4) E
    have h313 := F7 313 (by norm_num) (by decide) (by decide) (by decide)
    have h157 := F1 157 (by norm_num) (by decide) (by decide) 313 h313 (by decide)
    have h79 := F1 79 (by norm_num) (by decide) (by decide) 157 h157 (by decide)
    have hx := FiveBinary.seed_once ha h5
    have hv := FiveLedger.value (by positivity : 2^padicValNat 2 n+1 ≠ 0)
      (k:=1) (by simpa only [pow_one] using hx.1) hx.2
    have h19p : 19 ∈ (n.primeFactors.erase 2).filter (fun r => ¬r∈({5}:Finset ℕ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
        ⟨by decide,h19,hn.2.ne'⟩⟩,by decide⟩
    simpa only [Finset.mem_singleton] using FiveLedger.remaining hP no5 E hv h19p h79
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1

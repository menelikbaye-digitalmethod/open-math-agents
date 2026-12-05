import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! The third prime divisor of the binary component at exponent 68 and its odd successors. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src fact2_eq fact_pos)

private theorem binaryPow {p : ℕ} (a : ZMod p) (e : ℕ) : a^e = npowBinRec e a := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem periodTests {p a d : ℕ}
    (factors : List ℕ) (hf : d.primeFactorsList = factors)
    (checks : ∀ r ∈ factors, npowBinRec (d / r) (a : ZMod p) ≠ 1) :
    ∀ r : ℕ, r.Prime → r ∣ d → d ≠ 0 → (a : ZMod p)^(d/r) ≠ 1 := by
  intro r hr hd hn
  rw [binaryPow]
  apply checks
  rw [← hf]
  exact Nat.mem_primeFactorsList'.2 ⟨hr,hd,hn⟩

/-- Wall's third prime divisor of 2^68+1, certified by Lucas' criterion with witness 15. -/
private theorem thirdPrime : Nat.Prime 2879347902817 := by
  apply lucas_primality _ 15
  · rw [binaryPow]
    decide +kernel
  · intro r hr hd
    exact periodTests (a:=15) [2,2,2,2,2,3,7,11,17,19,1205951]
      (by decide +kernel) (by decide +kernel) r hr hd (by decide)

private theorem order17 : orderOf (17 : ZMod 2879347902817) = 51416926836 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [binaryPow]
    decide +kernel
  · intro r hr hd
    exact periodTests (a:=17) [2,2,3,11,17,19,1205951] (by decide +kernel)
      (by decide +kernel) r hr hd (by decide)

private theorem order354689 : orderOf (354689 : ZMod 2879347902817) = 479891317136 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [binaryPow]
    decide +kernel
  · intro r hr hd
    exact periodTests (a:=354689) [2,2,2,2,7,11,17,19,1205951] (by decide +kernel)
      (by decide +kernel) r hr hd (by decide)

private theorem twoMem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors :=
  Nat.prime_two.mem_primeFactors (two_dvd_of_isUnitaryPerfect hn) hn.2.ne'

private theorem nextMem {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : q ≠ 2)
    (h : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors :=
  hq.mem_primeFactors ((cop2 hq h2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp h)) hn.2.ne'

private theorem oddStep {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p % 2 = 1)
    (hq : q.Prime) (h2 : q ≠ 2) (h : q ∣ 1+p) : q ∈ n.primeFactors :=
  nextMem hn hp hq h2 (h.trans (by
    simpa only [pow_one] using (one_add_pow_dvd_of_odd_mul (z := p) (e0 := 1) he)))

private theorem squareMem {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (he : n.factorization p % 2 = 0) : p ∈ S := by
  have hpos := fact_pos hp
  have prime := Nat.prime_of_mem_primeFactors hp
  exact (hS p).2 ⟨prime,h2,(prime.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩

private theorem thirdMem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4) (h17 : 17 ∣ padicValNat 2 n) :
    2879347902817 ∈ n.primeFactors := by
  apply nextMem hn (twoMem hn) thirdPrime (by decide)
  rw [fact2_eq]
  exact (show 2879347902817 ∣ 1 + (2:ℕ)^68 by decide).trans
    (one_add_pow_dvd_of_odd_mul (by omega))

/-- All odd prime divisors of a fourth power plus one are 1 modulo 8. -/
private theorem fourthResidue {x q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ x^4+1) : q % 8 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at hz
  have h4 : (x : ZMod q)^4 = -1 := eq_neg_of_add_eq_zero_left hz
  have h8 : (x : ZMod q)^8 = 1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,h4]; norm_num
  have hne : (x : ZMod q)^4 ≠ 1 := h4 ▸ ZMod.neg_one_ne_one
  have ho : orderOf (x : ZMod q) = 2^(2+1) := orderOf_eq_prime_pow (p := 2) (n := 2) hne h8
  have hnz : (x : ZMod q) ≠ 0 := by intro h; simp [h] at h8
  have hd8 := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hd8
  change 8 ∣ q-1 at hd8
  have := hq.two_le
  omega

/-- Retain the fourth-power residue condition in the parent's count of distinct seed primes. -/
private theorem seedCount {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : padicValNat 2 n % 8 = 4)
    (parity : ∀ q ∈ n.primeFactors, q%3=2 → n.factorization q%2=0) :
    padicValNat 17 (padicValNat 2 n)+1 ≤ (S.filter fun q => q%3=2 ∧ q%8=1).card := by
  let j := padicValNat 17 (padicValNat 2 n)
  obtain ⟨U,card,members⟩ := Erdos1052SeedAmplification.seed_has_distinct_primes
    (x:=16) (p:=17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) j
  have h17 : 17^j ∣ padicValNat 2 n := pow_padicValNat_dvd
  have h4 : 4 ∣ padicValNat 2 n := by omega
  obtain ⟨m,hm⟩ := ((by decide : Nat.Coprime 4 17).pow_right j).mul_dvd_of_dvd_of_dvd h4 h17
  have odd : Odd m := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨t,ht⟩
    have h8 : 8 ∣ padicValNat 2 n := ⟨17^j*t,by rw [hm,ht]; ring⟩
    omega
  have lift := odd.nat_add_dvd_pow_add_pow (16^(17^j) : ℕ) 1
  have eqn : ((16:ℕ)^(17^j))^m = 2^(padicValNat 2 n) := by
    rw [show (16:ℕ)=2^4 by decide,← pow_mul,← pow_mul,← mul_assoc,← hm]
  rw [one_pow,eqn] at lift
  change j+1 ≤ _
  rw [← card]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨prime,mod3,seed⟩ := members q hq
  have two : q ≠ 2 := by
    rintro rfl
    have ev : Even (16 ^ (17 ^ j) : ℕ) := (by decide : Even (16:ℕ)).pow_of_ne_zero (by positivity)
    have := Nat.not_even_iff_odd.mpr ev.add_one (even_iff_two_dvd.mpr seed)
    contradiction
  have mem := nextMem hn (twoMem hn) prime two (by simpa only [fact2_eq, Nat.add_comm 1] using seed.trans lift)
  have fourth : q ∣ (2 ^ (17^j))^4 + 1 := by
    rwa [← pow_mul,Nat.mul_comm, pow_mul,show (2:ℕ)^4=16 by decide]
  exact Finset.mem_filter.mpr ⟨squareMem hn hS mem two (parity q mem mod3),mod3,fourthResidue prime two fourth⟩
private theorem thirdBranches {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (parity : ∀ q ∈ n.primeFactors, q%3=2 → n.factorization q%2=0)
    (root : 2879347902817 ∈ n.primeFactors) (odd : n.factorization 2879347902817 % 2=1) :
    455341 ∈ n.primeFactors ∧ 3161749 ∈ n.primeFactors ∧ (455341 ∈ S ∨ 227671 ∈ S ∨ (149 ∈ S ∧ 191 ∈ S)) ∧ (3161749 ∈ S ∨ (5^4 ∣ n ∧ 5 ∈ S ∧ 12647 ∈ S)) := by
  have l := oddStep hn root odd (q:=455341) (by norm_num) (by decide) (by decide)
  have r := oddStep hn root odd (q:=3161749) (by norm_num) (by decide) (by decide)
  refine ⟨l,r,?_,?_⟩
  · by_cases le : n.factorization 455341 % 2 = 0
    · exact Or.inl (squareMem hn hS l (by decide) le)
    have m := oddStep hn l (by omega) (q:=227671) (by norm_num) (by decide) (by decide)
    by_cases me : n.factorization 227671 % 2 = 0
    · exact Or.inr (Or.inl (squareMem hn hS m (by decide) me))
    have a := oddStep hn m (by omega) (q:=149) (by norm_num) (by decide) (by decide)
    have b := oddStep hn m (by omega) (q:=191) (by norm_num) (by decide) (by decide)
    exact Or.inr (Or.inr ⟨squareMem hn hS a (by decide) (parity _ a (by decide)),
      squareMem hn hS b (by decide) (parity _ b (by decide))⟩)
  · by_cases re : n.factorization 3161749 % 2 = 0
    · exact Or.inl (squareMem hn hS r (by decide) re)
    have a := oddStep hn r (by omega) (q:=5) (by norm_num) (by decide) (by decide)
    have b := oddStep hn r (by omega) (q:=12647) (by norm_num) (by decide) (by decide)
    have h125 : 125 ∣ 1 + 3161749 ^ n.factorization 3161749 :=
      (show 125 ∣ 1 + 3161749 ^ 1 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=1) (by omega))
    have hd : 5^3 ∣ n := (by decide : Nat.Coprime 125 2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn r h125)
    have prime : Nat.Prime 5 := by decide
    have low := (prime.pow_dvd_iff_le_factorization hn.2.ne').1 hd
    have even := parity _ a (by decide)
    exact Or.inr ⟨(prime.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega),
      squareMem hn hS a (by decide) even,squareMem hn hS b (by decide) (parity _ b (by decide))⟩

private theorem twoExtra {n : ℕ} {S : Finset ℕ} (l : (455341 ∈ S ∨ 227671 ∈ S ∨ (149 ∈ S ∧ 191 ∈ S))) (r : (3161749 ∈ S ∨ (5^4 ∣ n ∧ 5 ∈ S ∧ 12647 ∈ S))) :
    (S.filter fun q => q%3=2 ∧ q%8=1).card + 2 ≤ S.card := by
  let L : Finset ℕ := {455341,227671,149,191}
  let R : Finset ℕ := {3161749,5,12647}
  have lex : ∃ x ∈ L, x ∈ S := by
    rcases l with h | h | ⟨h,_⟩
    · exact ⟨455341,by decide,h⟩
    · exact ⟨227671,by decide,h⟩
    · exact ⟨149,by decide,h⟩
  have rex : ∃ y ∈ R, y ∈ S := by
    rcases r with h | ⟨_,h,_⟩
    · exact ⟨3161749,by decide,h⟩
    · exact ⟨5,by decide,h⟩
  obtain ⟨x,hx,xs⟩ := lex
  obtain ⟨y,hy,ys⟩ := rex
  have hxy : x ≠ y := Finset.disjoint_left.mp (by decide : Disjoint L R) hx ∘ (fun h => h ▸ hy)
  have lx : ∀ x ∈ L, x%8 ≠ 1 := by decide
  have ry : ∀ y ∈ R, y%8 ≠ 1 := by decide
  have xo : x ∉ (S.filter fun q => q%3=2 ∧ q%8=1) := fun h => lx _ hx (Finset.mem_filter.mp h).2.2
  have yo : y ∉ (S.filter fun q => q%3=2 ∧ q%8=1) := fun h => ry _ hy (Finset.mem_filter.mp h).2.2
  have xi : x ∉ insert y (S.filter fun q => q%3=2 ∧ q%8=1) := by simp [hxy,xo]
  have sub : insert x (insert y (S.filter fun q => q%3=2 ∧ q%8=1)) ⊆ S :=
    Finset.insert_subset xs (Finset.insert_subset ys (Finset.filter_subset _ _))
  simpa only [Finset.card_insert_of_notMem xi,Finset.card_insert_of_notMem yo,Nat.add_assoc]
    using Finset.card_le_card sub

/-- The binary component supplies exactly one copy of the third prime, plus the copies in a. -/
private theorem thirdVal {a : ℕ} (ha : a%8=4) (h17 : 17 ∣ a) :
    padicValNat 2879347902817 (2^a+1) = 1 + padicValNat 2879347902817 a := by
  let : Fact (Nat.Prime 2879347902817) := ⟨thirdPrime⟩
  have initial : 2879347902817 ∣ (2:ℕ)^68+1 := by decide
  have val : padicValNat 2879347902817 ((2:ℕ)^68+1) = 1 := by
    have nz : (2:ℕ)^68+1 ≠ 0 := by decide
    have low := (padicValNat_dvd_iff_le (n:=1) nz).mp (by simpa only [pow_one] using initial)
    have high : ¬2 ≤ padicValNat 2879347902817 ((2:ℕ)^68+1) :=
      fun h => (by decide : ¬ (2879347902817:ℕ)^2 ∣ 2^68+1) ((padicValNat_dvd_iff_le nz).2 h)
    omega
  obtain ⟨m,hm⟩ : 68 ∣ a := by omega
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  have lte := padicValNat.pow_add_pow (p:=2879347902817) (x:=(2:ℕ)^68) (y:=1)
    (by decide) initial (by decide) odd
  rw [hm,pow_mul,padicValNat.mul (by decide) odd.pos.ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬(2879347902817:ℕ) ∣ 68),zero_add]
  simpa only [one_pow,val] using lte

private theorem onePlusNeZero (m : ℕ) : 1 + m ≠ 0 := by omega

set_option maxRecDepth 4096 in
private theorem thirdSupplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4) (h17 : 17 ∣ padicValNat 2 n)
    (he : n.factorization 2879347902817 % 2 = 0)
    (hv : padicValNat 2879347902817 (padicValNat 2 n) % 2 = 0) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 2879347902817 ∧
      Odd ((1 + q^n.factorization q).factorization 2879347902817) := by
  let f := fun q => (1 + q^n.factorization q).factorization 2879347902817
  have bal : n.factorization 2879347902817 = 1 + padicValNat 2879347902817 (padicValNat 2 n) +
      ∑ q ∈ n.primeFactors.erase 2, f q := by
    have eqn : n.factorization 2879347902817 = (2*n).factorization 2879347902817 := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2879347902817:ℕ) ∣ 2),zero_add]
    rw [eqn,← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Nat.factorization_prod (g:=fun p => 1+p^n.factorization p) (S:=n.primeFactors) (fun p _ => onePlusNeZero (p^n.factorization p)),Finsupp.finsetSum_apply,
      ← Finset.add_sum_erase _ _ (twoMem hn),fact2_eq,add_comm 1,Nat.factorization_def _ thirdPrime,
      thirdVal ha h17]
  have odd : Odd (∑ q ∈ n.primeFactors.erase 2, f q) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd f).mp odd).pos
  obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
  obtain ⟨h2,mem⟩ := Finset.mem_erase.mp hr
  refine ⟨q,mem,h2,?_,ho⟩
  rintro rfl
  have pos := fact_pos mem
  have dv := dvd_pow_self (2879347902817:ℕ) (show n.factorization 2879347902817 ≠ 0 by omega)
  have no : ¬2879347902817 ∣ 1 + 2879347902817^n.factorization 2879347902817 :=
    fun h => (by decide : ¬(2879347902817:ℕ) ∣ 1) ((Nat.dvd_add_iff_left dv).mpr h)
  exact ho.pos.ne' (Nat.factorization_eq_zero_of_not_dvd no)

private theorem supplierOrder {q e d : ℕ} (order : orderOf (q : ZMod 2879347902817) = d)
    (hd : 2879347902817 ∣ 1+q^e) : d ∣ 2*e ∧ ¬ d ∣ e := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hz
  have hm : (q : ZMod 2879347902817)^e = -1 := eq_neg_of_add_eq_zero_right hz
  rw [← order]
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,hm]
    norm_num
  · intro he
    exact (by decide : (-1 : ZMod 2879347902817) ≠ 1) (hm.symm.trans (orderOf_dvd_iff_pow_eq_one.mp he))

private theorem repeatedFromPower {n p q k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (parity : ∀ q ∈ n.primeFactors, q%3=2 → n.factorization q%2=0)
    (hp : p ∈ n.primeFactors) (he : n.factorization p % (2*k) = k)
    (prime : q.Prime) (two : q ≠ 2) (three : q%3=2) (hd : q ∣ 1+p^k) : q ∈ S := by
  have mem := nextMem hn hp prime two (hd.trans (one_add_pow_dvd_of_odd_mul he))
  exact squareMem hn hS mem two (parity q mem three)
/-- Even exponent at the third prime: an additional repeat and a parity obstruction on its suppliers. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    padicValNat 17 (padicValNat 2 n)+1 ≤ (S.filter fun q => q%3=2 ∧ q%8=1).card →
    n.factorization 2879347902817 % 2 = 0 → 2879347902817 ∈ S →
    (S.filter fun q => q%3=2 ∧ q%8=1).card + 1 ≤ S.card →
    (padicValNat 2879347902817 (padicValNat 2 n) % 2 = 1 ∨
      (n.factorization 17 % 51416926836 = 25708463418 ∧ 5 ∈ S ∧ 29 ∈ S) ∨
      (n.factorization 354689 % 479891317136 = 239945658568 ∧ 1553 ∈ S ∧ 7793 ∈ S) ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 354689 ∧ q ≠ 2879347902817 ∧
        Odd ((1+q^n.factorization q).factorization 2879347902817)) →
    padicValNat 2 n ≤ A

/-- Odd exponent: both successor chains contribute repeats outside the counted seed primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    padicValNat 17 (padicValNat 2 n)+1 ≤ (S.filter fun q => q%3=2 ∧ q%8=1).card →
    n.factorization 2879347902817 % 2 = 1 → 2879347902817 ∈ n.primeFactors →
    455341 ∈ n.primeFactors → 3161749 ∈ n.primeFactors →
    (455341 ∈ S ∨ 227671 ∈ S ∨ (149 ∈ S ∧ 191 ∈ S)) →
    (3161749 ∈ S ∨ (5^4 ∣ n ∧ 5 ∈ S ∧ 12647 ∈ S)) →
    (S.filter fun q => q%3=2 ∧ q%8=1).card + 2 ≤ S.card →
    padicValNat 2 n ≤ A

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  rintro ⟨A,evenBound⟩ ⟨B,oddBound⟩
  refine ⟨max A B,?_⟩
  intro n hn S hS _ _ three _even large simple parity seed card source ha mem17 h17 sqQ _ stages
  have counted := seedCount hn hS ha parity
  have root := thirdMem hn ha h17
  by_cases even : n.factorization 2879347902817 % 2 = 0
  · have rootRepeated := squareMem hn hS root (by decide) even
    have absent : 2879347902817 ∉ (S.filter fun q => q%3=2 ∧ q%8=1) :=
      fun h => (by decide : 2879347902817 % 3 ≠ 2) (Finset.mem_filter.mp h).2.1
    have extra := Finset.card_le_card (Finset.insert_subset rootRepeated (Finset.filter_subset _ _)
      : insert 2879347902817 (S.filter fun q => q%3=2 ∧ q%8=1) ⊆ S)
    rw [Finset.card_insert_of_notMem absent] at extra
    apply le_trans _ (le_max_left A B)
    apply evenBound n hn S hS three _even large simple parity seed card source ha mem17 h17 sqQ stages
      counted even rootRepeated extra
    by_cases hv : padicValNat 2879347902817 (padicValNat 2 n) % 2 = 0
    · obtain ⟨q,mem,q2,qr,odd⟩ := thirdSupplier hn ha h17 even hv
      have hd := (thirdPrime.dvd_iff_one_le_factorization (onePlusNeZero (q^n.factorization q))).2 odd.pos
      by_cases eq17 : q = 17
      · subst q
        obtain ⟨d,nd⟩ := supplierOrder order17 hd
        have rem : n.factorization 17 % 51416926836 = 25708463418 := by omega
        have he : n.factorization 17 % (2*2) = 2 := by omega
        exact Or.inr (Or.inl ⟨rem,
          repeatedFromPower hn hS parity mem he (by norm_num) (by decide) (by decide) (by decide),
          repeatedFromPower hn hS parity mem he (by norm_num) (by decide) (by decide) (by decide)⟩)
      by_cases eqQ : q = 354689
      · subst q
        obtain ⟨d,nd⟩ := supplierOrder order354689 hd
        have rem : n.factorization 354689 % 479891317136 = 239945658568 := by omega
        have he : n.factorization 354689 % (2*8) = 8 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨rem,
          repeatedFromPower hn hS parity mem he (by norm_num) (by decide) (by decide) (by decide),
          repeatedFromPower hn hS parity mem he (by norm_num) (by decide) (by decide) (by decide)⟩))
      exact Or.inr (Or.inr (Or.inr ⟨q,mem,q2,eq17,eqQ,qr,odd⟩))
    · exact Or.inl (by omega)
  · have odd : n.factorization 2879347902817 % 2 = 1 := by omega
    obtain ⟨lm,rm,l,r⟩ := thirdBranches hn hS parity root odd
    exact (oddBound n hn S hS three _even large simple parity seed card source ha mem17 h17 sqQ stages
      counted odd root lm rm l r (twoExtra l r)).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3

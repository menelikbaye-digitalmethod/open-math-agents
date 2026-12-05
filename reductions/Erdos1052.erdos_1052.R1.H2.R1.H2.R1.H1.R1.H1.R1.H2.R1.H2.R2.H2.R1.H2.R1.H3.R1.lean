import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-! Exact supplier multiplicities at 137089 in the sixth Fermat number branch. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3
-- Credit: @cbastean

/- Valuation constraints from the two prime divisors of the sixth Fermat number. -/
namespace FermatCollision
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem reduce_power {M : Type*} [Monoid M] (x : M) {k : ℕ} (hk : x^k=1) (e : ℕ) :
    x^e=x^(e%k) := by
  calc
    x^e = x^(k*(e/k)+e%k) := by rw [Nat.div_add_mod]
    _ = x^(e%k) := by rw [pow_add,pow_mul,hk,one_pow,one_mul]

theorem source64 {q e : ℕ} (h : e%128=64) (cycle : (q:ZMod 274177)^64 = -1) :
    274177 ∣ q^e+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have top : (q:ZMod 274177)^128=1 := by rw [show 128=64*2 by decide,pow_mul,cycle]; norm_num
  rw [reduce_power _ top,h,cycle,neg_add_cancel]

theorem unique {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pc : p.Coprime 2) (simple : ¬p^2 ∣ n)
    (qm : q ∈ n.primeFactors) (rm : r ∈ n.primeFactors)
    (hq : p ∣ q^n.factorization q+1) (hr : p ∣ r^n.factorization r+1) : q=r := by
  by_contra ne
  have sub : ({q,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · exact h ▸ qm
    · exact mem_singleton.mp h ▸ rm
  have ds := prod_dvd_prod_of_subset ({q,r} : Finset ℕ) n.primeFactors
    (fun i => 1+i^n.factorization i) sub
  rw [prod_pair ne,prod_eq_two_mul hn] at ds
  rw [add_comm] at hq hr
  apply simple
  apply (pc.pow_left 2).dvd_of_dvd_mul_left
  simpa [sq] using (mul_dvd_mul hq hr).trans ds

theorem exponent512 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 128=64) (simple : ¬274177^2 ∣ n)
    (bn : 137089 ∣ n) (e64 : 64 ∣ n.factorization 137089)
    (e256 : n.factorization 137089%256≠128) (e512 : n.factorization 137089%512≠256) :
    512 ∣ n.factorization 137089 := by
  rw [←Nat.factorization_def n Nat.prime_two] at ha
  have tm : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),hn.2.ne'⟩
  have bm : 137089 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num1,bn,hn.2.ne'⟩
  have collision : n.factorization 137089%128≠64 := by
    intro h
    have clash := unique hn (by decide : Nat.Coprime 274177 2) simple tm bm
      (source64 ha (by decide +kernel)) (source64 h (by decide +kernel))
    omega
  omega

set_option maxRecDepth 6000 in
/-- The large Fermat factor could supply 137089 only at the excluded residue 64 modulo 128. -/
theorem large_source {e : ℕ} (hm : 137089 ∣ 67280421310721^e+1) : e%128=64 := by
  let q := (67280421310721 : ZMod 137089)
  have eq : q^e=-1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hm
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  let x := q^1071
  have residue : x=(52036:ZMod 137089) := by decide +kernel
  have half : x^64=-1 := by rw [residue]; decide +kernel
  have ht : x^128=1 := by rw [show 128=64*2 by decide,pow_mul,half]; norm_num
  have ht2 : x^e=-1 := by
    change (q^1071)^e=_
    rw [←pow_mul,mul_comm,pow_mul,eq]
    decide +kernel
  have ord : orderOf x=128 :=
    orderOf_eq_prime_pow (p:=2) (n:=6) (by change x^64≠1; rw [half]; decide) ht
  have hpow : x^(e+64)=1 := by rw [pow_add,ht2,half]; norm_num
  have dvd := orderOf_dvd_of_pow_eq_one hpow
  rw [ord] at dvd
  omega

private theorem swap_powers {M : Type*} [Monoid M] (x : M) (i j : ℕ) :
    (x^i)^j=(x^j)^i := by rw [←pow_mul,←pow_mul,mul_comm i j]

set_option maxRecDepth 6000 in
/-- The binary component cannot supply 137089 at a multiple of 64. -/
theorem binary_nonsource {a : ℕ} (ha : 64∣a) : ¬137089 ∣ 2^a+1 := by
  rintro h
  have eq : (2:ZMod 137089)^a=-1 := by
    have hv := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hv
    exact eq_neg_of_add_eq_zero_left hv
  obtain ⟨v,rfl⟩ := ha
  have one : ((2:ZMod 137089)^64)^1071=1 := by decide +kernel
  have bad : (1:ZMod 137089)=(-1)^1071 := calc
    _ = (((2:ZMod 137089)^64)^1071)^v := by rw [one,one_pow]
    _ = ((2:ZMod 137089)^(64*v))^1071 := by
      rw [pow_mul (2:ZMod 137089) 64 v]
      exact swap_powers _ 1071 v
    _ = _ := by rw [eq]
  exact (by decide +kernel : (1:ZMod 137089)≠(-1)^1071) bad

end FermatCollision

/- Remove the known sources from the exact valuation balance at 137089. -/
namespace FermatCollision
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)



theorem exact_budget {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (floor : ∀ z∈S, 25000≤z)
    (ha : padicValNat 2 n%128=64) (simple : ¬274177^2∣n)
    (big : n.factorization 67280421310721%128≠64) :
    n.factorization 137089 = 1 + ∑ q∈(n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)), ((1+q^n.factorization q).factorization 137089) := by
  rw [←Nat.factorization_def n Nat.prime_two] at ha
  have tn : 2∣n := Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0)
  have tm : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,tn,hn.2.ne'⟩
  have ao := source64 (q:=2) ha (by decide +kernel)
  have known : 274177 ∣ n := by
    apply (show Nat.Coprime 274177 2 by decide).dvd_of_dvd_mul_left
    rw [←prod_eq_two_mul hn]
    exact (show 274177 ∣ 1+2^n.factorization 2 by simpa only [add_comm] using ao).trans
      (dvd_prod_of_mem _ tm)
  have ap : Nat.Prime 274177 := by norm_num1
  have am : 274177 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨ap,known,hn.2.ne'⟩
  have ae : n.factorization 274177=1 := by
    have lo := ap.factorization_pos_of_dvd hn.2.ne' known
    have hi := mt (ap.pow_dvd_iff_le_factorization hn.2.ne').mpr simple
    omega
  have wa : ((1+274177^n.factorization 274177).factorization 137089)=1 := by
    rw [ae,pow_one]
    have p : Nat.Prime 137089 := by norm_num1
    have lo := p.factorization_pos_of_dvd (by decide : 1+274177≠0) (by decide : 137089∣1+274177)
    have hi := mt (p.pow_dvd_iff_le_factorization (by decide : 1+274177≠0)).mpr
      (by decide : ¬137089^2∣1+274177)
    omega
  have sum_all : (∑ q ∈ n.primeFactors, ((1+q^n.factorization q).factorization 137089))=n.factorization 137089 := by
    rw [←Nat.factorization_prod_apply (fun q _ => by omega),prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_lt (by decide : 2<137089),zero_add]
  have sub : (n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)) ⊆ n.primeFactors.erase 274177 := by
    intro q qm
    obtain ⟨hq,_,_,hne,_,_⟩ := mem_filter.mp qm
    exact mem_erase.mpr ⟨hne,hq⟩
  have rest : (∑ q ∈ (n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)),((1+q^n.factorization q).factorization 137089)) = ∑ q ∈ n.primeFactors.erase 274177,((1+q^n.factorization q).factorization 137089) := by
    apply sum_subset sub
    intro q qm no
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hit
    obtain ⟨hne,hq⟩ := mem_erase.mp qm
    have qprime := Nat.prime_of_mem_primeFactors hq
    have qn := Nat.dvd_of_mem_primeFactors hq
    have qt : q≠2 := by
      rintro rfl
      apply binary_nonsource (show 64∣n.factorization 2 by omega)
      simpa only [add_comm] using hit
    have qB : q≠137089 := by
      rintro rfl
      have pos := qprime.factorization_pos_of_dvd hn.2.ne' qn
      have two : 137089 ∣ 1 := (Nat.dvd_add_iff_left (dvd_pow_self 137089 pos.ne')).mpr hit
      norm_num at two
    have qF : q≠67280421310721 := by
      rintro rfl
      exact big (large_source (by simpa only [add_comm] using hit))
    have large : 25000≤q := by
      by_contra! small
      have out : q∉S := fun h => (not_le.mpr small) (floor q h)
      have lo := qprime.factorization_pos_of_dvd hn.2.ne' qn
      have hi : ¬2≤n.factorization q := fun h => out ((hS q).mpr
        ⟨qprime,qt,(qprime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
      rw [show n.factorization q=1 by omega,pow_one] at hit
      have le := Nat.le_of_dvd (by omega : 0<1+q) hit
      omega
    exact no (mem_filter.mpr ⟨hq,large,qB,hne,qF,hit⟩)
  rw [←sum_all,←add_sum_erase _ _ am,wa,rest]

/-- A large individual contribution or at least 511 different external sources are necessary. -/
theorem many_or_square {n : ℕ} (positive : 0 < n.factorization 137089)
    (multiple : 512 ∣ n.factorization 137089)
    (budget : n.factorization 137089=1+∑ q∈(n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)),((1+q^n.factorization q).factorization 137089)) :
    511 ≤ ((n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q))).card ∨ ∃ q ∈ (n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)), 137089^2 ∣ 1+q^n.factorization q := by
  by_cases h : ∃ q ∈ (n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)), 137089^2 ∣ 1+q^n.factorization q
  · exact Or.inr h
  left
  have prime : Nat.Prime 137089 := by norm_num1
  have single (q : ℕ) (qm : q ∈ (n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q))) : ((1+q^n.factorization q).factorization 137089) ≤ 1 := by
    have no : ¬137089^2 ∣ 1+q^n.factorization q := fun hq => h ⟨q,qm,hq⟩
    have less := mt (prime.pow_dvd_iff_le_factorization (by omega : 1+q^n.factorization q≠0)).mpr no
    omega
  have total : (∑ q∈(n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)),((1+q^n.factorization q).factorization 137089))≤((n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q))).card := calc
    _ ≤ ∑ _q∈(n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)), 1 := sum_le_sum single
    _ = _ := by simp
  have atLeast := Nat.le_of_dvd positive multiple
  omega

end FermatCollision

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
open FermatCollision

/-- The residual valuation is supplied by at least 511 distinct external prime divisors. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    64 ∣ n.factorization 137089 → n.factorization 137089 % 512 ≠ 256 →
    512 ∣ n.factorization 137089 →
    n.factorization 137089 = 1 + ∑ q ∈ (n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)), ((1+q^n.factorization q).factorization 137089) →
    511 ≤ ((n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q))).card → padicValNat 2 n ≤ A

/-- One external prime-power component is divisible by the square of 137089 after adding one. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    64 ∣ n.factorization 137089 → n.factorization 137089 % 512 ≠ 256 →
    512 ∣ n.factorization 137089 →
    n.factorization 137089 = 1 + ∑ q ∈ (n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)), ((1+q^n.factorization q).factorization 137089) →
    (∃ q ∈ (n.primeFactors.filter (fun q => 25000 ≤ q ∧ q≠137089 ∧ q≠274177 ∧ q≠67280421310721 ∧ 137089 ∣ 1+q^n.factorization q)), 137089^2 ∣ 1+q^n.factorization q) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn nonsq S hS floor0 product four n3 n5 n7 n19 envelope sixteen miss32 n31 small n223 n607 n3967 low mass floor no8191 n7933 simple7933 ha ds bigS either size big8 big32 big128 notA bS b4 b8 b32 b256 b64 b512
  have simple : ¬274177^2 ∣ n := fun h => notA ((hS 274177).mpr ⟨by norm_num1,by decide,h⟩)
  obtain ⟨pb,_,sq⟩ := (hS 137089).mp bS
  have bn : 137089 ∣ n := (dvd_pow_self 137089 (by decide : (2:ℕ)≠0)).trans sq
  have power := exponent512 hn ha simple bn b64 b256 b512
  have budget := exact_budget hn hS floor ha simple big128
  rcases many_or_square (pb.factorization_pos_of_dvd hn.2.ne' bn) power budget with many | square
  · exact (hA n hn nonsq S hS floor0 product four n3 n5 n7 n19 envelope sixteen miss32 n31 small n223 n607 n3967 low mass floor no8191 n7933 simple7933 ha ds bigS either size big8 big32 big128 notA bS b4 b8 b32 b256 b64 b512 power budget many).trans (le_max_left _ _)
  · exact (hB n hn nonsq S hS floor0 product four n3 n5 n7 n19 envelope sixteen miss32 n31 small n223 n607 n3967 low mass floor no8191 n7933 simple7933 ha ds bigS either size big8 big32 big128 notA bS b4 b8 b32 b256 b64 b512 power budget square).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Let Q = 67280421310721, the large prime factor of the sixth Fermat number.
The dyadic shift contributes exactly once at Q. None of the three repeated
odd primes can contribute: for each possible p, its shift divisible by Q
would also have a forbidden prime divisor. Hence at least 255 copies of Q
come from shifts of primes occurring just once. An odd contribution supplies
a prime 3 modulo 4 and forces another, larger simple prime above it.

At B = 274177 the binary contribution is also exactly one: if B divided
a/64 then 9335178497, a prime congruent to 2 modulo 3, would divide the
binary shift and would have to repeat. At p the binary contribution is zero.
No repeated odd component supplies either of these primes. An explicit
sieve on p's exponent forces a multiple of 64, of 128 when p is 3391,
and of 256 when p is 3769. In the last case a Lucas certificate proves
primality of (3769^16+1)/2, whose successor is divisible by 37.

The two remaining estimates concern disjoint kinds of supplier. Beyond a
dyadic threshold, rule out a single shift divisible by Q^16, and bound the
number of different shifts with valuation between 1 and 15. The thresholds
need not agree. The LTE calculation and product balance below are adapted
from the merged sibling reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R2. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 facts prod_eq_two_mul two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
  (component_factor prime_67280421310721 repeated_of_seed_mod_three)

lemma order_transfer {L x e w k r : ℕ} {y : ZMod L}
    (nontriv : (1 : ZMod L) ≠ -1) (hw : 0<w) (hk : Odd k)
    (base : (x : ZMod L)^k = y) (half : y^w = -1)
    (tests : ∀ l : ℕ, l.Prime → l∣2*w → y^(2*w/l) ≠ 1)
    (target : (x : ZMod r)^w = -1) (dvd : L∣x^e+1) : r∣x^e+1 := by
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at dvd
  have neg : (x : ZMod L)^e = -1 := by linear_combination dvd
  have neg' : y^e = -1 := by
    rw [←base,←pow_mul,Nat.mul_comm k e,pow_mul,neg,hk.neg_one_pow]
  have order : orderOf y = 2*w := orderOf_eq_of_pow_and_pow_div_prime (by omega)
    (by rw [two_mul,pow_add,half]; norm_num) tests
  have divides : 2*w∣2*e := order ▸ orderOf_dvd_of_pow_eq_one
    (show y^(2*e)=1 by rw [two_mul,pow_add,neg']; norm_num)
  obtain ⟨t,ht⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) divides
  have odd : Odd t := by
    rcases Nat.even_or_odd t with even|odd
    · rw [ht,pow_mul,half,even.neg_one_pow] at neg'
      exact (nontriv neg').elim
    · exact odd
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
    ht,pow_mul,target,odd.neg_one_pow,neg_add_cancel]

lemma prime_of_two_power {l v : ℕ} (hl : l.Prime) (h : l ∣ 2^v) : l = 2 :=
  (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h)

theorem forbidden_3331 {e : ℕ} (h : 67280421310721 ∣ 3331^e+1) : 257 ∣ 3331^e+1 := by
  apply order_transfer (L:=67280421310721) (w:=128) (k:=52562829149) (y:=137438953504)
    (by decide) (by decide) (by decide) (by reduce_mod_char) (by reduce_mod_char) _ (by reduce_mod_char) h
  intro l hl hd
  have eq := prime_of_two_power (v:=8) hl (by simpa using hd)
  subst l
  reduce_mod_char
  decide

theorem forbidden_3391 {e : ℕ} (h : 67280421310721 ∣ 3391^e+1) : 240641 ∣ 3391^e+1 := by
  apply order_transfer (L:=67280421310721) (w:=30080) (k:=1118358067) (y:=41501024235364)
    (by decide) (by decide) (by decide) (by reduce_mod_char) (by reduce_mod_char) _ (by reduce_mod_char) h
  intro l hl hd
  change l ∣ 2^8*5*47 at hd
  rcases hl.dvd_mul.mp hd with h25 | h47
  · rcases hl.dvd_mul.mp h25 with h2 | h5
    · have eq := prime_of_two_power hl h2
      subst l
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 5)).mp h5
      subst l
      reduce_mod_char
      decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 47)).mp h47
    subst l
    reduce_mod_char
    decide

theorem forbidden_3709 {e : ℕ} (h : 67280421310721 ∣ 3709^e+1) : 257 ∣ 3709^e+1 := by
  apply order_transfer (L:=67280421310721) (w:=32) (k:=262814145745) (y:=66229164727741)
    (by decide) (by decide) (by decide) (by reduce_mod_char) (by reduce_mod_char) _ (by reduce_mod_char) h
  intro l hl hd
  have eq := prime_of_two_power (v:=6) hl (by simpa using hd)
  subst l
  reduce_mod_char
  decide

theorem forbidden_3769 {e : ℕ} (h : 67280421310721 ∣ 3769^e+1) : 14081 ∣ 3769^e+1 := by
  apply order_transfer (L:=67280421310721) (w:=64) (k:=262814145745) (y:=67280421310689)
    (by decide) (by decide) (by decide) (by reduce_mod_char) (by reduce_mod_char) _ (by reduce_mod_char) h
  intro l hl hd
  have eq := prime_of_two_power (v:=7) hl (by simpa using hd)
  subst l
  reduce_mod_char
  decide

lemma small_fermat_certificates {p e : ℕ} (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769)
    (hit : 274177∣p^e+1) :
    449∣p^e+1 ∨ 769∣p^e+1 ∨ 9857∣p^e+1 ∨ 641∣p^e+1 := by
  rcases pc with rfl|rfl|rfl|rfl
  · left
    apply order_transfer (w:=32) (k:=1071) (y:=68812) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by reduce_mod_char) _ (by reduce_mod_char) hit
    intro l prime div
    have eq := prime_of_two_power (v:=6) prime (by simpa using div)
    subst l
    reduce_mod_char
    decide
  · right; left
    apply order_transfer (w:=384) (k:=357) (y:=136450) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by reduce_mod_char) _ (by reduce_mod_char) hit
    intro l prime div
    change l∣2^8*3 at div
    rcases prime.dvd_mul.mp div with d|d
    · have eq := prime_of_two_power prime d
      subst l
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 3)).mp d
      subst l
      reduce_mod_char
      decide
  · right; right; left
    apply order_transfer (w:=448) (k:=1) (y:=3709) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by reduce_mod_char) _ (by reduce_mod_char) hit
    intro l prime div
    change l∣2^7*7 at div
    rcases prime.dvd_mul.mp div with d|d
    · have eq := prime_of_two_power prime d
      subst l
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 7)).mp d
      subst l
      reduce_mod_char
      decide
  · right; right; right
    apply order_transfer (w:=32) (k:=1071) (y:=274173) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by reduce_mod_char) _ (by reduce_mod_char) hit
    intro l prime div
    have eq := prime_of_two_power (v:=6) prime (by simpa using div)
    subst l
    reduce_mod_char
    decide

/-- The common product calculation works at any odd prime excluded from the
shifts of the repeated odd components. -/
lemma simple_balance {L n : ℕ} {S : Finset ℕ} (prime : L.Prime) (odd : ¬ L∣2)
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2∣n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (no : ∀ r∈S, ¬ L∣r^n.factorization r+1) :
    (∑ r∈(n.primeFactors.erase 2).filter (fun r => n.factorization r=1),
      (r+1).factorization L) + padicValNat L (2^padicValNat 2 n+1) = n.factorization L := by
  classical
  haveI : Fact L.Prime := ⟨prime⟩
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have he := Finset.mul_prod_erase n.primeFactors (fun r => 1+r^n.factorization r) two
  rw [prod_eq_two_mul hn,Nat.factorization_def n Nat.prime_two] at he
  let T := ∏ r∈n.primeFactors.erase 2, (1+r^n.factorization r)
  have nz : T≠0 := (Finset.prod_pos (fun r _ => by positivity) : 0<T).ne'
  have eq : (1+2^padicValNat 2 n)*T = 2*n := he
  have vf := congrArg (padicValNat L) eq
  change padicValNat L ((1+2^padicValNat 2 n)*T) = padicValNat L (2*n) at vf
  rw [padicValNat.mul (by positivity) nz,padicValNat.mul (by decide) hn.2.ne',
    padicValNat.eq_zero_of_not_dvd odd,zero_add,add_comm 1] at vf
  have tail : T.factorization L = ∑ r∈(n.primeFactors.erase 2).filter
      (fun r => n.factorization r=1), (r+1).factorization L := by
    dsimp only [T]
    rw [Nat.factorization_prod_apply (fun r _ => Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one _)),
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨r2,rm⟩ := Finset.mem_erase.mp hr
    obtain ⟨rp,rn,_⟩ := Nat.mem_primeFactors.mp rm
    by_cases simple : n.factorization r=1
    · simp [simple,Nat.add_comm]
    · have pos := rp.factorization_pos_of_dvd hn.2.ne' rn
      have rs := (hs r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr
        (by clear * - pos simple; omega)⟩
      rw [if_neg simple,Nat.factorization_eq_zero_of_not_dvd (by simpa [Nat.add_comm] using no r rs)]
  rw [←tail,Nat.factorization_def T prime,Nat.factorization_def n prime,add_comm]
  exact vf

theorem second_shift_ledger {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (shape : S={p,274177,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769)
    (ha : padicValNat 2 n%128=64) (qe : 256∣n.factorization 67280421310721)
    (small : ∀ r : ℕ, r.Prime → r∣n → r<1899 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=991 ∨ r=1783) :
    (∑ r∈(n.primeFactors.erase 2).filter (fun r => n.factorization r=1),
      (r+1).factorization 274177) + (1+padicValNat 274177 (padicValNat 2 n/64))
      = n.factorization 274177 := by
  have different : (-1 : ZMod 274177)≠1 := by decide
  have prime : Nat.Prime 274177 := by norm_num
  haveI : Fact (Nat.Prime 274177) := ⟨prime⟩
  have h2 : 2∣n := dvd_of_one_le_padicValNat (by clear * - ha; omega : 1≤padicValNat 2 n)
  have pm : p∈S := by simp [shape]
  obtain ⟨pp,_,p2⟩ := (hs p).mp pm
  have pn := (dvd_pow_self p (by decide : 2≠0)).trans p2
  have banned {r : ℕ} (rp : r.Prime) (rn : r∣n) (rc : r=449 ∨ r=769 ∨ r=641 ∨ r=53) : False := by
    rcases rc with rfl|rfl|rfl|rfl <;> have h := small _ rp rn (by decide) <;> norm_num at h
  have pNo : ¬274177∣p^n.factorization p+1 := by
    intro hit
    have into {r : ℕ} (rp : r.Prime) (r2 : ¬r∣2) (h : r∣p^n.factorization p+1) :=
      component_factor hn pp pn rp r2 h
    rcases small_fermat_certificates pc hit with a|a|a|a
    · have rp : Nat.Prime 449 := by norm_num
      exact banned rp (into rp (by decide) a) (Or.inl rfl)
    · have rp : Nat.Prime 769 := by norm_num
      exact banned rp (into rp (by decide) a) (Or.inr (Or.inl rfl))
    · have rp : Nat.Prime 9857 := by norm_num
      have rn := into rp (by decide) a
      have noMem : 9857∉S := by rcases pc with rfl|rfl|rfl|rfl <;> rw [shape] <;> decide
      have one : n.factorization 9857=1 := by
        have pos := rp.factorization_pos_of_dvd hn.2.ne' rn
        have hi : ¬ (2 ≤ n.factorization 9857) := fun e =>
          noMem ((hs _).mpr ⟨rp,by decide,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr e⟩)
        clear * - pos hi
        omega
      have forced := component_factor hn rp rn (by decide : Nat.Prime 53) (by decide)
        (show 53∣9857^n.factorization 9857+1 by rw [one]; decide)
      exact banned (by decide) forced (Or.inr (Or.inr (Or.inr rfl)))
    · have rp : Nat.Prime 641 := by norm_num
      exact banned rp (into rp (by decide) a) (Or.inr (Or.inr (Or.inl rfl)))
  have qNo : ¬274177∣67280421310721^n.factorization 67280421310721+1 := by
    intro hit
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hit
    have neg : (67280421310721 : ZMod 274177)^n.factorization 67280421310721 = -1 := by linear_combination hit
    obtain ⟨d,ed⟩ := qe
    have eq : n.factorization 67280421310721*1071=274176*d := by clear * - ed; omega
    have fermat : (67280421310721 : ZMod 274177)^274176=1 := by reduce_mod_char
    have wrong : (-1 : ZMod 274177)^1071=1 := by
      rw [←neg,←pow_mul,eq,pow_mul,fermat,one_pow]
    rw [(by decide : Odd 1071).neg_one_pow] at wrong
    exact different wrong
  have bn := (hs 274177).mp (by simp [shape])
  have be := prime.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self _ (by decide : 2≠0)).trans bn.2.2)
  have clean {r : ℕ} (rm : r∈S) : ¬274177∣r^n.factorization r+1 := by
    rw [shape] at rm
    simp only [Finset.mem_insert,Finset.mem_singleton] at rm
    rcases rm with rfl|rfl|rfl
    · exact pNo
    · exact fun h => prime.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self _ be.ne')).mp h)
    · exact qNo
  have bal := simple_balance prime (by decide) hn h2 hs (fun _ hr => clean hr)
  have base : padicValNat 274177 (2^64+1)=1 := by
    rw [show (2:ℕ)^64+1=274177*67280421310721 by decide,padicValNat.mul (by decide) (by decide),
      padicValNat.self prime.one_lt,padicValNat.eq_zero_of_not_dvd (by decide : ¬274177∣67280421310721)]
  have odd : Odd (padicValNat 2 n/64) := ⟨padicValNat 2 n/128,by clear * - ha; omega⟩
  have binary := padicValNat.pow_add_pow (p:=274177) (x:=2^64) (y:=1)
    (by decide) (by decide) (by decide) odd
  rw [one_pow,←pow_mul,show 64*(padicValNat 2 n/64)=padicValNat 2 n by clear * - ha; omega,base] at binary
  rwa [binary] at bal

/-- The four possible primes p have v₂(p−1) at most three. An eighth power
cannot be minus one modulo such a prime. -/
lemma eighth_power_excluded {p x e : ℕ} (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769)
    (eight : 8∣e) : ¬p∣x^e+1 := by
  have different : (1:ZMod p)≠-1 := by rcases pc with rfl|rfl|rfl|rfl <;> decide
  have hp : p.Prime := by rcases pc with rfl|rfl|rfl|rfl <;> norm_num
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,odd,div⟩ : ∃ k : ℕ, Odd k ∧ p-1 ∣ 8*k := by
    rcases pc with rfl|rfl|rfl|rfl
    · exact ⟨1665,by decide,by decide⟩
    · exact ⟨1695,by decide,by decide⟩
    · exact ⟨927,by decide,by decide⟩
    · exact ⟨471,by decide,by decide⟩
  intro hit
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hit
  have neg : (x:ZMod p)^e = -1 := by linear_combination hit
  by_cases ez : e=0
  · rw [ez,pow_zero] at neg
    exact different neg
  have nz : (x:ZMod p)≠0 := by
    intro h
    rw [h,zero_pow ez] at neg
    exact (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0)) neg.symm
  obtain ⟨j,ej⟩ := div
  have period : (x:ZMod p)^(8*k)=1 := by
    rw [ej,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  obtain ⟨s,es⟩ := eight
  have ee : e*k=(8*k)*s := by rw [es]; ac_rfl
  apply different
  calc
    (1:ZMod p) = ((x:ZMod p)^(8*k))^s := by rw [period,one_pow]
    _ = ((x:ZMod p)^e)^k := by rw [←pow_mul,←pow_mul,ee]
    _ = -1 := by rw [neg,odd.neg_one_pow]

theorem third_shift_ledger {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (shape : S={p,274177,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769) (ha : padicValNat 2 n%128=64)
    (be : 8∣n.factorization 274177) (qe : 8∣n.factorization 67280421310721) :
    (∑ r∈(n.primeFactors.erase 2).filter (fun r => n.factorization r=1),
      (r+1).factorization p) = n.factorization p := by
  have pm : p∈S := by simp [shape]
  obtain ⟨pp,p2,psq⟩ := (hs p).mp pm
  have pn := (dvd_pow_self p (by decide : 2≠0)).trans psq
  have ep := pp.factorization_pos_of_dvd hn.2.ne' pn
  have h2 : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  have odd : ¬p∣2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have clean (r : ℕ) (hr : r∈S) : ¬p∣r^n.factorization r+1 := by
    rw [shape] at hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact fun h => pp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self _ ep.ne')).mp h)
    · exact eighth_power_excluded pc be
    · exact eighth_power_excluded pc qe
  have bal := simple_balance pp odd hn h2 hs clean
  have no := eighth_power_excluded (x:=2) pc (show 8∣padicValNat 2 n by omega)
  simpa [padicValNat.eq_zero_of_not_dvd no] using bal

lemma lucas_list {N g : ℕ} (F : List (ℕ × ℕ))
    (product : N-1=(F.map (fun v => v.1^v.2)).prod) (full : (g:ZMod N)^(N-1)=1)
    (roots : ∀ v∈F, v.1.Prime ∧ (g:ZMod N)^((N-1)/v.1)≠1) : N.Prime := by
  apply lucas_primality N (g:ZMod N) full
  intro q qp qd
  rw [product] at qd
  obtain ⟨x,xm,qx⟩ := (Prime.dvd_prod_iff qp.prime).mp qd
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp xm
  obtain ⟨prime,notOne⟩ := roots v vm
  have eq := (Nat.prime_dvd_prime_iff_eq qp prime).mp (qp.dvd_of_dvd_pow qx)
  simpa only [eq] using notOne

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma prime_25591529 : Nat.Prime 25591529 := by
  apply lucas_list (g:=3) [(2,3), (17,2), (11069,1)] (by decide)
  · change (3:ZMod 25591529)^25591528=1
    reduce_mod_char
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 25591529)^12795764≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 25591529)^1505384≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 25591529)^2312≠1
      reduce_mod_char
      decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma prime_51183059 : Nat.Prime 51183059 := by
  apply lucas_list (g:=2) [(2,1), (25591529,1)] (by decide)
  · change (2:ZMod 51183059)^51183058=1
    reduce_mod_char
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · refine ⟨by norm_num,?_⟩
      change (2:ZMod 51183059)^25591529≠1
      reduce_mod_char
      decide
    · refine ⟨prime_25591529,?_⟩
      change (2:ZMod 51183059)^2≠1
      reduce_mod_char
      decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma prime_4094644721 : Nat.Prime 4094644721 := by
  apply lucas_list (g:=3) [(2,4), (5,1), (51183059,1)] (by decide)
  · change (3:ZMod 4094644721)^4094644720=1
    reduce_mod_char
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 4094644721)^2047322360≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 4094644721)^818928944≠1
      reduce_mod_char
      decide
    · refine ⟨prime_51183059,?_⟩
      change (3:ZMod 4094644721)^80≠1
      reduce_mod_char
      decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma prime_326725283 : Nat.Prime 326725283 := by
  apply lucas_list (g:=2) [(2,1), (13,1), (2039,1), (6163,1)] (by decide)
  · change (2:ZMod 326725283)^326725282=1
    reduce_mod_char
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · refine ⟨by norm_num,?_⟩
      change (2:ZMod 326725283)^163362641≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (2:ZMod 326725283)^25132714≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (2:ZMod 326725283)^160238≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (2:ZMod 326725283)^53014≠1
      reduce_mod_char
      decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma prime_167283344897 : Nat.Prime 167283344897 := by
  apply lucas_list (g:=3) [(2,9), (326725283,1)] (by decide)
  · change (3:ZMod 167283344897)^167283344896=1
    reduce_mod_char
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 167283344897)^83641672448≠1
      reduce_mod_char
      decide
    · refine ⟨prime_326725283,?_⟩
      change (3:ZMod 167283344897)^512≠1
      reduce_mod_char
      decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma prime_63357646328033 : Nat.Prime 63357646328033 := by
  apply lucas_list (g:=3) [(2,5), (7,2), (47,1), (107,1), (367,1), (21893,1)] (by decide)
  · change (3:ZMod 63357646328033)^63357646328032=1
    reduce_mod_char
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 63357646328033)^31678823164016≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 63357646328033)^9051092332576≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 63357646328033)^1348035028256≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 63357646328033)^592127535776≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 63357646328033)^172636638496≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (3:ZMod 63357646328033)^2893968224≠1
      reduce_mod_char
      decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma prime_829064278924378859847732500231750120396084746543915803841 : Nat.Prime 829064278924378859847732500231750120396084746543915803841 := by
  apply lucas_list (g:=7) [(2,6), (3,1), (5,1), (13,1), (17,1), (29,1), (41,1), (73,1), (113,1), (149,1), (157,1), (601,1), (653,1), (4094644721,1), (167283344897,1), (63357646328033,1)] (by decide)
  · change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^829064278924378859847732500231750120396084746543915803840=1
    reduce_mod_char
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^414532139462189429923866250115875060198042373271957901920≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^276354759641459619949244166743916706798694915514638601280≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^165812855784875771969546500046350024079216949308783160768≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^63774175301875296911364038479365393876621903580301215680≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^48768486995551697638101911778338242376240279208465635520≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^28588423411185477925783879318336211048140853329100544960≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^20221079973765338045066646347115856595026457232778434240≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^11357044916772313148599075345640412608165544473204326080≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^7336852025879458936705597347183629384036148199503679680≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^5564189791438784294280083894172819599973723131167220160≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^5280664196970565986291289810393312868764870997095005120≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^1379474673751046355819854409703411182023435518375899840≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^1269623704325235619981213629757657152214524879852857280≠1
      reduce_mod_char
      decide
    · refine ⟨prime_4094644721,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^202475265966885545537842646991338353136715215040≠1
      reduce_mod_char
      decide
    · refine ⟨prime_167283344897,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^4956047952262383316945019134314220529428374720≠1
      reduce_mod_char
      decide
    · refine ⟨prime_63357646328033,?_⟩
      change (7:ZMod 829064278924378859847732500231750120396084746543915803841)^13085465243325398164003317994157322524556480≠1
      reduce_mod_char
      decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem exponent_sieve {n p b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (shape : S={p,b,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769) (bc : b=137089 ∨ b=274177)
    (small : ∀ r : ℕ, r.Prime → r∣n → r<1899 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=991 ∨ r=1783) :
    64∣n.factorization p ∧ (p=3391 → 128∣n.factorization p) ∧
      (p=3769 → 256∣n.factorization p) := by
  have pm : p∈S := by simp [shape]
  obtain ⟨pp,_,ps⟩ := (hs p).mp pm
  have pn := (dvd_pow_self p (by decide : 2≠0)).trans ps
  have absent (r : ℕ) (rp : r.Prime) (lt : r<1899)
      (out : r∉([2,3,5,7,19,31,223,991,1783] : List ℕ)) : ¬r∣n := by
    intro rn
    apply out
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using small r rp rn lt
  have decay (r s : ℕ) (rp : r.Prime) (sp : s.Prime) (odd : ¬s∣2)
      (next : s∣r+1) (forbid : ¬s∣n)
      (out : r∉([2,3331,3391,3709,3769,137089,274177,67280421310721] : List ℕ)) : ¬r∣n := by
    intro rn
    have noMem : r∉S := by
      intro rm
      apply out
      rw [shape] at rm
      simp only [Finset.mem_insert,Finset.mem_singleton] at rm
      rcases rm with rfl|rfl|rfl
      · rcases pc with rfl|rfl|rfl|rfl <;> simp
      · rcases bc with rfl|rfl <;> simp
      · simp
    have one : n.factorization r=1 := by
      have pos := rp.factorization_pos_of_dvd hn.2.ne' rn
      have r2 : r≠2 := by rintro rfl; exact out (by simp)
      have hi : ¬ (2 ≤ n.factorization r) := fun e =>
        noMem ((hs _).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr e⟩)
      clear * - pos hi
      omega
    exact forbid (component_factor hn rp rn sp odd (by simpa [one] using next))
  have lift (q d : ℕ) (prev : d∣n.factorization p) (prime : q.Prime)
      (odd : ¬q∣2) (factor : q∣p^d+1) (bad : ¬q∣n) : 2*d∣n.factorization p := by
    obtain ⟨j,ej⟩ := prev
    rcases Nat.even_or_odd j with ⟨v,ev⟩|o
    · exact ⟨v,by rw [ej,ev]; ring⟩
    · have next := o.nat_add_dvd_pow_add_pow (p^d) 1
      rw [one_pow,←pow_mul,←ej] at next
      exact (bad (component_factor hn pp pn prime odd (factor.trans next))).elim
  have no2874721 := decay 2874721 43 (by norm_num) (by decide) (by decide) (by decide)
    (absent 43 (by decide) (by decide) (by decide)) (by decide)
  have no5749441 := decay 5749441 2874721 (by norm_num) (by norm_num) (by decide) (by decide)
    no2874721 (by decide)
  have no5839 := decay 5839 73 (by norm_num) (by decide) (by decide) (by decide)
    (absent 73 (by decide) (by decide) (by decide)) (by decide)
  have no6878341 := decay 6878341 5839 (by norm_num) (by norm_num) (by decide) (by decide)
    no5839 (by decide)
  have no13537 := decay 13537 967 (by norm_num) (by norm_num) (by decide) (by decide)
    (absent 967 (by norm_num) (by decide) (by decide)) (by decide)
  have no2081 := decay 2081 347 (by norm_num) (by norm_num) (by decide) (by decide)
    (absent 347 (by norm_num) (by decide) (by decide)) (by decide)
  have no8641 := decay 8641 29 (by norm_num) (by decide) (by decide) (by decide)
    (absent 29 (by decide) (by decide) (by decide)) (by decide)
  rcases pc with rfl|rfl|rfl|rfl
  · have a := lift 17 1 (one_dvd _) (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have c := lift 73 2 a (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have d := lift 97 4 c (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have e := lift 193 8 d (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have f := lift 13537 16 e (by norm_num) (by decide) (by decide) no13537
    have g := lift 449 32 f (by norm_num) (by decide) (by decide) (absent _ (by norm_num) (by decide) (by decide))
    exact ⟨g,fun q => (by decide : (3331:ℕ)≠3391) q |>.elim,
      fun q => (by decide : (3331:ℕ)≠3769) q |>.elim⟩
  · have a := lift 53 1 (one_dvd _) (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have c := lift 5749441 2 a (by norm_num) (by decide) (by decide) no5749441
    have d := lift 17 4 c (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have e := lift 577 8 d (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have f := lift 2081 16 e (by norm_num) (by decide) (by decide) no2081
    have g := lift 8641 32 f (by norm_num) (by decide) (by decide) no8641
    have h := lift 257 64 g (by norm_num) (by decide) (by decide) (absent _ (by norm_num) (by decide) (by decide))
    exact ⟨g,fun _ => h,fun q => (by decide : (3391:ℕ)≠3769) q |>.elim⟩
  · have a := lift 53 1 (one_dvd _) (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have c := lift 6878341 2 a (by norm_num) (by decide) (by decide) no6878341
    have d := lift 137 4 c (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have e := lift 17 8 d (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have f := lift 193 16 e (by norm_num) (by decide) (by decide) (absent _ (by norm_num) (by decide) (by decide))
    have g := lift 257 32 f (by norm_num) (by decide) (by decide) (absent _ (by norm_num) (by decide) (by decide))
    exact ⟨g,fun q => (by decide : (3709:ℕ)≠3391) q |>.elim,
      fun q => (by decide : (3709:ℕ)≠3769) q |>.elim⟩
  · have a := lift 13 1 (one_dvd _) (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have c := lift 73 2 a (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have d := lift 41 4 c (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    have e := lift 17 8 d (by decide) (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
    let R : ℕ := 829064278924378859847732500231750120396084746543915803841
    have primeR : R.Prime :=
      prime_829064278924378859847732500231750120396084746543915803841
    have noR := decay R 37 primeR (by decide) (by decide) (by decide)
      (absent 37 (by decide) (by decide) (by decide)) (by decide)
    have no2347 := decay 2347 587 (by norm_num) (by norm_num) (by decide) (by decide)
      (absent 587 (by norm_num) (by decide) (by decide)) (by decide)
    have no14081 := decay 14081 2347 (by norm_num) (by norm_num) (by decide) (by decide)
      no2347 (by decide)
    have f := lift R 16 e primeR (by decide) (by decide) noR
    have g := lift 641 32 f (by norm_num) (by decide) (by decide)
      (absent _ (by norm_num) (by decide) (by decide))
    have h := lift 14081 64 g (by norm_num) (by decide) (by decide) no14081
    have i := lift 257 128 h (by norm_num) (by decide) (by decide)
      (absent _ (by norm_num) (by decide) (by decide))
    exact ⟨g,fun q => (by decide : (3769:ℕ)≠3391) q |>.elim,fun _ => i⟩

lemma base_val : padicValNat 67280421310721 (2^64+1) = 1 := by
  letI : Fact (Nat.Prime 67280421310721) := ⟨prime_67280421310721⟩
  rw [show (2:ℕ)^64+1 = 67280421310721*274177 by norm_num,padicValNat.mul (by decide) (by decide),
    padicValNat.self (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬67280421310721 ∣ 274177)]

lemma binary_val {a : ℕ} (ha : a%128=64) :
    padicValNat 67280421310721 (2^a+1) = 1 + padicValNat 67280421310721 (a/64) := by
  letI : Fact (Nat.Prime 67280421310721) := ⟨prime_67280421310721⟩
  have he : Odd (a/64) := ⟨a/128,by omega⟩
  have hv := padicValNat.pow_add_pow (p:=67280421310721) (x:=2^64) (y:=1) (by decide) (by decide) (by decide) he
  rw [one_pow,←pow_mul,show 64*(a/64)=a by omega,base_val] at hv
  exact hv

/-- Removing exactly two copies of a prime which is 2 modulo 3 leaves another
prime of this residue class in an integer which is itself 2 modulo 3. -/
lemma other_prime_of_valuation_two {M q : ℕ} (prime : q.Prime) (qmod : q%3=2)
    (Mmod : M%3=2) (val : M.factorization q=2) :
    ∃ r : ℕ, r.Prime ∧ r∣M ∧ r%3=2 ∧ r≠q := by
  have M0 : M≠0 := by intro eq; simp [eq] at Mmod
  obtain ⟨d,eq⟩ := (prime.pow_dvd_iff_le_factorization (k:=2) M0).mpr val.ge
  have no : ¬ q∣d := by
    intro yes
    have cube : q^3∣M := by rw [eq,pow_succ q 2]; exact Nat.mul_dvd_mul_left _ yes
    have high := (prime.pow_dvd_iff_le_factorization M0).mp cube
    omega
  have sq : q^2%3=1 := by rw [Nat.pow_mod q 2 3,qmod]
  rw [eq,Nat.mul_mod,sq,one_mul,Nat.mod_mod] at Mmod
  obtain ⟨r,rp,rd,rm⟩ := exists_prime_mod3 d Mmod
  exact ⟨r,rp,eq ▸ rd.trans (dvd_mul_left _ _),rm,fun h => no (h ▸ rd)⟩

lemma missing_prime_of_prime_layer {x q : ℕ} (prime : q.Prime) (odd : Odd q)
    (qmod : q%3=2) (xmod : x%3=1) (val : padicValNat q (x+1)=1) :
    ∃ r : ℕ, r.Prime ∧ r∣x^q+1 ∧ r%3=2 ∧ r≠q := by
  have : Fact q.Prime := ⟨prime⟩
  have hit := dvd_of_one_le_padicValNat val.ge
  have cop : ¬q∣x := fun h => prime.not_dvd_one ((Nat.dvd_add_right h).mp hit)
  have v := padicValNat.pow_add_pow (p:=q) (x:=x) (y:=1) odd hit cop odd
  rw [one_pow,val,padicValNat.self prime.one_lt] at v
  have mod3 : (x^q+1)%3=2 := by
    rw [Nat.add_mod,Nat.pow_mod x q 3,xmod,one_pow]
    decide
  exact other_prime_of_valuation_two prime qmod mod3 ((Nat.factorization_def _ prime).trans v)

lemma odd_layer_dvd {x q t : ℕ} (odd : Odd t) (qt : q∣t) : x^q+1∣x^t+1 := by
  obtain ⟨u,eu⟩ := qt
  have ou := Odd.of_dvd_nat odd (eu ▸ dvd_mul_left u q)
  rw [eu,pow_mul]
  simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow (x^q) 1

lemma disjoint_odd_layer {x q t : ℕ} (prime : q.Prime) (qo : Odd q)
    (qmod : q%3=2) (xmod : x%3=1) (val : padicValNat q (x+1)=1) (odd : Odd t)
    (unique : ∀ r : ℕ, r.Prime → r∣x^t+1 → r%3=2 → r=q) : ¬q∣t := by
  intro qt
  obtain ⟨r,rp,rd,rm,ne⟩ := missing_prime_of_prime_layer prime qo qmod xmod val
  exact ne (unique r rp (rd.trans (odd_layer_dvd odd qt)) rm)

lemma dyadic_quotient {a : ℕ} (ha : a%128=64) : Odd (a/64) ∧ 64*(a/64)=a :=
  ⟨⟨a/128,by omega⟩,by omega⟩

/-- If Q divided the odd cofactor, the smaller seed at index 64Q would have
exactly two copies of Q, hence would force a second repeated prime 2 mod 3. -/
lemma no_shared_Q {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hz : ∀ r∈S, 128 ≤ r)
    (ha : padicValNat 2 n%128=64) (five : 5∣n)
    (onlyQ : ∀ r∈S, r%3=2 → r=67280421310721) : ¬ 67280421310721∣padicValNat 2 n/64 := by
  obtain ⟨odd,scale⟩ := dyadic_quotient ha
  apply disjoint_odd_layer (x:=(2:ℕ)^64) prime_67280421310721 (by decide) (by decide)
    (by decide) base_val odd
  intro r rp rd rm
  rw [←pow_mul,scale] at rd
  exact onlyQ r (repeated_of_seed_mod_three hn hs hz ha five rp rd rm) rm

/-- A total of 255 copies cannot be divided among at most sixteen primes if
each shift contributes at most fifteen copies. -/
lemma supplier_count (T : Finset ℕ) (v : ℕ → ℕ) (mass : 255 ≤ ∑ r∈T, v r)
    (noHigh : ∀ r∈T, v r ≤ 15) : 17 ≤ (T.filter (fun r => 0<v r)).card := by
  let P := T.filter (fun r => 0<v r)
  have total : (∑ r∈P, v r) = ∑ r∈T, v r := by
    apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _)
    · intro r hr
      obtain ⟨rt,notP⟩ := Finset.mem_sdiff.mp hr
      exact Nat.eq_zero_of_not_pos (fun h => notP (Finset.mem_filter.mpr ⟨rt,h⟩))
    · intro r _
      rfl
  have cap : (∑ r∈P, v r) ≤ P.card*15 := by
    calc
      _ ≤ ∑ _r∈P, 15 := Finset.sum_le_sum fun r h => noHigh r (Finset.mem_filter.mp h).1
      _ = _ := by simp
  rw [←total] at mass
  change 17 ≤ P.card
  omega

lemma prime_9335178497 : Nat.Prime 9335178497 := by
  apply lucas_list (g:=5) [(2,8),(7,1),(19,1),(274177,1)] (by decide)
  · change (5:ZMod 9335178497)^9335178496=1
    reduce_mod_char
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · refine ⟨Nat.prime_two,?_⟩
      change (5:ZMod 9335178497)^4667589248≠1
      reduce_mod_char
      decide
    · refine ⟨by decide,?_⟩
      change (5:ZMod 9335178497)^1333596928≠1
      reduce_mod_char
      decide
    · refine ⟨by decide,?_⟩
      change (5:ZMod 9335178497)^491325184≠1
      reduce_mod_char
      decide
    · refine ⟨by norm_num,?_⟩
      change (5:ZMod 9335178497)^34048≠1
      reduce_mod_char
      decide

lemma odd_seed_forbidden {n d w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hz : ∀ r∈S, 128≤r)
    (ha : padicValNat 2 n%128=64) (five : 5∣n) (prime : w.Prime)
    (res : w%3=2) (out : w∉S) (shift : (2:ZMod w)^(64*d) = -1) :
    ¬d∣padicValNat 2 n/64 := by
  obtain ⟨odd,scale⟩ := dyadic_quotient ha
  intro dt
  have seed : w∣((2:ℕ)^64)^d+1 := by
    rw [←pow_mul,←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one,shift,neg_add_cancel]
  have full := seed.trans (odd_layer_dvd odd dt)
  rw [←pow_mul,scale] at full
  exact out (repeated_of_seed_mod_three hn hs hz ha five prime full res)

theorem no_B_cofactor {n p b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hz : ∀ r∈S, 128≤r)
    (ha : padicValNat 2 n%128=64) (five : 5∣n) (shape : S={p,b,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769) (bc : b=137089 ∨ b=274177) :
    ¬274177∣padicValNat 2 n/64 := by
  apply odd_seed_forbidden hn hs hz ha five prime_9335178497 (by decide)
  · rcases pc with rfl|rfl|rfl|rfl <;> rcases bc with rfl|rfl <;> rw [shape] <;> decide
  · change (2:ZMod 9335178497)^17547328 = -1
    reduce_mod_char

lemma third_witness {p e : ℕ} (cases : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769)
    (h : 67280421310721 ∣ p^e+1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 67280421310721 ∧ r%3=2 ∧ r ∣ p^e+1 := by
  rcases cases with rfl|rfl|rfl|rfl
  · exact ⟨257,by norm_num,by decide,by decide,by decide,by decide,forbidden_3331 h⟩
  · exact ⟨240641,by norm_num,by decide,by decide,by decide,by decide,forbidden_3391 h⟩
  · exact ⟨257,by norm_num,by decide,by decide,by decide,by decide,forbidden_3709 h⟩
  · exact ⟨14081,by norm_num,by decide,by decide,by decide,by decide,forbidden_3769 h⟩

lemma large_exponent_no_supply {b e : ℕ} (hb : b=137089 ∨ b=274177) (mult : 256 ∣ e) :
    ¬ 67280421310721 ∣ b^e+1 := by
  intro dvd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at dvd
  have neg : (b : ZMod 67280421310721)^e = -1 := by linear_combination dvd
  have fermat : (b : ZMod 67280421310721)^67280421310720 = 1 := by
    rcases hb with rfl|rfl <;> reduce_mod_char
  obtain ⟨d,eq⟩ := mult
  have eprod : e*262814145745 = 67280421310720*d := by omega
  have wrong : (-1 : ZMod 67280421310721)^262814145745 = 1 := by
    rw [← neg,← pow_mul,eprod,pow_mul,fermat,one_pow]
  rw [(by decide : Odd 262814145745).neg_one_pow] at wrong
  exact (by decide : (-1 : ZMod 67280421310721) ≠ 1) wrong

theorem simple_shift_ledger {n p b : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (shape : S={p,b,67280421310721}) (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769)
    (bc : b=137089 ∨ b=274177) (h5 : 5∣n) (ha : padicValNat 2 n%128=64)
    (be : 256∣n.factorization b) :
    (∑ r ∈ (n.primeFactors.erase 2).filter (fun r => n.factorization r=1),
      (r+1).factorization 67280421310721) + 1 = n.factorization 67280421310721 := by
  classical
  have pd : p%3=1 ∧ 128≤p := by rcases pc with rfl|rfl|rfl|rfl <;> decide
  have bd : b%3=1 ∧ 128≤b := by rcases bc with rfl|rfl <;> decide
  have hz (r : ℕ) (hr : r∈S) : 128≤r := by
    rw [shape] at hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact pd.2
    · exact bd.2
    · decide
  have onlyQ {r : ℕ} (hr : r∈S) (rr : r%3=2) : r=67280421310721 := by
    rw [shape] at hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|eq <;> omega
  have noQ := no_shared_Q hn hs hz ha h5 (fun _ h => onlyQ h)
  have pnS : p∈S := by simp [shape]
  have qnS : 67280421310721∈S := by simp [shape]
  obtain ⟨pp,_,p2⟩ := (hs p).mp pnS
  have pn : p∣n := (dvd_pow_self p (by decide : 2≠0)).trans p2
  have h2 : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  obtain ⟨K,K',P,hP,hK,_,_,bal,memP⟩ := setup7 hn hs h2
  obtain ⟨_,_,unique,_⟩ := facts hP hK bal
  have tooSmall (r : ℕ) (lt : r<128) : r∉S := fun mem => (Nat.not_le_of_lt lt) (hz r mem)
  have five := (memP 5).mpr ⟨by decide,by decide,h5,tooSmall 5 (by decide)⟩
  have pno : ¬67280421310721∣p^n.factorization p+1 := by
    intro root
    obtain ⟨r,rp,r2,r5,rQ,rr,div⟩ := third_witness pc root
    have rn := component_factor hn pp pn rp
      (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)) div
    have rm := (memP r).mpr ⟨rp,r2,rn,fun rs => rQ (onlyQ rs rr)⟩
    exact r5 (unique 3 (by decide) (by decide) (tooSmall 3 (by decide)) r rm 5 five
      (by omega) (by decide))
  have qp : Nat.Prime 67280421310721 := prime_67280421310721
  have qd : 67280421310721∣n := (dvd_pow_self 67280421310721 (by decide : 2≠0)).trans ((hs 67280421310721).mp qnS).2.2
  have qpos := qp.factorization_pos_of_dvd hn.2.ne' qd
  have qno : ¬67280421310721∣67280421310721^n.factorization 67280421310721+1 := fun h =>
    qp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 67280421310721 qpos.ne')).mp h)
  have noRepeater (r : ℕ) (rs : r∈S) : ¬67280421310721∣r^n.factorization r+1 := by
    rw [shape] at rs
    simp only [Finset.mem_insert,Finset.mem_singleton] at rs
    rcases rs with rfl|rfl|rfl
    · exact pno
    · exact large_exponent_no_supply bc be
    · exact qno
  have val := binary_val ha
  rw [padicValNat.eq_zero_of_not_dvd noQ,add_zero] at val
  have balance := simple_balance qp (by decide) hn h2 hs noRepeater
  rwa [val] at balance

lemma four_dvd_of_odd_contribution {m : ℕ} (m2 : 2∣m) (m3 : m%3=2)
    (odd : Odd (m.factorization 67280421310721))
    (rest : ∀ z∈m.primeFactors, z≠2 → z≠67280421310721 → z%3=1) : 4∣m := by
  by_contra no4
  have m0 : m≠0 := by omega
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,m2,m0⟩
  have e2 : m.factorization 2=1 := by
    have pos := Nat.prime_two.factorization_pos_of_dvd m0 m2
    have hi : ¬ (2 ≤ m.factorization 2) := by
      intro h
      apply no4
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) m0).mpr h
    omega
  have qm : 67280421310721∈m.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨prime_67280421310721,Nat.dvd_of_factorization_pos odd.pos.ne',m0⟩⟩
  let f (z : ℕ) := (z : ZMod 3)^m.factorization z
  have prodEq : (m : ZMod 3) = ∏ z∈m.primeFactors, f z := by
    have h := congrArg (fun x : ℕ => (x : ZMod 3)) (Nat.prod_primeFactors_pow_factorization m0)
    simpa only [Nat.cast_prod,Nat.cast_pow,f] using h
  have units : (∏ z∈(m.primeFactors.erase 2).erase 67280421310721, f z)=1 := by
    apply Finset.prod_eq_one
    intro z zh
    obtain ⟨zQ,zs⟩ := Finset.mem_erase.mp zh
    obtain ⟨z2,zm⟩ := Finset.mem_erase.mp zs
    have c : (z : ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff' z 1 3).mpr (rest z zm z2 zQ)
    simp [f,c]
  rw [←Finset.mul_prod_erase _ f two,←Finset.mul_prod_erase _ f qm,units,mul_one] at prodEq
  change (m : ZMod 3)=(2 : ZMod 3)^m.factorization 2*(67280421310721 : ZMod 3)^m.factorization 67280421310721 at prodEq
  rw [e2,pow_one,show (67280421310721 : ZMod 3) = -1 by decide,odd.neg_one_pow] at prodEq
  have mcast := (ZMod.natCast_eq_natCast_iff' m 2 3).mpr m3
  rw [mcast] at prodEq
  exact (by decide : (2 : ZMod 3) ≠ 2 * (-1)) prodEq

lemma simple_parent_of_three_mod_four {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (rn : r∣n) (r4 : r%4=3)
    (exps : ∀ z∈n.primeFactors, n.factorization z=1 ∨ Even (n.factorization z)) :
    ∃ s∈n.primeFactors, n.factorization s=1 ∧ r∣s+1 := by
  have : Fact r.Prime := ⟨rp⟩
  have bal : r∣∏ z∈n.primeFactors, (1+z^n.factorization z) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right rn _
  obtain ⟨s,mem,hit⟩ := (rp.prime.dvd_finsetProd_iff _).mp bal
  rcases exps s mem with one|⟨k,hk⟩
  · exact ⟨s,mem,one,by simpa [one,add_comm] using hit⟩
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow,hk,pow_add] at hit
    have neg : ((s:ZMod r)^k)^2 = -1 := by rw [pow_two]; linear_combination hit
    exact ((ZMod.mod_four_ne_three_of_sq_eq_neg_one neg) r4).elim

set_option maxHeartbeats 1200000 in
theorem two_simple_suppliers {n p b : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) (shape : S={p,b,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769) (bc : b=137089 ∨ b=274177)
    (ha : padicValNat 2 n%128=64) (h5 : 5∣n) (h19 : 19∣n)
    (be : 256∣n.factorization b) (qe : 256∣n.factorization 67280421310721) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r∣n ∧ s∣n ∧ n.factorization r=1 ∧ n.factorization s=1 ∧
      Odd ((r+1).factorization 67280421310721) ∧ 4*67280421310721 ∣ r+1 ∧ r ∣ s+1 ∧ 8*67280421310721-3 ≤ s := by
  classical
  have h2 : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  have e2 : n.factorization 2=padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have pd : p%3=1 ∧ 128≤p := by rcases pc with rfl|rfl|rfl|rfl <;> decide
  have bd : b%3=1 ∧ 128≤b := by rcases bc with rfl|rfl <;> decide
  have cases {z : ℕ} (zm : z∈S) : z=p ∨ z=b ∨ z=67280421310721 := by simpa [shape] using zm
  have small {z : ℕ} (zl : z<128) : z∉S := by
    intro zm
    rcases cases zm with rfl|rfl|rfl
    · exact (Nat.not_le_of_lt zl) pd.2
    · exact (Nat.not_le_of_lt zl) bd.2
    · exact (by decide : ¬67280421310721<128) zl
  obtain ⟨K,K',P,hP,hK,_,_,bal,memP⟩ := setup7 hn hs h2
  obtain ⟨_,_,unique,_⟩ := facts hP hK bal
  have five := (memP 5).mpr ⟨by decide,by decide,h5,small (by decide)⟩
  have nineteen := (memP 19).mpr ⟨by decide,by decide,h19,small (by decide)⟩
  have residue {z : ℕ} (zp : z.Prime) (z2 : z≠2) (zn : z∣n) (z3 : z%3=2) : z=5 ∨ z=67280421310721 := by
    by_cases zm : z∈S
    · rcases cases zm with rfl|rfl|eq
      · exact False.elim ((by decide : (1:ℕ)≠2) (pd.1.symm.trans z3))
      · exact False.elim ((by decide : (1:ℕ)≠2) (bd.1.symm.trans z3))
      · exact Or.inr eq
    · have mem := (memP z).mpr ⟨zp,z2,zn,zm⟩
      exact Or.inl (unique 3 (by decide) (by decide) (small (by decide)) z mem 5 five (by omega) (by decide))
  have pm : p∈S := by simp [shape]
  obtain ⟨pp,_,pSquare⟩ := (hs p).mp pm
  have pn := (dvd_pow_self p (by decide : 2≠0)).trans pSquare
  have pe : Even (n.factorization p) := by
    rcases Nat.even_or_odd (n.factorization p) with e|o
    · exact e
    have hit : ∃ z : ℕ, z.Prime ∧ z≠2 ∧ z≠5 ∧ z≠67280421310721 ∧ z%3=2 ∧ z∣p+1 := by
      rcases pc with rfl|rfl|rfl|rfl
      · exact ⟨17,by decide,by decide,by decide,by decide,by decide,by decide⟩
      · exact ⟨53,by decide,by decide,by decide,by decide,by decide,by decide⟩
      · exact ⟨53,by decide,by decide,by decide,by decide,by decide,by decide⟩
      · exact ⟨29,by decide,by decide,by decide,by decide,by decide,by decide⟩
    obtain ⟨z,zp,z2,z5,zq,z3,d⟩ := hit
    have div : p+1∣p^n.factorization p+1 := by simpa only [one_pow] using o.nat_add_dvd_pow_add_pow p 1
    have zn := component_factor hn pp pn zp
      (fun h => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp h)) (d.trans div)
    exact ((residue zp z2 zn z3).elim z5 zq).elim
  let T := (n.primeFactors.erase 2).filter (fun r => n.factorization r=1)
  let v (r : ℕ) := (r+1).factorization 67280421310721
  have sum := simple_shift_ledger hn hs shape pc bc h5 ha be
  change (∑ r∈T,v r)+1=n.factorization 67280421310721 at sum
  have osum : Odd (∑ r∈T,v r) := by clear * - sum qe; rw [Nat.odd_iff]; omega
  have nonempty := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd v).mp osum).pos
  obtain ⟨r,rm⟩ := nonempty
  obtain ⟨rt,odd⟩ := Finset.mem_filter.mp rm
  obtain ⟨rf,one⟩ := Finset.mem_filter.mp rt
  obtain ⟨r2,primeMem⟩ := Finset.mem_erase.mp rf
  obtain ⟨rp,rn,_⟩ := Nat.mem_primeFactors.mp primeMem
  have qdiv : 67280421310721∣r+1 := Nat.dvd_of_factorization_pos odd.pos.ne'
  have lo := Nat.le_of_dvd (Nat.succ_pos r) qdiv
  have rq : r≠67280421310721 := by intro e; rw [e] at one; clear * - one qe; omega
  have r5 : r≠5 := by clear * - lo; omega
  have r19 : r≠19 := by clear * - lo; omega
  have ris : r∉S := by
    intro hh
    have e := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs r).mp hh).2.2
    clear * - e one
    omega
  have inP := (memP r).mpr ⟨rp,r2,rn,ris⟩
  have r3 : r%3=1 := by
    have not2 : r%3 ≠ 2 := fun d => (residue rp r2 rn d).elim r5 rq
    have not3 : ¬3∣r := fun d => (by clear * - lo; omega : r≠3)
      ((Nat.prime_dvd_prime_iff_eq (by decide) rp).mp d).symm
    have nz : r%3 ≠ 0 := fun e => not3 (Nat.dvd_of_mod_eq_zero e)
    have lt := Nat.mod_lt r (by decide : 0<3)
    clear * - not2 nz lt
    omega
  have rem {z : ℕ} (zp : z.Prime) (z2 : z≠2) (zd : z∣r+1) (zq : z≠67280421310721) : z%3=1 := by
    have zn := component_factor hn rp rn zp
      (fun h => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp h)) (by simpa [one] using zd)
    have z5 : z≠5 := by
      rintro rfl
      exact r19 (unique 5 (by decide) (by decide) (small (by decide)) r inP 19 nineteen zd (by decide))
    have not2 : z%3 ≠ 2 := fun d => (residue zp z2 zn d).elim z5 zq
    have not3 : ¬3∣z := fun d => (show ¬3∣r+1 by clear * - r3; omega) (d.trans zd)
    have nz : z%3 ≠ 0 := fun e => not3 (Nat.dvd_of_mod_eq_zero e)
    have lt := Nat.mod_lt z (by decide : 0<3)
    clear * - not2 nz lt
    omega
  have parity := rp.eq_two_or_odd.resolve_left r2
  have four := four_dvd_of_odd_contribution (m:=r+1) (by clear * - parity; omega) (by clear * - r3; omega) odd
    (fun z zm z2 zq => rem (Nat.mem_primeFactors.mp zm).1 z2 (Nat.mem_primeFactors.mp zm).2.1 zq)
  have large := (by decide : Nat.Coprime 4 67280421310721).mul_dvd_of_dvd_of_dvd four qdiv
  have exps (z : ℕ) (zm : z∈n.primeFactors) : n.factorization z=1 ∨ Even (n.factorization z) := by
    obtain ⟨zp,zn,_⟩ := Nat.mem_primeFactors.mp zm
    by_cases z2 : z=2
    · subst z
      exact Or.inr (by rw [e2,Nat.even_iff]; clear * - ha; omega)
    by_cases single : n.factorization z=1
    · exact Or.inl single
    have pos := zp.factorization_pos_of_dvd hn.2.ne' zn
    have zs := (hs z).mpr ⟨zp,z2,(zp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - pos single; omega)⟩
    rcases cases zs with rfl|rfl|rfl
    · exact Or.inr pe
    · exact Or.inr (even_iff_two_dvd.mpr ((by decide : 2∣256).trans be))
    · exact Or.inr (even_iff_two_dvd.mpr ((by decide : 2∣256).trans qe))
  obtain ⟨s,sm,single,div⟩ := simple_parent_of_three_mod_four hn rp rn (by clear * - four; omega) exps
  obtain ⟨sp,sn,_⟩ := Nat.mem_primeFactors.mp sm
  have s2 : s≠2 := by rintro rfl; clear * - e2 single ha; omega
  have big := two_mul_le rp r2 sp s2 div
  have largeR := Nat.le_of_dvd (Nat.succ_pos r) large
  exact ⟨r,s,rp,sp,rn,sn,one,single,odd,large,div,by clear * - big largeR; omega⟩

/-- Exclude a single simple shift carrying at least sixteen copies. -/
def H1 : Prop :=
  ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ),
    ∃ A : ℕ, ∀ n : ℕ,
    let Q : ℕ := 67280421310721
    let B : ℕ := 274177
    let e := n.factorization
    let a := padicValNat 2 n
    let T := (n.primeFactors.erase 2).filter (fun r => e r = 1)
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (e z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    a % 128 = 64 →
    (a.Coprime 39 ∧ ¬ 713 ∣ a) →
    S = {p,B,Q} →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (Q ^ 8 ∣ n ∧ 8 ∣ e Q) →
    (B ^ 8 ∣ n ∧ 8 ∣ e B) →
    (∀ r : ℕ, r.Prime → r ∣ a / 64 → 41 ≤ r) →
    (256 ∣ e Q ∧ 2048 ∣ e B) →
    2624 ≤ a →
    (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) → (16381 ∣ n ∧ ¬16381^2 ∣ n) →
    ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) →
    (¬B ∣ a / 64) →
    ((∑ r∈T, (r+1).factorization Q)+1 = e Q ∧
      (∑ r∈T, (r+1).factorization B)+1 = e B ∧
      (∑ r∈T, (r+1).factorization p) = e p) →
    (64 ∣ e p ∧ (p=3391 → 128 ∣ e p) ∧
      (p=3769 → 256 ∣ e p)) →
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ∣ n ∧ s ∣ n ∧
      e r = 1 ∧ e s = 1 ∧
      Odd ((r+1).factorization Q) ∧ 4*Q ∣ r+1 ∧ r ∣ s+1 ∧ 8*Q-3 ≤ s) →
    A < a →
    ∀ r ∈ T, ¬ Q^16 ∣ r+1

/-- Of the simple shifts carrying one to fifteen copies, at most sixteen may occur. -/
def H2 : Prop :=
  ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ),
    ∃ A : ℕ, ∀ n : ℕ,
    let Q : ℕ := 67280421310721
    let B : ℕ := 274177
    let e := n.factorization
    let a := padicValNat 2 n
    let T := (n.primeFactors.erase 2).filter (fun r => e r = 1)
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (e z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    a % 128 = 64 →
    (a.Coprime 39 ∧ ¬ 713 ∣ a) →
    S = {p,B,Q} →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (Q ^ 8 ∣ n ∧ 8 ∣ e Q) →
    (B ^ 8 ∣ n ∧ 8 ∣ e B) →
    (∀ r : ℕ, r.Prime → r ∣ a / 64 → 41 ≤ r) →
    (256 ∣ e Q ∧ 2048 ∣ e B) →
    2624 ≤ a →
    (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) → (16381 ∣ n ∧ ¬16381^2 ∣ n) →
    ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) →
    (¬B ∣ a / 64) →
    ((∑ r∈T, (r+1).factorization Q)+1 = e Q ∧
      (∑ r∈T, (r+1).factorization B)+1 = e B ∧
      (∑ r∈T, (r+1).factorization p) = e p) →
    (64 ∣ e p ∧ (p=3391 → 128 ∣ e p) ∧
      (p=3769 → 256 ∣ e p)) →
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ∣ n ∧ s ∣ n ∧
      e r = 1 ∧ e s = 1 ∧
      Odd ((r+1).factorization Q) ∧ 4*Q ∣ r+1 ∧ r ∣ s+1 ∧ 8*Q-3 ≤ s) →
    A < a →
    (T.filter (fun r => Q ∣ r+1 ∧ ¬ Q^16 ∣ r+1)).card ≤ 16

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro concentrated distributed p pm
  obtain ⟨A,noHigh⟩ := concentrated p pm
  obtain ⟨B,fewLow⟩ := distributed p pm
  refine ⟨max A B,?_⟩
  intro n hn S hs hz upper res small core thick ha co shape mem least q8 b8
    leastFactor powers floor h7927 h8191 h16381 companion
  by_contra! large
  let Q : ℕ := 67280421310721
  let T := (n.primeFactors.erase 2).filter (fun r => n.factorization r=1)
  let v (r : ℕ) := (r+1).factorization Q
  have prime : Q.Prime := prime_67280421310721
  have pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using pm
  have be := (by decide : 256∣2048).trans powers.2
  have qe := powers.1
  have divQ : Q∣n := (dvd_pow_self Q (by decide : 8≠0)).trans q8.1
  have pos := prime.factorization_pos_of_dvd hn.2.ne' divQ
  have balance := simple_shift_ledger hn hs shape pc (Or.inr rfl) core.2.1 ha be
  have noB := no_B_cofactor hn hs (fun r hr => (hz r hr).1) ha core.2.1 shape pc (Or.inr rfl)
  have balB := second_shift_ledger hn hs shape pc ha qe small
  rw [padicValNat.eq_zero_of_not_dvd noB,add_zero] at balB
  have allThree := And.intro balance (And.intro balB (third_shift_ledger hn hs shape pc ha b8.2 q8.2))
  have sieve := exponent_sieve hn hs shape pc (Or.inr rfl) small
  have chain := two_simple_suppliers hn hs shape pc (Or.inr rfl) ha core.2.1 core.2.2.2.1 be qe
  have high := noHigh n hn S hs hz upper res small core thick ha co shape mem least q8 b8
    leastFactor powers floor h7927 h8191 h16381 companion noB allThree sieve chain ((le_max_left A B).trans_lt large)
  have low := fewLow n hn S hs hz upper res small core thick ha co shape mem least q8 b8
    leastFactor powers floor h7927 h8191 h16381 companion noB allThree sieve chain ((le_max_right A B).trans_lt large)
  change (∑ r∈T, v r)+1=n.factorization Q at balance
  change 256∣n.factorization Q at qe
  have mass : 255 ≤ ∑ r∈T, v r := by clear * - balance pos qe; omega
  have cap (r : ℕ) (hr : r∈T) : v r ≤ 15 := by
    have neg : ¬ (16 ≤ (r+1).factorization Q) := fun h =>
      high r hr ((prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr h)
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge neg)
  have sub : T.filter (fun r => 0<v r) ⊆ T.filter (fun r => Q∣r+1 ∧ ¬ Q^16∣r+1) := by
    intro r hr
    obtain ⟨rt,hv⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨rt,Nat.dvd_of_factorization_pos hv.ne',high r rt⟩
  exact (by decide : ¬ (17:ℕ) ≤ 16)
    ((supplier_count T v mass cap).trans ((Finset.card_le_card sub).trans low))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

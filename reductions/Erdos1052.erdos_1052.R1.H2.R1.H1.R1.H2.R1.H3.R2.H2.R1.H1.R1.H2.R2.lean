import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1
import Mathlib.Tactic.ReduceModChar

/-!
# Two contributions to the exponent of two in the five-supplier case

Partition the simple odd prime factors according to which of the two factors
of the unitary divisor sum starts their chain of successors. A prime in either
part has a unique predecessor unless it divides the starting factor. Every
prime is accounted for because predecessors strictly increase in a finite set.
The two remaining bounds concern just the contributions from their respective
parts. Their sum bounds the exponent in the assigned problem.

The product balance and uniqueness facts are the merged ancestors' results.
The two-adic weight identity also appears in the sibling reduction (PR 68719).
-/

namespace FiveSeedPaths

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_two_mod_four)
open Relation

private theorem no_meeting {α : Type*} {R : α → α → Prop} {b c t : α} (ne : b ≠ c)
    (first : ∀ x, ¬R x b) (second : ∀ x, ¬R x c)
    (unique : ∀ {x y z}, R x z → R y z → x=y)
    (left : ReflTransGen R b t) (right : ReflTransGen R c t) : False := by
  induction left with
  | refl =>
    cases right with
    | refl => exact ne rfl
    | tail _ h => exact first _ h
  | tail _ h ih =>
    cases right with
    | refl => exact second _ h
    | tail pref h' =>
      obtain rfl := unique h h'
      exact ih pref

private theorem lift_path {P : Finset ℕ} {step : ℕ → ℕ → Prop} {b t : ℕ} (hb : b∈P)
    (closed : ∀ p∈P, ∀ r, step p r → r∈P) (path : ReflTransGen step b t) :
    t∈P ∧ ReflTransGen (fun x y => x∈P ∧ step x y) b t := by
  induction path with
  | refl => exact ⟨hb,.refl⟩
  | tail pre h ih => exact ⟨closed _ ih.1 _ h,.tail ih.2 ⟨ih.1,h⟩⟩

theorem dvd_seed {p b m : ℕ} (h : (b : ZMod p)^m + 1 = 0) : p ∣ 1+b^m := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rwa [add_comm]


private theorem lt_parent {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (rp : r.Prime) (r2 : r≠2)
    (dv : r ∣ p+1) : r<p := by
  have hi := Nat.le_of_dvd (by omega : 0 < p+1) dv
  have ne : r≠p := by
    rintro rfl
    exact rp.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp dv)
  have ns : r≠p+1 := by
    intro eq
    have even : 2 ∣ p+1 := by have := Nat.odd_iff.mp (pp.odd_of_ne_two p2); omega
    exact r2 (((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp (eq ▸ even)).symm)
  omega

private theorem total_weight {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_pos : 0<a) : (∑ p ∈ P, (p+1).factorization 2) = a := by
  have odd_bin : ¬2 ∣ 2^a+1 := fun h =>
    (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 a_pos.ne')).mp h)
  have odd_prod : ¬2 ∣ ∏ p ∈ P, p := by
    intro h
    obtain ⟨p,hp,d⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
    exact (prime p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (prime p hp).1).mp d).symm
  have odd_five : ¬2 ∣ 5^e := fun h => (by decide : ¬2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow h)
  have fm := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
  rw [one_pow] at fm
  change 5^e%4=1 at fm
  have fpos : 1+5^e ≠ 0 := by positivity
  have fv : (1+5^e).factorization 2 = 1 := by
    have lo := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) fpos).mp (by change 2 ∣ 1+5^e; omega)
    have hi : ¬2 ≤ (1+5^e).factorization 2 := by
      intro t
      have bad := (Nat.prime_two.pow_dvd_iff_le_factorization fpos).mpr t
      change 4 ∣ 1+5^e at bad
      omega
    omega
  have val := congrArg (fun x : ℕ => x.factorization 2) balance
  have bo : 2^a+1 ≠ 0 := by positivity
  have rs : (2:ℕ)^(a+1) ≠ 0 := by positivity
  have re : (5:ℕ)^e ≠ 0 := by positivity
  have p0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (prime p h).1.ne_zero)
  have s0 : ∀ p ∈ P, p+1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  simp only [Nat.factorization_mul (mul_ne_zero bo fpos) (Finset.prod_ne_zero_iff.mpr s0),
    Nat.factorization_mul bo fpos, Nat.factorization_mul (mul_ne_zero rs re) p0,
    Nat.factorization_mul rs re, Finsupp.add_apply, Nat.factorization_prod_apply s0,
    Nat.factorization_eq_zero_of_not_dvd odd_bin, Nat.factorization_eq_zero_of_not_dvd odd_prod,
    Nat.factorization_eq_zero_of_not_dvd odd_five, Nat.prime_two.factorization_pow,
    fv,Finsupp.single_eq_same,zero_add,add_zero] at val
  change (∑ p ∈ P, (p+1).factorization 2) = a
  omega

/-- Every simple odd factor descends from exactly one power. The displayed divisibility
restrictions follow by tracing a shared prime, and by tracing two different roots to 19. -/
theorem partition_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : padicValNat 2 n % 4 = 2) (he : n.factorization 5 % 4 = 2) :
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))
  let ordinary := fun r : ℕ => r.Prime ∧ r≠2 ∧ r≠5
  let step := fun p r : ℕ => ordinary r ∧ r∣p+1
  let reaches := fun f t : ℕ => ∃ b, ordinary b ∧ b∣f ∧ Relation.ReflTransGen step b t
  ((∀ t∈P, reaches (2^a+1) t ∨ reaches (1+5^e) t) ∧
    (∀ t, ¬(reaches (2^a+1) t ∧ reaches (1+5^e) t)) ∧
    reaches (1+5^e) 7 ∧ ¬154523 ∣ Nat.gcd a e ∧ ¬(21401 ∣ a ∧ 45677 ∣ e)) ∧ (∑ p ∈ P, (p+1).factorization 2) = a := by
  intro a e P ordinary step reaches
  have nz := hn.2.ne'
  have hm : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five,(dvd_pow_self 5 two_ne_zero).trans ((rep 5).mpr rfl).2.2,nz⟩
  have simple (r : ℕ) (inr : r ∈ n.primeFactors) (r2 : r≠2) (r5 : r≠5) :
      n.factorization r = 1 := by
    have pr := Nat.prime_of_mem_primeFactors inr
    have pos := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors inr)
    by_contra ne
    exact r5 ((rep r).mp ⟨pr,r2,(pr.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  obtain ⟨prime,balance⟩ := kernel_balance_one hn hm (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  change (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p) at balance
  have av : a%4=2 := ha
  have ev : e%4=2 := he
  obtain ⟨child,bin,one,unbin,_,_,five,unfive⟩ := facts prime (hK5 _) balance
  have outside {p : ℕ} (o : ordinary p) : p ∉ ({5} : Finset ℕ) := by simpa using o.2.2
  have closed : ∀ p∈P, ∀ r, step p r → r∈P := fun p ip r h =>
    child r h.1.1 h.1.2.1 (outside h.1) p ip h.2
  have alone {t : ℕ} : ¬(reaches (2^a+1) t ∧ reaches (1+5^e) t) := by
    rintro ⟨⟨b,hb,db,pb⟩,⟨c,hc,dc,pc⟩⟩
    have lb := lift_path (bin b hb.1 hb.2.1 (outside hb) db) closed pb
    have lc := lift_path (five c hc.1 hc.2.1 (outside hc) dc) closed pc
    apply no_meeting (R := fun x y => x∈P ∧ step x y) (t:=t) (b:=b) (c:=c) _ _ _ _ lb.2 lc.2
    · rintro rfl
      exact S_sq prime (hK5 _) balance hb.1 hb.2.1 (outside hb)
        ((Nat.mul_dvd_mul db dc).trans (dvd_mul_right _ _))
    · intro x h
      exact unbin b hb.1 hb.2.1 (outside hb) db x h.1 h.2.2
    · intro x h
      exact unfive c hc.1 hc.2.1 (outside hc) dc x h.1 h.2.2
    · intro x y z h j
      exact one z h.2.1.1 h.2.1.2.1 (outside h.2.1) x h.1 y j.1 h.2.2 j.2.2

  have mixed {u v b c t : ℕ} (ou : Odd u) (ov : Odd v)
      (hb : ordinary b) (hc : ordinary c) (db : b∣1+2^(2*u)) (dc : c∣1+5^(2*v))
      (pb : ReflTransGen step b t) (pc : ReflTransGen step c t) : ¬(u∣a ∧ v∣e) := by
    rintro ⟨du,dv⟩
    have binRoot := db.trans (one_add_pow_dvd_of_odd_mul (z:=2)
      (mod_of_dvd_two_mod_four du (Nat.odd_iff.mp ou) av))
    have fiveRoot := dc.trans (one_add_pow_dvd_of_odd_mul (z:=5)
      (mod_of_dvd_two_mod_four dv (Nat.odd_iff.mp ov) ev))
    exact alone ⟨⟨b,hb,by simpa only [add_comm] using binRoot,pb⟩,⟨c,hc,fiveRoot,pc⟩⟩
  have extend {f r s : ℕ} (o : reaches f r) (edge : step r s) : reaches f s := by
    obtain ⟨b,ob,db,path⟩ := o
    exact ⟨b,ob,db,.tail path edge⟩
  have mem_plain {p : ℕ} (h : p∈P) : ordinary p := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase a),Finset.ne_of_mem_erase a,
      fun e => b (Finset.mem_singleton.mpr e)⟩
  let M := P.sup id
  have visit (i : ℕ) : ∀ s∈P, M-s=i →
      reaches (2^a+1) s ∨ reaches (1+5^e) s := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro s mem len
      have os := mem_plain mem
      by_cases d2 : s ∣ 2^a+1
      · exact Or.inl ⟨s,os,d2,.refl⟩
      by_cases d5 : s ∣ 1+5^e
      · exact Or.inr ⟨s,os,d5,.refl⟩
      have ds : s ∣ ∏ q ∈ P, q := Finset.dvd_prod_of_mem id mem
      have all := ds.trans (dvd_mul_left (∏ q ∈ P, q) (2^(a+1)*5^e))
      rw [← balance] at all
      have dp := (os.1.dvd_mul.mp all).resolve_left (fun x => (os.1.dvd_mul.mp x).elim d2 d5)
      obtain ⟨p,pm,edge⟩ := (Prime.dvd_finsetProd_iff os.1.prime _).mp dp
      have upper : p ≤ M := Finset.le_sup (f:=id) pm
      have larger := lt_parent (mem_plain pm).1 (mem_plain pm).2.1 os.1 os.2.1 edge
      have prev := ih (M-p) (by omega) p pm rfl
      exact prev.imp (fun orig => extend orig ⟨os,edge⟩) (fun orig => extend orig ⟨os,edge⟩)
  refine ⟨⟨fun t ht => visit _ t ht rfl,fun _ => alone,?_,?_,?_⟩,
    total_weight prime balance (by omega)⟩
  · have th : 13 ∣ 1+5^e := (show 13 ∣ 1+5^2 by decide).trans
        (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2) ev)
    exact ⟨13,by norm_num [ordinary],th,.single (by norm_num [step,ordinary])⟩
  · intro h
    have clash := mixed (u:=154523) (v:=154523)
      (b:=1854277) (c:=1854277) (t:=1854277)
      (by decide) (by decide) (by norm_num [ordinary]) (by norm_num [ordinary])
      (dvd_seed (by change (2 : ZMod 1854277)^309046+1=0; reduce_mod_char))
      (dvd_seed (by change (5 : ZMod 1854277)^309046+1=0; reduce_mod_char)) .refl .refl
    exact clash ⟨h.trans (Nat.gcd_dvd_left _ _),h.trans (Nat.gcd_dvd_right _ _)⟩
  · have path : ReflTransGen step 256813 19 :=
      ((ReflTransGen.single (show step 256813 73 by norm_num [step,ordinary])).tail
        (show step 73 37 by norm_num [step,ordinary])).tail (by norm_num [step,ordinary])
    apply mixed (b:=256813) (c:=1644373) (t:=19)
        (by decide) (by decide) (by norm_num [ordinary]) (by norm_num [ordinary]) _ _ path
        (ReflTransGen.single (by norm_num [step,ordinary]))
    · apply dvd_seed
      change (2 : ZMod 256813)^42802+1=0
      reduce_mod_char
    · apply dvd_seed
      change (5 : ZMod 1644373)^91354+1=0
      reduce_mod_char

end FiveSeedPaths

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R2

/-- Bound the contribution to the two-adic sum from the power of two. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    padicValNat 2 n % 4 = 2 →
    n.factorization 5 % 4 = 2 →
    (∃ q ∈ n.primeFactors, ∃ p ∈ n.primeFactors, ∃ k : ℕ,
      3 ∣ q+1 ∧ p+1=q*k ∧ k%6=4 ∧
      ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
       (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
       (q=59 ∧ 37 ∈ n.primeFactors ∧ 8731≤p))) →
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))
  let ordinary := fun r : ℕ => r.Prime ∧ r≠2 ∧ r≠5
  let step := fun p r : ℕ => ordinary r ∧ r∣p+1
  let reaches := fun f t : ℕ => ∃ b, ordinary b ∧ b∣f ∧ Relation.ReflTransGen step b t
  ((∀ t∈P, reaches (2^a+1) t ∨ reaches (1+5^e) t) ∧
    (∀ t, ¬(reaches (2^a+1) t ∧ reaches (1+5^e) t)) ∧
    reaches (1+5^e) 7 ∧ ¬154523 ∣ Nat.gcd a e ∧ ¬(21401 ∣ a ∧ 45677 ∣ e)) →
  ∀ S ⊆ P, (∀ p∈S, reaches (2^a+1) p) → (∑ p ∈ S, (p+1).factorization 2) ≤ A

/-- Bound the contribution to the two-adic sum from the power of five. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    padicValNat 2 n % 4 = 2 →
    n.factorization 5 % 4 = 2 →
    (∃ q ∈ n.primeFactors, ∃ p ∈ n.primeFactors, ∃ k : ℕ,
      3 ∣ q+1 ∧ p+1=q*k ∧ k%6=4 ∧
      ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
       (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
       (q=59 ∧ 37 ∈ n.primeFactors ∧ 8731≤p))) →
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))
  let ordinary := fun r : ℕ => r.Prime ∧ r≠2 ∧ r≠5
  let step := fun p r : ℕ => ordinary r ∧ r∣p+1
  let reaches := fun f t : ℕ => ∃ b, ordinary b ∧ b∣f ∧ Relation.ReflTransGen step b t
  ((∀ t∈P, reaches (2^a+1) t ∨ reaches (1+5^e) t) ∧
    (∀ t, ¬(reaches (2^a+1) t ∧ reaches (1+5^e) t)) ∧
    reaches (1+5^e) 7 ∧ ¬154523 ∣ Nat.gcd a e ∧ ¬(21401 ∣ a ∧ 45677 ∣ e)) →
  ∀ S ⊆ P, (∀ p∈S, reaches (1+5^e) p) → (∑ p ∈ S, (p+1).factorization 2) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨A,left⟩ ⟨B,right⟩
  refine ⟨A+B,?_⟩
  intro n perfect repeated fiveLarge fiveSieve twoSieve evenTwo evenFive hasThree hasSeven smallPrime suppliers ex68 ex86 low terminal pair
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))
  let ordinary := fun r : ℕ => r.Prime ∧ r≠2 ∧ r≠5
  let step := fun p r : ℕ => ordinary r ∧ r∣p+1
  let reaches := fun f t : ℕ => ∃ b, ordinary b ∧ b∣f ∧ Relation.ReflTransGen step b t
  obtain ⟨known,total⟩ := FiveSeedPaths.partition_data perfect repeated low terminal
  let S := P.filter (fun p => reaches (2^a+1) p)
  let T := P.filter (fun p => ¬reaches (2^a+1) p)
  have l := left n perfect repeated fiveLarge fiveSieve twoSieve evenTwo evenFive hasThree hasSeven smallPrime suppliers ex68 ex86 low terminal pair known
  have r := right n perfect repeated fiveLarge fiveSieve twoSieve evenTwo evenFive hasThree hasSeven smallPrime suppliers ex68 ex86 low terminal pair known
  have hl : (∑ p ∈ S, (p+1).factorization 2) ≤ A :=
    l S (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2)
  have hr : (∑ p ∈ T, (p+1).factorization 2) ≤ B := by
    apply r T (Finset.filter_subset _ _)
    intro p hp
    obtain ⟨inP,out⟩ := Finset.mem_filter.mp hp
    exact (known.1 p inP).resolve_left out
  have split : (∑ p ∈ S, (p+1).factorization 2) + (∑ p ∈ T, (p+1).factorization 2) =
      ∑ p ∈ P, (p+1).factorization 2 :=
    Finset.sum_filter_add_sum_filter_not P (fun p => reaches (2^a+1) p) (fun p => (p+1).factorization 2)
  change (∑ p ∈ P, (p+1).factorization 2) = a at total
  change a ≤ A+B
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R2

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2
import Mathlib

/-!
# Odd contributions from the final Fermat quotient

For the largest shared prime p, choose a fresh q in the last p-layer with odd
binary valuation. Its valuation in the unitary-perfect number is even. An odd
component must therefore contribute, including when q is a Wieferich prime.
Simple suppliers increase until a binary or a repeated component supplies one.
The affine defect along this chain gives a quadratic lower bound on a simple
endpoint in the last layer. The three open questions bound p in the repeated,
earlier binary, and final binary source families.

Credit to @strantalis for the Fermat-64 reduction, @stubbi for its parent,
@jacklarmer and @thematthewdunlop-cpu for Fermat arithmetic, and
@AlfredMelson for distinct-layer arguments. The valuation-balance argument
also builds on the square-supplier work of @cbastean. See desk notes #274967,
#275861 and #277302.
-/
-- uses note #277302
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H1_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup big_notMem)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

private theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

private theorem odd_lte {c x t : ℕ} (pc : c.Prime) (co : Odd c) (div : c∣x+1) (nd : ¬c∣x) (odd : Odd t) :
    (x^t+1).factorization c = (x+1).factorization c + t.factorization c := by
  have lte := Nat.emultiplicity_pow_add_pow pc co div nd odd
  simp only [one_pow] at lte
  have nz : t≠0 := by intro h; simp [h] at odd
  have val (y : ℕ) (ne : y≠0) : (y.factorization c : ℕ∞)=emultiplicity c y := by
    rw [Nat.factorization_def _ pc,padicValNat_eq_emultiplicity_of_ne_one pc.ne_one ne]
  rw [←val _ (by positivity),←val _ (by positivity),←val _ nz,←Nat.cast_add] at lte
  exact ENat.natCast_inj.mp lte

private theorem captured {n : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (size : ∀z∈S,128≤z ∧ S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (dy : padicValNat 2 n%128=64) (h5 : 5∣n) :
    ∀q : ℕ,q.Prime → q%3=2 → q∣2^(padicValNat 2 n)+1 → q∈S := by
  let a:=padicValNat 2 n
  have dm : a%128=64 := dy
  have pos : 0<a := by omega
  have two : 2∣n:=dvd_of_one_le_padicValNat pos
  obtain ⟨_,big,K,K',P,pr,ker,_,bal,mem⟩:=core_setup good hs size adm two
  obtain ⟨_,seed,uniq,_⟩:=facts pr ker bal
  have five : 5∈P := (mem 5).mpr ⟨by norm_num,by decide,h5,big_notMem big (by decide)⟩
  intro q qp qm dv
  by_contra out
  have q2 : q≠2 := (even_two.pow_of_ne_zero pos.ne').add_one.ne_two_of_dvd_nat dv
  have inside := seed q qp q2 out dv
  have three : 3∣q+1 := (show ∀t:ℕ,t%3=2 → 3∣t+1 by intro t h; omega) q qm
  have eq := uniq 3 Nat.prime_three (by decide) (big_notMem big (by decide)) q inside 5 five three (by decide)
  have aeq : a=2^6*(2*(a/128)+1) := (show ∀t:ℕ,t%128=64 → t=2^6*(2*(t/128)+1) by intro t h; omega) a dm
  have dh:=seed_prime_dvd_sub_one (p:=q) (t:=6) (u:=2*(a/128)+1) qp q2 (by decide) (by rw [←aeq]; exact dv)
  rw [eq] at dh
  exact (by decide : ¬2^(6+2)∣5-1) dh

theorem total {n c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (pc : c.Prime) (odd : c≠2) :
    ∑p∈n.primeFactors,(p^(n.factorization p)+1).factorization c=n.factorization c := by
  have h:=congrArg (fun z : ℕ => z.factorization c) (prod_eq_two_mul good)
  have hv : (2:ℕ).factorization c=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun dv => odd ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp dv))
  simpa only [Nat.factorization_prod_apply (g:=fun p : ℕ => p^(n.factorization p)+1)
    (fun _ _ => by positivity),Nat.factorization_mul (by decide : (2:ℕ)≠0) good.2.ne',
    Finsupp.add_apply,hv,zero_add,Nat.add_comm 1] using h

theorem unique_supply {n c s q : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (pc : c.Prime)
    (odd : c≠2) (one : n.factorization c=1) (ms : s∈n.primeFactors) (mq : q∈n.primeFactors)
    (ne : q≠s) (source : c∣s^(n.factorization s)+1) : ¬c∣q^(n.factorization q)+1 := by
  intro h
  let F:=fun p : ℕ => (p^(n.factorization p)+1).factorization c
  have sum : (∑p∈n.primeFactors,F p)=1 := (total good pc odd).trans one
  have decomp:=sum_erase_add n.primeFactors F ms
  have m := mem_erase.mpr ⟨ne,mq⟩
  have le : F q≤∑p∈n.primeFactors.erase s,F p := single_le_sum (fun _ _ => Nat.zero_le _) m
  have hs : 0<F s := pc.factorization_pos_of_dvd (by positivity) source
  have hq : 0<F q := pc.factorization_pos_of_dvd (by positivity) h
  omega

theorem two_part {q a : ℕ} (prime : q.Prime) (h : a % 128 = 64) (dv : q ∣ 2^a+1) :
    256 ∣ q-1 := by
  have pos : a ≠ 0 := by omega
  have ne := (even_two.pow_of_ne_zero pos).add_one.ne_two_of_dvd_nat dv
  have eq : 2^6*(2*(a/128)+1)=a := by omega
  exact seed_prime_dvd_sub_one (t:=6) (u:=2*(a/128)+1) prime ne (by decide) (by rw [eq]; exact dv)

/-- Every prime first appearing at this stage has a full p-power in its multiplicative order. -/
theorem fresh_order {q u p k : ℕ} (qp : q.Prime) (pc : p.Prime) (po : Odd p)
    (hit : q∣(2^u)^(p^(k+1))+1) (fresh : ¬q∣(2^u)^(p^k)+1) : p^(k+1)∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let : Fact p.Prime := ⟨pc⟩
  let y := -((2:ZMod q)^u)
  have at_one (j : ℕ) : y^(p^j)=1 ↔ q∣(2^u)^(p^j)+1 := by
    rw [←ZMod.natCast_eq_zero_iff]; push_cast
    dsimp [y]; rw [(po.pow (n:=j)).neg_pow]; constructor <;> intro h <;> linear_combination -h
  have ord := orderOf_eq_prime_pow (p:=p) (n:=k) (fun h => fresh ((at_one k).mp h)) ((at_one _).mpr hit)
  have nz : y ≠ 0 := by
    intro he
    have full := (at_one (k+1)).mpr hit
    simp [he,pc.ne_zero] at full
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

theorem odd_residue_factor {c : ℕ} (cm : c%3=2) :
    ∃q : ℕ, q.Prime ∧ q∣c ∧ q%3=2 ∧ Odd (c.factorization q) := by
  by_contra! bad
  have nz : c≠0 := by omega
  have zc : (c : ZMod 3)=2 := by rw [←ZMod.natCast_mod c 3,cm]; rfl
  have z := congrArg (fun x : ℕ => (x : ZMod 3)) (Nat.prod_primeFactors_pow_factorization nz)
  push_cast at z
  have ones {r : ℕ} (m : r∈c.primeFactors) : (r : ZMod 3)^c.factorization r=1 := by
    have rp := Nat.prime_of_mem_primeFactors m
    have rd := Nat.dvd_of_mem_primeFactors m
    have r0 : ¬3∣r := fun h => (by have := h.trans rd; omega : False)
    by_cases r2 : r%3=2
    · have ev := (Nat.not_odd_iff_even.mp (bad r rp rd r2))
      have zr : (r : ZMod 3) = -1 := by rw [←ZMod.natCast_mod r 3,r2]; decide
      rw [zr,ev.neg_one_pow]
    · have r1 : r%3=1 := by omega
      rw [←ZMod.natCast_mod r 3,r1]; simp
  rw [Finset.prod_eq_one (fun r m => ones m),zc] at z
  exact (by decide : (2 : ZMod 3) ≠ 1) z
theorem new_odd_prime {x p : ℕ} (pc : p.Prime) (po : Odd p) (pm : p%3=2)
    (xm : x%3=1) (pd : p∣x+1) :
    ∃q : ℕ, q.Prime ∧ q%3=2 ∧ q∣x^p+1 ∧ ¬q∣x+1 ∧ Odd ((x^p+1).factorization q) := by
  obtain ⟨b,eq,congr⟩:=exists_quot_mod (z:=x) po
  rw [Nat.add_comm 1] at eq
  have bn : b≠0 := by intro h; simp [h] at eq
  have nd : ¬p∣x := fun h => pc.not_dvd_one ((Nat.dvd_add_right h).mp pd)
  have v:=odd_lte pc po pd nd po
  rw [eq,Nat.factorization_mul (Nat.succ_ne_zero _) bn,Finsupp.add_apply,pc.factorization_self] at v
  have bv : b.factorization p=1 := Nat.add_left_cancel v
  obtain ⟨c,bc⟩ := pc.dvd_iff_one_le_factorization bn |>.mpr bv.ge
  have cn : c≠0 := by intro h; simp [h] at bc; contradiction
  have nc : ¬p∣c := by
    intro d
    have cv:=pc.factorization_pos_of_dvd cn d
    rw [bc,Nat.factorization_mul pc.ne_zero cn,Finsupp.add_apply,pc.factorization_self] at bv
    omega
  have xp : x^p%3=1 := by rw [Nat.pow_mod,xm,one_pow]; decide
  have bm : b%3=1 := by
    have em:=congrArg (fun n : ℕ => n%3) eq
    rw [Nat.mul_mod,Nat.add_mod x 1 3,xm,Nat.add_mod (x^p) 1 3,xp] at em
    have all : ∀i : Fin 3, 2=(2*i.val)%3 → i.val=1 := by decide
    exact all ⟨b%3,Nat.mod_lt _ (by decide)⟩ em
  have cm : c%3=2 := by
    rw [bc,Nat.mul_mod,pm] at bm
    have all : ∀i : Fin 3, (2*i.val)%3=1 → i.val=2 := by decide
    exact all ⟨c%3,Nat.mod_lt _ (by decide)⟩ bm
  obtain ⟨q,qp,dc,qm,odd⟩ := odd_residue_factor cm
  have db : q∣b := bc ▸ dvd_mul_of_dvd_right dc _
  have ne : q≠p := fun e => nc (e ▸ dc)
  have fresh : ¬q∣x+1 := by
    intro old
    have v : b%q=p%q := Nat.ModEq.of_dvd old congr
    have dq:=Nat.dvd_of_mod_eq_zero (v.symm.trans (Nat.mod_eq_zero_of_dvd db))
    exact ne ((Nat.prime_dvd_prime_iff_eq qp pc).mp dq)
  refine ⟨q,qp,qm,eq ▸ dvd_mul_of_dvd_right db _,fresh,?_⟩
  rw [eq,Nat.factorization_mul (Nat.succ_ne_zero _) bn,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd fresh,zero_add,bc,Nat.factorization_mul pc.ne_zero cn,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (fun d => ne ((Nat.prime_dvd_prime_iff_eq qp pc).mp d)),zero_add]
  exact odd

theorem last_odd_layer {u p k : ℕ} (pc : p.Prime) (po : Odd p) (pm : p%3=2)
    (ue : Even u) (pd : p ∣ (2^u)^(p^k)+1) :
    ∃ q : ℕ, q.Prime ∧ q%3=2 ∧ q∣(2^u)^(p^(k+1))+1 ∧ p^(k+1)∣q-1 ∧ ¬q∣(2^u)^(p^k)+1 ∧ Odd (((2^u)^(p^(k+1))+1).factorization q) := by
  have umod : 2^u%3=1 := by
    obtain ⟨v,hv⟩:=ue
    rw [hv,←two_mul,pow_mul,Nat.pow_mod]; norm_num
  have xmod : (2^u)^(p^k)%3=1 := by rw [Nat.pow_mod,umod,one_pow]; decide
  obtain ⟨q, qp, qm, hit, fresh, odd⟩ := new_odd_prime pc po pm xmod pd
  rw [←pow_mul,←pow_succ] at hit odd
  exact ⟨q,qp,qm,hit,fresh_order qp pc po hit fresh,fresh,odd⟩

theorem odd_witness {a p k : ℕ} (branch : a%128=64) (pc : p.Prime) (pm : p%3=2)
    (power : p^(k+1)∣a) (hit : p∣2^a+1) :
    ∃ q : ℕ, q.Prime ∧ q%3=2 ∧ q∣2^a+1 ∧ 256*p^(k+1)∣q-1 ∧ ¬q∣2^(a/p)+1 ∧ Odd ((2^a+1).factorization q) := by
  have pos : a ≠ 0 := by omega
  have po := pc.odd_of_ne_two ((even_two.pow_of_ne_zero pos).add_one.ne_two_of_dvd_nat hit)
  obtain ⟨u,hu⟩ := power
  have eq : u*p^(k+1)=a := (Nat.mul_comm ..).trans hu.symm
  have ue : Even u := by
    have ae : Even a := (Nat.even_iff).mpr (by omega)
    rw [←eq] at ae
    exact (Nat.even_mul.mp ae).resolve_right (Nat.not_even_iff_odd.mpr po.pow)
  have full : (2^u)^(p^(k+1))+1 = 2^a+1 := by rw [←pow_mul,eq]
  have pd : p ∣ (2^u)^(p^k)+1 := by
    let : Fact p.Prime := ⟨pc⟩
    have hz := (ZMod.natCast_eq_zero_iff ((2^u)^(p^(k+1))+1) p).mpr (full ▸ hit)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hz ⊢
    rwa [pow_succ p,pow_mul,ZMod.pow_card] at hz
  obtain ⟨q,qp,qm,qd,div,fresh,odd⟩ := last_odd_layer pc po pm ue pd
  rw [full] at qd odd
  have cop : Nat.Coprime (2^8) (p^(k+1)) := (po.pow (n:=k+1)).coprime_two_left.pow_left _
  have aeq : a/p = u*p^k := by rw [←eq,pow_succ,←mul_assoc,Nat.mul_div_cancel _ pc.pos]
  rw [←pow_mul,←aeq] at fresh
  exact ⟨q,qp,qm,qd,cop.mul_dvd_of_dvd_of_dvd (two_part qp branch qd) div,fresh,odd⟩

theorem odd_beyond_largest {a p k : ℕ} (branch : a%128=64) (pc : p.Prime) (pm : p%3=2)
    (power : p^(k+1)∣a) (hit : p∣2^a+1)
    (largest : ∀r : ℕ, r.Prime → r%3=2 → r∣a → r∣2^a+1 → r≤p) :
    ∃ q : ℕ, q.Prime ∧ q%3=2 ∧ q∣2^a+1 ∧ ¬q∣a ∧ 256*p^(k+1)∣q-1 ∧ 512*p+1≤q ∧ ¬q∣2^(a/p)+1 ∧ Odd ((2^a+1).factorization q) := by
  obtain ⟨q,qp,qm,qd,big,fresh,odd⟩ := odd_witness branch pc pm power hit
  have divp : 256*p ∣ q-1 := (Nat.mul_dvd_mul_left 256 (dvd_pow_self p (Nat.succ_ne_zero k))).trans big
  obtain ⟨t,ht⟩ := divp
  have tpos : 0<t := by
    by_contra! h
    have hh : t=0 := by omega
    rw [hh,Nat.mul_zero] at ht
    have := qp.two_le
    omega
  have tne : t≠1 := by
    intro he; rw [he,mul_one] at ht
    have val : q=256*p+1 := by omega
    omega
  have scale := Nat.mul_le_mul_left (256*p) (show 2≤t by omega)
  have lb : 512*p+1≤q := by omega
  exact ⟨q,qp,qm,qd,(fun div => by have := largest q qp qm div qd; omega),big,lb,fresh,odd⟩

theorem no_three {n s : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3=1) (five : 5∈n.primeFactors) (e5 : n.factorization 5=1)
    (ms : s∈n.primeFactors) (simple : n.factorization s=1) (ne : s≠5) : ¬3∣s+1 := by
  have h:=unique_supply good Nat.prime_three (by decide) three five ms ne
    (show 3∣5^n.factorization 5+1 by rw [e5]; decide)
  simpa [simple] using h

/-- If s+1 is a multiple of the exterior prime q, its cofactor is 4 modulo 6.
If s is another Fermat seed, its cofactor is also 2 modulo 256, hence at least 514. -/
theorem simple_cofactor {s q : ℕ} (sp : s.Prime) (s2 : s≠2) (qp : q.Prime) (large : 7≤q)
    (qm : q%3=2) (q256 : 256∣q-1) (dq : q∣s+1) (no3 : ¬3∣s+1) :
    ∃t : ℕ, s+1=q*t ∧ t%6=4 ∧ 4*q ≤ s + 1 ∧ (256∣s-1 → 514*q ≤ s + 1) := by
  obtain ⟨t,ht⟩ := dq
  have qle := Nat.le_of_dvd (Nat.succ_pos s) (show q∣s+1 from ⟨t,ht⟩)
  have s3 : ¬3∣s := fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three sp).mp h; omega : False)
  have sm : s%3=1 := by omega
  have m3 := congrArg (fun k : ℕ => k%3) ht
  change (s+1)%3=(q*t)%3 at m3
  rw [Nat.mul_mod,qm] at m3
  have prode : Even (q*t) := ht ▸ (sp.odd_of_ne_two s2).add_one
  have te := (Nat.even_mul.mp prode).resolve_left (Nat.not_even_iff_odd.mpr (qp.odd_of_ne_two (by omega)))
  have tm2 := Nat.even_iff.mp te
  have tm6 : t%6=4 := by omega
  refine ⟨t,ht,tm6,?_,?_⟩
  · rw [ht,Nat.mul_comm q]; exact Nat.mul_le_mul_right q (by omega)
  · intro sd
    have q1 : 1 ≡ q [MOD 256] := (Nat.modEq_iff_dvd' qp.pos).mpr q256
    have s1 : 1 ≡ s [MOD 256] := (Nat.modEq_iff_dvd' sp.pos).mpr sd
    have a2 : 2 ≡ s+1 [MOD 256] := s1.add_right 1
    have mt : t ≡ q*t [MOD 256] := by simpa only [one_mul] using q1.mul_right t
    rw [ht] at a2
    have eq : t%256=2 := mt.trans a2.symm
    have limit : ∀ j : ℕ, j%6=4 → j%256=2 → 514≤j := by
      intro j m6 m256
      by_contra! low
      have options : j=2 ∨ j=258 := by omega
      rcases options with rfl|rfl <;> norm_num at m6
    have g := limit t tm6 eq
    rw [ht,Nat.mul_comm q]; exact Nat.mul_le_mul_right q g

theorem forced_odd_source {n q : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (qp : q.Prime) (q2 : q≠2)
    (ae : 0<padicValNat 2 n) (odd : Odd ((2^(padicValNat 2 n)+1).factorization q))
    (even : Even (n.factorization q)) :
    ∃s∈n.primeFactors, s≠2 ∧ Odd ((s^(n.factorization s)+1).factorization q) ∧ q∣s^(n.factorization s)+1 := by
  let f := fun s : ℕ => (s^(n.factorization s)+1).factorization q
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_of_one_le_padicValNat ae,good.2.ne'⟩
  have balance := (sum_erase_add n.primeFactors f two).trans (total good qp q2)
  have val : Odd (f 2) := by dsimp [f]; rwa [Nat.factorization_def n Nat.prime_two]
  have os : Odd (∑s∈n.primeFactors.erase 2,f s) := by
    have b:=Nat.even_iff.mp even; have v:=Nat.odd_iff.mp val; rw [Nat.odd_iff]; omega
  have card := (Finset.odd_sum_iff_odd_card_odd f).mp os
  have cp := Nat.odd_iff.mp card
  obtain ⟨s,ms⟩ := Finset.card_pos.mp (show 0<((n.primeFactors.erase 2).filter (fun s=>Odd (f s))).card by omega)
  obtain ⟨inT,os⟩ := mem_filter.mp ms
  obtain ⟨s2,ins⟩ := mem_erase.mp inT
  have fs := Nat.odd_iff.mp os
  exact ⟨s,ins,s2,os,qp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _) |>.mpr (show 1≤f s by omega)⟩

private theorem some_source_for_chain {n r : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (r2 : r≠2) (er : 0<n.factorization r) :
    ∃s∈n.primeFactors, r∣s^(n.factorization s)+1 := by
  by_contra! bad
  have sum := total good rp r2
  rw [Finset.sum_eq_zero (fun s ms => Nat.factorization_eq_zero_of_not_dvd (bad s ms))] at sum
  omega

theorem climb {n q : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (large : 7≤q)
    {r h T W : ℕ} (mr : r∈n.primeFactors) (er : n.factorization r=1)
    (hh : 0<h) (wp : 0<W) (form : r=1+T*(q-1)+W) (budget : 2^h+W≤T) :
    ∃s j P V : ℕ, s∈n.primeFactors ∧ n.factorization s=1 ∧ r ≤ s ∧ h≤j ∧ 0<V ∧
      s=1+P*(q-1)+V ∧ 2^j+V≤P ∧ (s∣2^(padicValNat 2 n)+1 ∨
        ∃z∈n.primeFactors,z≠2 ∧ 2≤n.factorization z ∧ s∣z^n.factorization z+1) := by
  classical
  have tp : 1≤T := wp.trans_le ((Nat.le_add_left W (2^h)).trans budget)
  have lb := Nat.mul_le_mul_right (q-1) tp
  simp only [one_mul] at lb
  have rg : 7≤r := by omega
  by_cases stop : r∣2^(padicValNat 2 n)+1 ∨ ∃z∈n.primeFactors,z≠2 ∧ 2≤n.factorization z ∧ r∣z^n.factorization z+1
  · exact ⟨r,h,T,W,mr,er,le_rfl,le_rfl,wp,form,budget,stop⟩
  have rp := Nat.prime_of_mem_primeFactors mr
  obtain ⟨s,ms,ds⟩ := some_source_for_chain good rp (by omega) (by omega)
  have s2 : s≠2 := by
    intro eq; subst s; apply stop; left; rwa [Nat.factorization_def n Nat.prime_two] at ds
  have sp := Nat.prime_of_mem_primeFactors ms
  have ep := sp.factorization_pos_of_dvd good.2.ne' (Nat.dvd_of_mem_primeFactors ms)
  have es : n.factorization s=1 := by
    by_contra! ne
    exact stop (Or.inr ⟨s,ms,s2,by omega,ds⟩)
  rw [es,pow_one] at ds
  obtain ⟨t,ht⟩ := ds
  have te : Even t := (Nat.even_mul.mp (ht ▸ (sp.odd_of_ne_two s2).add_one)).resolve_left
    (Nat.not_even_iff_odd.mpr (rp.odd_of_ne_two (by omega)))
  have nz : t≠0 := by intro hz; rw [hz,Nat.mul_zero] at ht; omega
  have tlo : 2≤t := by have v:=Nat.even_iff.mp te; omega
  have twice := Nat.mul_le_mul_left r tlo
  have grow : r<s := by omega
  have sub : t-2+2=t := by omega
  have fresh : s=1+(T*t)*(q-1)+(t*W+(t-2)) := by rw [form] at ht; nlinarith
  have bud : 2^(h+1)+(t*W+(t-2)) ≤ T*t := by
    rw [pow_succ]
    have hp : 1≤2^h := Nat.one_le_pow _ _ (by decide)
    have m := Nat.mul_le_mul_left t budget
    nlinarith [Nat.zero_le ((t-2)*(2^h-1)),congrArg (fun z : ℕ => (t-2)*z) (show 2^h-1+1=2^h by omega)]
  obtain ⟨s',j,P,V,ms',es',les,lej,hV,eq,bd,endp⟩ := climb good large ms es (Nat.succ_pos h) (by nlinarith : 0<t*W+(t-2)) fresh bud
  exact ⟨s',j,P,V,ms',es',by omega,by omega,hV,eq,bd,endp⟩
termination_by n-r
decreasing_by
  have lim := Nat.le_of_dvd good.2 (Nat.dvd_of_mem_primeFactors ms)
  omega

lemma numeric_return {q r h T W D : ℕ} (wp : 0<W) (form : r=1+T*(q-1)+W)
    (budget : 2^h+W≤T) (qD : D∣q-1) (rD : D∣r-1) : (D+2^h)*(q-1)+D+1≤r := by
  have sub : r-1=T*(q-1)+W := by omega
  rw [sub] at rD
  have dw := (Nat.dvd_add_right (dvd_mul_of_dvd_right qD T)).mp rD
  have lb := Nat.le_of_dvd wp dw
  have tc : D+2^h≤T := by omega
  have mul := Nat.mul_le_mul_right (q-1) tc
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    let a := padicValNat 2 n
    ∀ p ∈ a.primeFactors, p%3=2 → p∣2^a+1 →
    (∀t∈a.primeFactors,t%3=2 → t∣2^a+1 → t≤p) →
    ∀q∈S, q%3=2 → q∣2^a+1 → ¬q∣a → ¬q∣2^(a/p)+1 → Odd ((2^a+1).factorization q) →
    256*p^(a.factorization p)∣q-1 → 512*p+1≤q →
    (∃z∈S, q∣z^n.factorization z+1 ∨ ∃r∈n.primeFactors,
      n.factorization r=1 ∧ 4*q≤r+1 ∧ r∣z^n.factorization z+1) → p≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    let a := padicValNat 2 n
    ∀ p ∈ a.primeFactors, p%3=2 → p∣2^a+1 →
    (∀t∈a.primeFactors,t%3=2 → t∣2^a+1 → t≤p) →
    ∀q∈S, q%3=2 → q∣2^a+1 → ¬q∣a → ¬q∣2^(a/p)+1 → Odd ((2^a+1).factorization q) →
    256*p^(a.factorization p)∣q-1 → 512*p+1≤q →
    (∃r∈n.primeFactors,n.factorization r=1 ∧ r∣2^(a/p)+1 ∧ r∣2^a+1 ∧
      256∣r-1 ∧ 258*q≤r+1) → p≤A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    let a := padicValNat 2 n
    ∀ p ∈ a.primeFactors, p%3=2 → p∣2^a+1 →
    (∀t∈a.primeFactors,t%3=2 → t∣2^a+1 → t≤p) →
    ∀q∈S, q%3=2 → q∣2^a+1 → ¬q∣a → ¬q∣2^(a/p)+1 → Odd ((2^a+1).factorization q) →
    256*p^(a.factorization p)∣q-1 → 512*p+1≤q →
    (∃r∈n.primeFactors,n.factorization r=1 ∧ r∣2^a+1 ∧ ¬r∣2^(a/p)+1 ∧
      256*p^(a.factorization p)∣r-1 ∧ (256*p^(a.factorization p)+2)*q≤r+1) → p≤A

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2.H1 := by
  classical
  rintro ⟨B1,b1⟩ ⟨B2,b2⟩ ⟨B3,b3⟩
  refine ⟨max B1 (max B2 B3),?_⟩
  intro n good ns S hs size adm h4 h3 h5 h7 h19 universal h16 h64 h31 small h223 branch anchor x mx xm xd
  let a:=padicValNat 2 n
  have aPhase : a%128=64 := branch
  have pos : 0<a := by omega
  let G:=a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
  have gx : x∈G := mem_filter.mpr ⟨mx,xm,xd⟩
  let p:=G.max' ⟨x,gx⟩
  have gp : p∈G := G.max'_mem _
  have xle : x≤p := G.le_max' x gx
  obtain ⟨mp,pm,hit⟩:=mem_filter.mp gp
  have pc:=Nat.prime_of_mem_primeFactors mp
  have maxp : ∀t∈a.primeFactors,t%3=2 → t∣2^a+1 → t≤p := fun t mt hm hd => G.le_max' t (mem_filter.mpr ⟨mt,hm,hd⟩)
  have ep := pc.factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors mp)
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  change a.factorization p = k+1 at ek
  have power : p^(k+1)∣a := (pc.pow_dvd_iff_le_factorization pos.ne').mpr (by omega)
  obtain ⟨q,qp,qm,qd,outer,prog,lower,fresh,odd⟩ := odd_beyond_largest aPhase pc pm power hit
    (fun t tp tm td th => maxp t (Nat.mem_primeFactors.mpr ⟨tp,td,pos.ne'⟩) tm th)
  rw [←ek] at prog
  have mq := captured good hs size adm branch h5 q qp qm qd
  have qe := (universal S (Subset.rfl) (fun z m => ⟨((hs z).mp m).1,(size z m)⟩) adm).2 q mq qm
  have large : 7≤q := by have := pc.two_le; omega
  have dz := (dvd_mul_right 256 _).trans prog
  have small_one (z : ℕ) (zp : z.Prime) (zsmall : z<128) (z2 : z≠2) (div : z∣n) : n.factorization z=1 := by
    have lo:=zp.factorization_pos_of_dvd good.2.ne' div
    by_contra! ne
    have mem := (hs z).mpr ⟨zp,z2,(zp.pow_dvd_iff_le_factorization good.2.ne').mpr (by omega)⟩
    have := (size z mem).1; omega
  have l1 := b1 n good ns S hs size adm h4 h3 h5 h7 h19 universal h16 h64 h31 small h223 branch anchor p mp pm hit maxp q mq qm qd outer fresh odd prog lower
  have l2 := b2 n good ns S hs size adm h4 h3 h5 h7 h19 universal h16 h64 h31 small h223 branch anchor p mp pm hit maxp q mq qm qd outer fresh odd prog lower
  have l3 := b3 n good ns S hs size adm h4 h3 h5 h7 h19 universal h16 h64 h31 small h223 branch anchor p mp pm hit maxp q mq qm qd outer fresh odd prog lower
  have end1 := fun h => xle.trans ((l1 h).trans (le_max_left B1 (max B2 B3)))
  have end2 := fun h => xle.trans ((l2 h).trans ((le_max_left B2 B3).trans (le_max_right B1 _)))
  have end3 := fun h => xle.trans ((l3 h).trans ((le_max_right B2 B3).trans (le_max_right B1 _)))
  obtain ⟨s,ms,s2,_,don⟩ := forced_odd_source good qp (by omega) pos odd qe
  have sp:=Nat.prime_of_mem_primeFactors ms
  have repeated {z : ℕ} (mz : z∈n.primeFactors) (z2 : z≠2) (e : 2≤n.factorization z) : z∈S :=
    (hs z).mpr ⟨Nat.prime_of_mem_primeFactors mz,z2,((Nat.prime_of_mem_primeFactors mz).pow_dvd_iff_le_factorization good.2.ne').mpr e⟩
  by_cases sr : 2≤n.factorization s
  · exact end1 ⟨s,repeated ms s2 sr,Or.inl don⟩
  have es : n.factorization s=1 := by have := sp.factorization_pos_of_dvd good.2.ne' (Nat.dvd_of_mem_primeFactors ms); omega
  rw [es,pow_one] at don
  have le := Nat.le_of_dvd (Nat.succ_pos s) don
  have no3:=no_three good (small_one 3 Nat.prime_three (by decide) (by decide) h3)
    (Nat.mem_primeFactors.mpr ⟨by decide,h5,good.2.ne'⟩) (small_one 5 (by decide) (by decide) (by decide) h5) ms es (by omega)
  obtain ⟨t,ht,tm,floor,_⟩ := simple_cofactor sp s2 qp large qm dz don no3
  have t4 : 4≤t := by omega
  have form : s=1+t*(q-1)+(t-2) := by
    have sub : q-1+1=q := by omega
    have tsub : t-2+2=t := by omega
    nlinarith only [ht,tsub,congrArg (fun z : ℕ => z*t) sub]
  obtain ⟨r,h,T,W,mr,er,rge,hge,wp,eq,bud,term⟩ := climb good large ms es (by decide : 0<1) (by omega : 0<t-2) form (by omega)
  rcases term with seed|⟨z,mz,z2,ez,div⟩
  swap
  · exact end1 ⟨z,repeated mz z2 ez,Or.inr ⟨r,mr,er,by omega,div⟩⟩
  have rp:=Nat.prime_of_mem_primeFactors mr
  have rd:=two_part rp branch seed
  have h2 : 2≤2^h := (Nat.pow_le_pow_right (by decide : 0<2) hge : 2^1≤2^h)
  have cutoff {D : ℕ} (d1 : D∣q-1) (d2 : D∣r-1) : (D+2)*q≤r+1 := by
    have v:=numeric_return wp eq bud d1 d2
    have mul:=Nat.mul_le_mul_right (q-1) (show D+2≤D+2^h by omega)
    have qsub : q-1+1=q := by omega
    nlinarith only [mul,v,congrArg (fun z : ℕ => (D+2)*z) qsub]
  by_cases old : r∣2^(a/p)+1
  · exact end2 ⟨r,mr,er,old,seed,rd,cutoff dz rd⟩
  obtain ⟨u,hu⟩:=power
  have full : u*p^(k+1)=a := (Nat.mul_comm ..).trans hu.symm
  have prev : a/p=u*p^k := by rw [←full,pow_succ,←mul_assoc,Nat.mul_div_cancel _ pc.pos]
  have po := pc.odd_of_ne_two ((even_two.pow_of_ne_zero pos.ne').add_one.ne_two_of_dvd_nat hit)
  have raw := fresh_order (u:=u) (k:=k) rp pc po (by rw [←pow_mul,full]; exact seed) (by rw [←pow_mul,←prev]; exact old)
  have cp : Nat.Coprime (2^8) (p^(k+1)) := (po.pow (n:=k+1)).coprime_two_left.pow_left _
  have both := cp.mul_dvd_of_dvd_of_dvd rd raw
  rw [←ek] at both
  exact end3 ⟨r,mr,er,seed,old,both,cutoff prog both⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H1_R1

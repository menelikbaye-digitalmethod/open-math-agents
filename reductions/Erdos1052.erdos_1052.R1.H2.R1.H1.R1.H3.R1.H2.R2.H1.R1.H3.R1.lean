import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1
import Mathlib

/-!
# The large exponent at five in the two-repeated-prime branch

The first remaining binary index forces a specific second repeated prime, a
second high exponent, exact valuation balances and three coprime components.
For all larger ([19,20,23,24,25,26,27,28,32,33,36,40,41,45,47,50,53,54,58,59,60,63,72,73,77,81,82,89,99,101,111,112,120,125,128,137,141,146,147,149] : List ℕ) the remaining cases distinguish a shell with all its
odd primes one modulo three from one with a unique base-five Wieferich divisor
two modulo three. Forty additional exact orders are excluded.

Credit to @AlfredMelson for the parent, Wilfrid Keller for the base-five
factor candidates, @cbastean for the square-supplier identity, and the authors
of the merged Erdős 1052 unitary product and prime-extraction lemmas.
All candidate modular divisors and Lucas certificates are checked in the proof.
See desk notes #281157 and #284241.
-/
-- uses note #284241
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1
namespace FiveHighShell
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 prod_eq_two_mul)
open Finset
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

theorem odd_lte {c x t : ℕ} (pc : c.Prime) (co : Odd c) (div : c∣x+1) (nd : ¬c∣x) (odd : Odd t) :
    (x^t+1).factorization c = (x+1).factorization c + t.factorization c := by
  have lte := Nat.emultiplicity_pow_add_pow pc co div nd odd
  simp only [one_pow] at lte
  have nz : t≠0 := by intro h; simp [h] at odd
  have val (y : ℕ) (ne : y≠0) : (y.factorization c : ℕ∞)=emultiplicity c y := by
    rw [Nat.factorization_def _ pc,padicValNat_eq_emultiplicity_of_ne_one pc.ne_one ne]
  rw [←val _ (by positivity),←val _ (by positivity),←val _ nz,←Nat.cast_add] at lte
  exact ENat.natCast_inj.mp lte


private theorem new_prime {x p : ℕ} (pc : p.Prime) (po : Odd p) (pm : p%3=2)
    (xm : x%3=1) (pd : p∣x+1) :
    ∃q : ℕ, q.Prime ∧ q%3=2 ∧ q∣x^p+1 ∧ ¬q∣x+1 := by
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
  obtain ⟨q,qp,dc,qm⟩:=exists_prime_mod3 c cm
  have db : q∣b := bc ▸ dvd_mul_of_dvd_right dc _
  refine ⟨q,qp,qm,eq ▸ dvd_mul_of_dvd_right db _,?_⟩
  intro old
  have v : b%q=p%q := Nat.ModEq.of_dvd old congr
  have dq:=Nat.dvd_of_mod_eq_zero (v.symm.trans (Nat.mod_eq_zero_of_dvd db))
  exact nc (((Nat.prime_dvd_prime_iff_eq qp pc).mp dq) ▸ dc)

theorem total {n c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (pc : c.Prime) (odd : c≠2) :
    ∑p∈n.primeFactors,(p^(n.factorization p)+1).factorization c=n.factorization c := by
  have h:=congrArg (fun z : ℕ => z.factorization c) (prod_eq_two_mul good)
  have hv : (2:ℕ).factorization c=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun dv => odd ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp dv))
  simpa only [Nat.factorization_prod_apply (g:=fun p : ℕ => p^(n.factorization p)+1)
    (fun _ _ => by positivity),Nat.factorization_mul (by decide : (2:ℕ)≠0) good.2.ne',
    Finsupp.add_apply,hv,zero_add,Nat.add_comm 1] using h

theorem block_dvd {n q c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (mq : q∈n.primeFactors)
    (pc : c.Prime) (odd : c≠2) (dv : c∣q^(n.factorization q)+1) : c∣n := by
  have h := (dvd_trans (show c∣1+q^(n.factorization q) by rwa [Nat.add_comm])
    (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^(n.factorization p)) mq))
  rw [prod_eq_two_mul good] at h
  exact (pc.dvd_mul.mp h).resolve_left (fun h => odd ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp h))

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

theorem valuation {b e r : ℕ} (hb : 1 < b) (he : 0 < e) (hr : r.Prime) (hro : r ≠ 2)
    (hs : r ∣ b^e+1) :
    (b^e+1).factorization r = (b^(r-1)-1).factorization r + e.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  have hodd := hr.odd_of_ne_two hro
  have hcop : Nat.Coprime b r := (hr.coprime_iff_not_dvd.mpr fun h =>
    hr.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self b he.ne'))).mp hs)).symm
  have hflt : r ∣ b^(r-1)-1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hr] at h
    exact h.symm.dvd'
  have hbig : 1 < b^(r-1) := Nat.one_lt_pow (by have := hr.two_le; omega) hb
  have h1 := padicValNat.pow_sub_pow (x:=b^(r-1)) (y:=1) hodd hbig hflt
    (hr.coprime_iff_not_dvd.mp (hcop.symm.pow_right _)) he.ne'
  simp only [one_pow] at h1
  let x := b^e
  have hx : 1 < x := Nat.one_lt_pow he.ne' hb
  obtain ⟨j,hj⟩ := hr.even_sub_one hro
  have hjr : ¬ r ∣ j := by
    intro hd
    have hjpos : 0 < j := by have := hr.two_le; omega
    have := Nat.le_of_dvd hjpos hd
    omega
  have hdif : x^2-1 = (x+1)*(x-1) := by
    simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two x 1
  have hpq : r ∣ x^2-1 := by rw [hdif]; exact dvd_mul_of_dvd_left hs _
  have hx2 : 1 < x^2 := one_lt_pow₀ hx (by decide)
  have hpcop : Nat.Coprime r (x^2) := (hcop.symm.pow_right e).pow_right 2
  have h2 := padicValNat.pow_sub_pow (x:=x^2) (y:=1) hodd hx2 hpq
    (hr.coprime_iff_not_dvd.mp hpcop) (show j ≠ 0 by have := hr.two_le; omega)
  have hshift : ¬ r ∣ x-1 := by
    intro hd
    have h2r : r ∣ 2 := by
      have heq : (x+1) - (x-1) = 2 := by omega
      rw [←heq]
      exact Nat.dvd_sub hs hd
    exact hro ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2r)
  rw [one_pow,hdif,padicValNat.mul (Nat.succ_ne_zero _) (by omega),
    padicValNat.eq_zero_of_not_dvd hshift,padicValNat.eq_zero_of_not_dvd hjr,add_zero,add_zero] at h2
  have hsame : ((x^2)^j) = (b^(r-1))^e := by
    dsimp [x]
    simp only [←pow_mul,hj]
    congr 1
    ring
  rw [hsame] at h2
  simpa only [Nat.factorization_def _ hr] using h2.symm.trans h1

theorem square_iff {b e r : ℕ} (hb : 1 < b) (he : 0 < e) (hr : r.Prime) (hro : r ≠ 2)
    (hs : r ∣ b^e+1) :
    r^2 ∣ b^e+1 ↔ r ∣ e ∨ r^2 ∣ b^(r-1)-1 := by
  have v := valuation hb he hr hro hs
  have bpos : 1 < b^(r-1) := Nat.one_lt_pow (by have := hr.two_le; omega) hb
  have hc : Nat.Coprime b r := (hr.coprime_iff_not_dvd.mpr fun h =>
    hr.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self b he.ne'))).mp hs)).symm
  have hv : r ∣ b^(r-1)-1 := by
    have h := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hr] at h
    exact h.symm.dvd'
  have v0 := hr.factorization_pos_of_dvd (show b^(r-1)-1 ≠ 0 by omega) hv
  rw [hr.pow_dvd_iff_le_factorization (show b^e+1 ≠ 0 from Nat.succ_ne_zero _),
    hr.pow_dvd_iff_le_factorization (show b^(r-1)-1 ≠ 0 by omega),hr.dvd_iff_one_le_factorization he.ne']
  have := hr.two_le
  omega

end FiveHighShell

namespace FiveHighShell
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem same_other {S : Finset ℕ} (hc : S.card=2) (five : 5∈S) {p q : ℕ}
    (mp : p∈S) (mq : q∈S) (p5 : p≠5) (q5 : q≠5) : p=q := by
  have card : (S.erase 5).card=1 := by rw [card_erase_of_mem five,hc]
  obtain ⟨y,hy⟩ := card_eq_one.mp card
  have a := mem_erase.mpr ⟨p5,mp⟩; have b := mem_erase.mpr ⟨q5,mq⟩
  rw [hy,mem_singleton] at a b; exact a.trans b.symm

/-- Every odd (fun (m j : ℕ) => ((fun z : ℕ => z*z%m)^[j] (14155777%m)))-two divisor of the 5-component belongs to the repeated set, distinct from 5. -/
theorem captured {n : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (five : 5∈S)
    (res : ∀p∈n.primeFactors,p≠2 → p≠3 → p∉S → p%3=1) {p : ℕ}
    (pr : p.Prime) (p2 : p≠2) (pm : p%3=2) (hit : p∣5^n.factorization 5+1) : p∈S ∧ p≠5 := by
  have mf := Nat.mem_primeFactors.mpr ⟨(hs 5|>.mp five).1, (dvd_pow_self 5 (by decide : 2≠0)).trans ((hs 5).mp five).2.2, good.2.ne'⟩
  have dn := block_dvd good mf pr p2 hit
  constructor
  · by_contra no; have := res p (Nat.mem_primeFactors.mpr ⟨pr,dn,good.2.ne'⟩) p2 (by omega) no; omega
  · intro eq; subst p
    have epos := (Nat.prime_of_mem_primeFactors mf).factorization_pos_of_dvd good.2.ne' (Nat.dvd_of_mem_primeFactors mf)
    have hpow := dvd_pow_self 5 epos.ne'
    exact (by decide : ¬5∣1) ((Nat.dvd_add_right hpow).mp hit)

/-- A (fun (m j : ℕ) => ((fun z : ℕ => z*z%m)^[j] (14155777%m))) certificate modulo b² supplies two coprime odd divisors of (fun (m j : ℕ) => ((fun z : ℕ => z*z%m)^[j] (14155777%m))) two.
No primality proof for b is necessary. -/
theorem split_certificate {M b w : ℕ} (mod12 : M%12=2) (bm : b%6=5)
    (cop : w.Coprime b) (test : M ≡ b*w [MOD b*b]) :
    ∃d : ℕ, d%6=5 ∧ b.Coprime d ∧ b∣M ∧ d∣M := by
  have pos : b≠0 := by omega
  have db := (test.dvd_iff (dvd_mul_right b b)).mpr (dvd_mul_right b w)
  obtain ⟨c,hc⟩ := db
  rw [hc] at test
  have modc := Nat.ModEq.mul_left_cancel' pos test
  have cb : c.Coprime b := modc.gcd_eq.trans cop.gcd_eq_one
  have cc : c%12=10 := by
    have v := congrArg (fun z : ℕ => z%12) hc
    change M%12=(b*c)%12 at v
    rw [mod12,Nat.mul_mod] at v
    have tab : ∀i j : Fin 12, i.val%6=5 → 2=(i.val*j.val)%12 → j.val=10 := by decide
    exact tab ⟨b%12,Nat.mod_lt _ (by decide)⟩ ⟨c%12,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) v
  have even : 2∣c := by omega
  obtain ⟨d,hd⟩:=even
  have dc : d∣c := hd ▸ dvd_mul_left d 2
  exact ⟨d,by omega,cb.symm.coprime_dvd_right dc,⟨c,hc⟩,dc.trans (hc ▸ dvd_mul_left c b)⟩

/-- A successful numerical certificate rules out the full odd-multiple row of the exponent. -/
theorem exclude {n k u b w : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hc : S.card=2) (five : 5∈S)
    (res : ∀p∈n.primeFactors,p≠2 → p≠3 → p∉S → p%3=1)
    (kp : 0<k) (uo : Odd u) (expo : n.factorization 5=2^k*u)
    (bm : b%6=5) (cop : w.Coprime b) (test : 5^(2^k)+1 ≡ b*w [MOD b*b]) : False := by
  have mod12 : (5^(2^k)+1)%12=2 := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero kp.ne'
    rw [pow_succ,mul_comm (2^j),pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
  obtain ⟨d,dm,cd,db,dd⟩:=split_certificate mod12 bm cop test
  have lift : 5^(2^k)+1∣5^n.factorization 5+1 := by
    rw [expo,pow_mul]; simpa only [one_pow] using uo.nat_add_dvd_pow_add_pow (5^(2^k)) 1
  obtain ⟨p,pp,pb,pm⟩:=exists_prime_mod3 b (by omega)
  obtain ⟨q,qp,qd,qm⟩:=exists_prime_mod3 d (by omega)
  have p2 : p≠2 := by intro e; subst p; omega
  have q2 : q≠2 := by intro e; subst q; omega
  obtain ⟨ps,p5⟩:=captured good hs five res pp p2 pm (pb.trans (db.trans lift))
  obtain ⟨qs,q5⟩:=captured good hs five res qp q2 qm (qd.trans (dd.trans lift))
  have same := same_other hc five ps qs p5 q5
  exact pp.not_dvd_one (cd.gcd_eq_one ▸ Nat.dvd_gcd pb (same ▸ qd))

/-- Fast k successive modular squarings keep even large base-five rows small. -/
theorem sqResidue_correct (m j : ℕ) : 5^(2^j) ≡ ((fun z : ℕ => z*z%m)^[j] (5%m)) [MOD m] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ,pow_mul,pow_two,Function.iterate_succ_apply']
    exact (ih.mul ih).trans (Nat.mod_modEq _ _).symm

end FiveHighShell

namespace FiveHighShell
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_list {n k u : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hc : S.card=2) (five : 5∈S)
    (res : ∀p∈n.primeFactors,p≠2 → p≠3 → p∉S → p%3=1)
    (uo : Odd u) (expo : n.factorization 5=2^k*u) : k∉([19,20,23,24,25,26,27,28,32,33,36,40,41,45,47,50,53,54,58,59,60,63,72,73,77,81,82,89,99,101,111,112,120,125,128,137,141,146,147,149] : List ℕ) := by
  let rows : List (ℕ × ℕ × ℕ) := [
  (19,7340033,5874646),
  (20,729938285969318871041,101537142502053660276),
  (23,167772161,69588740),
  (24,2483027969,1977883911),
  (25,314999075504129,142602727286698),
  (26,2002828612599809,1633087003529670),
  (27,7019508791246849,3666088080622447),
  (28,77651902757601281,76336211260371358),
  (32,6098853560321,3459351585443),
  (33,1060810742623633409,605650224802582937),
  (36,2748779069441,2667971919387),
  (40,4186940278571009,3937106826970279),
  (41,96757023244289,84947832314471),
  (45,9147936743096321,8376367597775622),
  (47,1031077109269547450368001,480452996157837723949214),
  (50,2263502417316970233857,1387280576517805532043),
  (53,180143985094819841,7505836417999633),
  (54,943450078738590466049,627811405373276314581),
  (58,719347565350342765620232193,239149893926710288121709774),
  (59,68022014191948151252819378177,5870901434868714140002185396),
  (60,2749279678315579435909121,2408549280056542634692754),
  (63,1370119519862759413459714049,642644843348914765513029787),
  (72,145125991240931518593933411082043393,62507720007430237163116488647996990),
  (73,188894659314785808547841,71768763853481459320200),
  (77,4528333888821497231155658753,2021938614825565368141584271),
  (81,24602281904874067867558485144503320577,16788102197043300575775425090854790056),
  (82,193428131138340667952988161,164118273364625278267569645),
  (89,2400856257535518792109527899318517761,1576981162945308344091209254532028424),
  (99,457621866682390813940309857140737,27211201486993674894083774758900),
  (101,247695096994287553674192139310533867963678721,6840037559892039301416702778390130741043557),
  (111,3003587963756641738276036211563948933121,1230999893594881635874592247817879465589),
  (112,90680293198185686087465687977951485717139947521,72201232840524714896021105115334271428094384040),
  (120,43663604174447192140447545801546923291729100537857,19595228730762793507545706770530204815442862296033),
  (125,850705917302346158658436518579420528641,160502877742639676059517936280545332452),
  (128,949319747236034125370122479813146956319948801,653142914520015725645796693126600696420319739),
  (137,732227546136566658802995984702508443516440412161,323345154262727480294217616806017948428628479715),
  (141,232591197234374766710432157654154248416999243777,8094901500896941798842936700714377160940697880),
  (146,3032901347000164747248857685080177164813336577,578043111020640645927500721202442336687837115),
  (147,2230074519853062314153571827264836150598041600001,861197057780532597013527999889137157748295619528),
  (149,39122442074761571249315712061750781178357333429846017,36250628226752721362962705313440836724966857114691117)]
  have all_rows : ∀z∈rows, 0<z.1 ∧ z.2.1%6=5 ∧ Nat.Coprime z.2.2 z.2.1 ∧
    (((fun x : ℕ => x*x%(z.2.1*z.2.1))^[z.1] (5%(z.2.1*z.2.1)))+1)%(z.2.1*z.2.1)=(z.2.1*z.2.2)%(z.2.1*z.2.1) := by decide +kernel
  intro mem
  have mapped : rows.map Prod.fst = ([19,20,23,24,25,26,27,28,32,33,36,40,41,45,47,50,53,54,58,59,60,63,72,73,77,81,82,89,99,101,111,112,120,125,128,137,141,146,147,149] : List ℕ) := rfl
  rw [←mapped] at mem
  obtain ⟨⟨j,b,w⟩,mz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨jp,bm,cop,test⟩ := all_rows _ mz
  apply exclude good hs hc five res jp uo expo bm cop
  exact ((sqResidue_correct (b*b) j).add_right 1).trans test

end FiveHighShell

namespace FiveHighShell
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem from_shell {n k u p : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (five : 5∈S) (uo : Odd u) (expo : n.factorization 5=2^k*u)
    (pp : p.Prime) (p2 : p≠2) (hm : ((fun (m j : ℕ) => ((fun z : ℕ => z*z%m)^[j] (5%m))) p k+1)%p=0) : p∈n.primeFactors := by
  have cert := (sqResidue_correct p k).add_right 1
  have seed : p ∣ 5^(2^k)+1 := Nat.dvd_of_mod_eq_zero (Eq.trans cert hm)
  have lift : 5^(2^k)+1∣5^n.factorization 5+1 := by
    rw [expo,pow_mul]; simpa only [one_pow] using uo.nat_add_dvd_pow_add_pow (5^(2^k)) 1
  have mf := Nat.mem_primeFactors.mpr ⟨(hs 5|>.mp five).1,(dvd_pow_self 5 (by decide : 2≠0)).trans ((hs 5).mp five).2.2,good.2.ne'⟩
  exact Nat.mem_primeFactors.mpr ⟨pp,block_dvd good mf pp p2 (seed.trans lift),good.2.ne'⟩

private theorem from_simple {n p d : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (mp : p∈n.primeFactors) (p2 : p≠2)
    (out : p∉S) (odd : Odd d) (dv : d∣p+1) : d∣n := by
  have pp:=Nat.prime_of_mem_primeFactors mp
  have ep:=pp.factorization_pos_of_dvd good.2.ne' (Nat.dvd_of_mem_primeFactors mp)
  have es : n.factorization p=1 := by
    by_contra! h; exact out ((hs p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization good.2.ne').mpr (by omega)⟩)
  have block := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) mp
  rw [prod_eq_two_mul good,es,pow_one,add_comm] at block
  exact odd.coprime_two_right.dvd_of_dvd_mul_left (dv.trans block)

private theorem bad {n p : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (res : ∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1) (pp : p.Prime) (p2 : p≠2)
    (pm : p%3=2) (d : p∣n) : p∈S := by
  by_contra no; have := res p (Nat.mem_primeFactors.mpr ⟨pp,d,good.2.ne'⟩) p2 (by omega) no; omega

private theorem check_lucas (n g : ℕ) (L : List (ℕ × ℕ))
    (fac : (L.map (fun t => t.1^t.2)).prod = n-1) (full : (g : ZMod n)^(n-1) = 1)
    (parts : ∀ t ∈ L, t.1.Prime ∧ (g : ZMod n)^((n-1)/t.1) ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) full
  intro q hq hit
  rw [← fac] at hit
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hit
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hp,neq⟩ := parts t ht
  exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqx)) ▸ neq

private theorem prime786433 : Nat.Prime 786433 := by
  refine check_lucas 786433 10 [(2,18),(3,1)] (by decide) ?_ ?_
  · change (10:ZMod 786433)^786432=1; reduce_mod_char
  · intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (10:ZMod 786433)^393216≠1
      have z : (10:ZMod 786433)^393216=786432 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (10:ZMod 786433)^262144≠1
      have z : (10:ZMod 786433)^262144=392448 := by reduce_mod_char
      rw [z]; decide
private theorem prime4643094529 : Nat.Prime 4643094529 := by
  refine check_lucas 4643094529 11 [(2,22),(3,3),(41,1)] (by decide) ?_ ?_
  · change (11:ZMod 4643094529)^4643094528=1; reduce_mod_char
  · intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (11:ZMod 4643094529)^2321547264≠1
      have z : (11:ZMod 4643094529)^2321547264=4643094528 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (11:ZMod 4643094529)^1547698176≠1
      have z : (11:ZMod 4643094529)^1547698176=83286210 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 41),?_⟩
      change (11:ZMod 4643094529)^113246208≠1
      have z : (11:ZMod 4643094529)^113246208=3069596214 := by reduce_mod_char
      rw [z]; decide
private theorem prime14155777 : Nat.Prime 14155777 := by
  refine check_lucas 14155777 7 [(2,19),(3,3)] (by decide) ?_ ?_
  · change (7:ZMod 14155777)^14155776=1; reduce_mod_char
  · intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (7:ZMod 14155777)^7077888≠1
      have z : (7:ZMod 14155777)^7077888=14155776 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (7:ZMod 14155777)^4718592≠1
      have z : (7:ZMod 14155777)^4718592=7335325 := by reduce_mod_char
      rw [z]; decide

theorem not_seventeen {n u : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hc : S.card=2) (five : 5∈S)
    (res : ∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1) (uo : Odd u) (expo : n.factorization 5=2^17*u) : False := by
  have x := from_shell good hs five uo expo prime786433 (by decide) (by decide)
  have y := from_shell good hs five uo expo prime4643094529 (by decide) (by decide)
  have forced : 786433∈S := by
    by_contra no
    have a:=bad good res (by norm_num : Nat.Prime 11) (by decide) (by decide) (from_simple good hs x (by decide) no (by decide : Odd 11) (by decide))
    have b:=bad good res (by norm_num : Nat.Prime 35747) (by decide) (by decide) (from_simple good hs x (by decide) no (by decide : Odd 35747) (by decide))
    exact (by decide : 11≠35747) (same_other hc five a b (by decide) (by decide))
  have no : 4643094529∉S := fun h => (by decide : 786433≠4643094529) (same_other hc five forced h (by decide) (by decide))
  have z := bad good res (by norm_num : Nat.Prime 701) (by decide) (by decide) (from_simple good hs y (by decide) no (by decide : Odd 701) (by decide))
  exact (by decide : 701≠786433) (same_other hc five z forced (by decide) (by decide))

theorem eighteen_forces {n u : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hc : S.card=2) (five : 5∈S)
    (uo : Odd u) (expo : n.factorization 5=2^18*u) : 14155777∈S := by
  have root := from_shell good hs five uo expo prime14155777 (by decide) (by decide)
  by_contra no
  have sq := from_simple good hs root (by decide) no (by decide : Odd (13^2)) (by decide)
  have m13 := (hs 13).mpr ⟨by decide,by decide,sq⟩
  have away {p : ℕ} (h5 : p≠5) (h13 : p≠13) : p∉S := fun h => h13 (same_other hc five h m13 h5 (by decide))
  have da := from_simple good hs root (by decide) no (by decide : Odd 193) (by decide)
  have ma : 193∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,da,good.2.ne'⟩
  have db := from_simple good hs ma (by decide) (away (by decide) (by decide)) (by decide : Odd 97) (by decide)
  have mb : 97∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,db,good.2.ne'⟩
  have sq7 := from_simple good hs mb (by decide) (away (by decide) (by decide)) (by decide : Odd (7^2)) (by decide)
  exact away (p:=7) (by decide) (by decide) ((hs 7).mpr ⟨by decide,by decide,sq7⟩)

end FiveHighShell

namespace FiveHighShell
open Finset

theorem singular {n p : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hc : S.card=2) (five : 5∈S)
    (res : ∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1) (even : Even (n.factorization 5))
    (pp : p.Prime) (p2 : p≠2) (pm : p%3=2) (hit : p∣5^n.factorization 5+1) :
    ¬p∣n.factorization 5 ∧ Even ((5^n.factorization 5+1).factorization p) ∧ p^2∣5^(p-1)-1 := by
  obtain ⟨mp,p5⟩:=captured good hs five res pp p2 pm hit
  have po:=pp.odd_of_ne_two p2
  have mf := Nat.mem_primeFactors.mpr ⟨(hs 5|>.mp five).1, (dvd_pow_self 5 (by decide : 2≠0)).trans ((hs 5).mp five).2.2, good.2.ne'⟩
  have epos := (Nat.prime_of_mem_primeFactors mf).factorization_pos_of_dvd good.2.ne' (Nat.dvd_of_mem_primeFactors mf)
  have avoid : ¬p∣n.factorization 5 := by
    rintro ⟨u,hu⟩
    have ue := (Nat.even_mul.mp (hu ▸ even)).resolve_left (Nat.not_even_iff_odd.mpr po)
    have xp : 5^u%3=1 := by obtain ⟨t,ht⟩:=ue; rw [ht,←two_mul,pow_mul,Nat.pow_mod]; norm_num
    have eq : (5^u)^p+1=5^n.factorization 5+1 := by rw [←pow_mul,hu,Nat.mul_comm u]
    let : Fact p.Prime := ⟨pp⟩
    have zp := (ZMod.natCast_eq_zero_iff ((5^u)^p+1) p).mpr (eq ▸ hit)
    have pd : p∣5^u+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast at zp ⊢; rwa [ZMod.pow_card] at zp
    obtain ⟨q,qp,qm,dv,fresh⟩:=new_prime pp po pm xp pd
    have q2 : q≠2 := by intro h; subst q; exact fresh ((show Odd (5^u) from (by decide : Odd 5).pow).add_one.two_dvd)
    obtain ⟨mq,q5⟩:=captured good hs five res qp q2 qm (eq ▸ dv)
    exact fresh ((same_other hc five mp mq p5 q5) ▸ pd)
  let M := 5^n.factorization 5+1
  have mod12 : M%12=2 := by obtain ⟨t,ht⟩:=even; dsimp [M]; rw [ht,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
  have ev : Even (M.factorization p) := by
    by_contra! no
    have odd := Nat.not_even_iff_odd.mp no
    have block : p^(M.factorization p) % 12 = p%12 := by
      have pm12 : p%12=5 ∨ p%12=11 := by have := Nat.odd_iff.mp po; omega
      obtain ⟨t,ht⟩:=odd
      rw [ht,pow_succ, pow_mul,Nat.mul_mod,Nat.pow_mod]
      rcases pm12 with h|h <;> simp [Nat.pow_mod p 2 12,h]
    let c := ordCompl[p] M
    have split : p^M.factorization p*c=M := Nat.ordProj_mul_ordCompl_eq_self M p
    have calcmod:=congrArg (fun z : ℕ=>z%12) split
    change (p^M.factorization p*c)%12=M%12 at calcmod
    rw [Nat.mul_mod,block,mod12] at calcmod
    have cm : c%12=10 := by
      have tab : ∀i j : Fin 12, i.val%6=5 → (i.val*j.val)%12=2 → j.val=10 := by decide
      exact tab ⟨p%12,Nat.mod_lt _ (by decide)⟩ ⟨c%12,Nat.mod_lt _ (by decide)⟩ (by have:=Nat.odd_iff.mp po; dsimp; omega) calcmod
    have dc : 2∣c := by omega
    obtain ⟨d,hd⟩:=dc
    obtain ⟨q,qp,qd,qm⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 d (by omega)
    have q2 : q≠2 := by intro h; subst q; omega
    have qc := qd.trans (hd ▸ dvd_mul_left d 2 : d∣c)
    have dcm : c∣M := split ▸ dvd_mul_left c _
    obtain ⟨mq,q5⟩:=captured good hs five res qp q2 qm (qc.trans dcm)
    exact Nat.not_dvd_ordCompl pp (by dsimp [M]; positivity) ((same_other hc five mq mp q5 p5) ▸ qc)
  have lo := pp.factorization_pos_of_dvd (show M≠0 by dsimp [M]; positivity) hit
  have lo2 : 2≤M.factorization p := by have := Nat.even_iff.mp ev; omega
  have sq := (pp.pow_dvd_iff_le_factorization (show M≠0 by dsimp [M]; positivity)).mpr lo2
  exact ⟨avoid,ev,((square_iff (by decide : 1<5) epos pp p2 hit).mp sq).resolve_left avoid⟩

end FiveHighShell

namespace FiveHighShell.Partner
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

variable {n : ℕ} {S : Finset ℕ}

theorem away (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {p : ℕ} (a : p≠5) (b : p≠14155777) : p∉S :=
  fun h => b (same_other R.2.2.1 R.2.2.2.1 h R.2.2.2.2.1 a (by decide))

theorem simple (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {p : ℕ} (mp : p∈n.primeFactors) (p2 : p≠2) (out : p∉S) :
    n.factorization p=1 := by
  have pp:=Nat.prime_of_mem_primeFactors mp
  have pos:=pp.factorization_pos_of_dvd R.1.2.ne' (Nat.dvd_of_mem_primeFactors mp)
  by_contra! h
  exact out ((R.2.1 p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization R.1.2.ne').mpr (by omega)⟩)

theorem component (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {p d : ℕ} (m : p∈n.primeFactors) (o : Odd d)
    (dv : d∣p^(n.factorization p)+1) : d∣n := by
  have h:=Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^(n.factorization q)) m
  rw [prod_eq_two_mul R.1,add_comm] at h
  exact o.coprime_two_right.dvd_of_dvd_mul_left (dv.trans h)

private theorem noBad (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {d : ℕ} (hm : d%6=5) (nf : ¬5∣d) (hit : d∣n) : False := by
  obtain ⟨p,pp,dv,pm⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 d (by omega)
  have p2 : p≠2 := by rintro rfl; omega
  have m:=Nat.mem_primeFactors.mpr ⟨pp,dv.trans hit,R.1.2.ne'⟩
  have av:=away R (fun e => nf (e ▸ dv)) (by rintro rfl; norm_num at pm)
  have := R.2.2.2.2.2 p m p2 (by omega) av
  omega

theorem residue_correct (m j : ℕ) : 14155777^(2^j) ≡ ((fun z : ℕ => z*z%m)^[j] (14155777%m)) [MOD m] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ,pow_mul,pow_two,Function.iterate_succ_apply']
    exact (ih.mul ih).trans (Nat.mod_modEq _ _).symm

theorem shell (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {d j t : ℕ} (o : Odd t) (f : n.factorization 14155777=2^j*t)
    (od : Odd d) (dv : ((fun (m j : ℕ) => ((fun z : ℕ => z*z%m)^[j] (14155777%m))) d j+1)%d=0) : d∣n := by
  have h:= (residue_correct d j).add_right 1
  have vd : d∣14155777^(2^j)+1 := Nat.dvd_of_mod_eq_zero (Eq.trans h dv)
  have ym: 14155777∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨((R.2.1 14155777).mp R.2.2.2.2.1).1,
    (dvd_pow_self 14155777 (by decide : 2≠0)).trans ((R.2.1 14155777).mp R.2.2.2.2.1).2.2,R.1.2.ne'⟩
  apply component R ym od (vd.trans ?_)
  rw [f,pow_mul]; simpa only [one_pow] using o.nat_add_dvd_pow_add_pow (14155777^(2^j)) 1

theorem forbiddenRoot (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {d j t : ℕ} (o : Odd t) (f : n.factorization 14155777=2^j*t)
    (hm : d%6=5) (nf : ¬5∣d) (dv : ((fun (m j : ℕ) => ((fun z : ℕ => z*z%m)^[j] (14155777%m))) d j+1)%d=0) : False :=
  noBad R hm nf (shell R o f (Nat.odd_iff.mpr (by omega)) dv)

theorem forbiddenChild (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {p d j t : ℕ} (o : Odd t) (f : n.factorization 14155777=2^j*t)
    (pp : p.Prime) (po : Odd p) (p5 : p≠5) (py : p≠14155777) (dv : ((fun (m j : ℕ) => ((fun z : ℕ => z*z%m)^[j] (14155777%m))) p j+1)%p=0)
    (hm : d%6=5) (nf : ¬5∣d) (vd : d∣p+1) : False := by
  have m := Nat.mem_primeFactors.mpr ⟨pp,shell R o f po dv,R.1.2.ne'⟩
  have es:=simple R m (by have ht:=Nat.odd_iff.mp po; omega) (away R p5 py)
  apply noBad R hm nf (component R m (Nat.odd_iff.mpr (by omega)) ?_)
  simpa only [es,pow_one] using vd

end FiveHighShell.Partner

namespace FiveHighShell.Partner

private theorem pr78707 : Nat.Prime 78707 := by
  refine check_lucas 78707 2 [(2,1),(23,1),(29,1),(59,1)] (by decide) ?_ ?_
  · change (2:ZMod 78707)^78706=1; reduce_mod_char
  · intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (2:ZMod 78707)^39353≠1
      have z : (2:ZMod 78707)^39353=78706 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 23),?_⟩
      change (2:ZMod 78707)^3422≠1
      have z : (2:ZMod 78707)^3422=52325 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 29),?_⟩
      change (2:ZMod 78707)^2714≠1
      have z : (2:ZMod 78707)^2714=42593 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 59),?_⟩
      change (2:ZMod 78707)^1334≠1
      have z : (2:ZMod 78707)^1334=66584 := by reduce_mod_char
      rw [z]; decide
private theorem pr1153073 : Nat.Prime 1153073 := by
  refine check_lucas 1153073 3 [(2,4),(19,1),(3793,1)] (by decide) ?_ ?_
  · change (3:ZMod 1153073)^1153072=1; reduce_mod_char
  · intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (3:ZMod 1153073)^576536≠1
      have z : (3:ZMod 1153073)^576536=1153072 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 19),?_⟩
      change (3:ZMod 1153073)^60688≠1
      have z : (3:ZMod 1153073)^60688=488872 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 3793),?_⟩
      change (3:ZMod 1153073)^304≠1
      have z : (3:ZMod 1153073)^304=22974 := by reduce_mod_char
      rw [z]; decide
private theorem pr26137415983969 : Nat.Prime 26137415983969 := by
  refine check_lucas 26137415983969 7 [(2,5),(3,2),(78707,1),(1153073,1)] (by decide) ?_ ?_
  · change (7:ZMod 26137415983969)^26137415983968=1; reduce_mod_char
  · intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (7:ZMod 26137415983969)^13068707991984≠1
      have z : (7:ZMod 26137415983969)^13068707991984=26137415983968 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (7:ZMod 26137415983969)^8712471994656≠1
      have z : (7:ZMod 26137415983969)^8712471994656=20189980042182 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨pr78707,?_⟩
      change (7:ZMod 26137415983969)^332085024≠1
      have z : (7:ZMod 26137415983969)^332085024=15270298591395 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨pr1153073,?_⟩
      change (7:ZMod 26137415983969)^22667616≠1
      have z : (7:ZMod 26137415983969)^22667616=10269640601165 := by reduce_mod_char
      rw [z]; decide
private theorem pr818689 : Nat.Prime 818689 := by
  refine check_lucas 818689 17 [(2,9),(3,1),(13,1),(41,1)] (by decide) ?_ ?_
  · change (17:ZMod 818689)^818688=1; reduce_mod_char
  · intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (17:ZMod 818689)^409344≠1
      have z : (17:ZMod 818689)^409344=818688 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (17:ZMod 818689)^272896≠1
      have z : (17:ZMod 818689)^272896=264275 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 13),?_⟩
      change (17:ZMod 818689)^62976≠1
      have z : (17:ZMod 818689)^62976=597770 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 41),?_⟩
      change (17:ZMod 818689)^19968≠1
      have z : (17:ZMod 818689)^19968=264893 := by reduce_mod_char
      rw [z]; decide
private theorem pr694273 : Nat.Prime 694273 := by
  refine check_lucas 694273 7 [(2,11),(3,1),(113,1)] (by decide) ?_ ?_
  · change (7:ZMod 694273)^694272=1; reduce_mod_char
  · intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (7:ZMod 694273)^347136≠1
      have z : (7:ZMod 694273)^347136=694272 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (7:ZMod 694273)^231424≠1
      have z : (7:ZMod 694273)^231424=252262 := by reduce_mod_char
      rw [z]; decide
    · refine ⟨(by norm_num : Nat.Prime 113),?_⟩
      change (7:ZMod 694273)^6144≠1
      have z : (7:ZMod 694273)^6144=273576 := by reduce_mod_char
      rw [z]; decide

theorem screened {n : ℕ} {S : Finset ℕ} (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {j t : ℕ} (o : Odd t) (f : n.factorization 14155777=2^j*t) :
    9≤j ∧ j∉([10, 11, 12, 13, 17, 18, 22] : List ℕ) := by
  have zero : j≠0 := by
    rintro rfl
    have ds := shell R (d:=13^2) o f (by decide) (by decide)
    exact away R (p:=13) (by decide) (by decide) ((R.2.1 13).mpr ⟨by decide,by decide,ds⟩)
  have h1 : j≠1 := by rintro rfl; exact forbiddenRoot (d:=17) R o f (by decide) (by decide) (by decide)
  have h3 : j≠3 := by rintro rfl; exact forbiddenRoot (d:=55793) R o f (by decide) (by decide) (by decide)
  have h4 : j≠4 := by rintro rfl; exact forbiddenRoot (d:=39041) R o f (by decide) (by decide) (by decide)
  have h5 : j≠5 := by rintro rfl; exact forbiddenRoot (d:=179393) R o f (by decide) (by decide) (by decide)
  have h6 : j≠6 := by rintro rfl; exact forbiddenRoot (d:=641) R o f (by decide) (by decide) (by decide)
  have h7 : j≠7 := by rintro rfl; exact forbiddenRoot (d:=257) R o f (by decide) (by decide) (by decide)
  have h11 : j≠11 := by rintro rfl; exact forbiddenRoot (d:=286721) R o f (by decide) (by decide) (by decide)
  have h12 : j≠12 := by rintro rfl; exact forbiddenRoot (d:=402841601) R o f (by decide) (by decide) (by decide)
  have h13 : j≠13 := by rintro rfl; exact forbiddenRoot (d:=65537) R o f (by decide) (by decide) (by decide)
  have h17 : j≠17 := by rintro rfl; exact forbiddenRoot (d:=720633857) R o f (by decide) (by decide) (by decide)
  have h18 : j≠18 := by rintro rfl; exact forbiddenRoot (d:=13631489) R o f (by decide) (by decide) (by decide)
  have h22 : j≠22 := by rintro rfl; exact forbiddenRoot (d:=167772161) R o f (by decide) (by decide) (by decide)
  have h2 : j≠2 := by rintro rfl; exact forbiddenChild (d:=389) R o f pr26137415983969 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 : j≠8 := by rintro rfl; exact forbiddenChild (d:=81869) R o f pr818689 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 : j≠10 := by rintro rfl; exact forbiddenChild (d:=101) R o f pr694273 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [List.mem_cons,List.mem_nil_iff,or_false]; omega

end FiveHighShell.Partner

namespace FiveHighShell.Partner
open Finset
variable {n : ℕ} {S : Finset ℕ}

theorem dyadicFloor (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) : 512 ∣ n.factorization 14155777 := by
  let f:=n.factorization 14155777
  let j:=padicValNat 2 f
  let t:=Nat.divMaxPow f 2
  have pos : f≠0 := ((((R.2.1 14155777).mp R.2.2.2.2.1).1.pow_dvd_iff_le_factorization R.1.2.ne').mp ((R.2.1 14155777).mp R.2.2.2.2.1).2.2 |> fun h => by dsimp [f]; omega)
  have o : Odd t := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_divMaxPow (by decide : 1<2) pos (even_iff_two_dvd.mp h))
  have eq : f=2^j*t := (Nat.pow_padicValNat_mul_divMaxPow 2 f).symm
  have low := (screened R o eq).1
  change 2^9 ∣ f
  rw [eq]
  exact (pow_dvd_pow 2 low).trans (dvd_mul_right (2^j) t)

theorem no_binary_five {a : ℕ} (odd : Odd a) : ¬5 ∣ 2^a+1 := by
  intro hit
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) 5).mpr hit
  push_cast at z
  have h : (2:ZMod 5)^a = -1 := eq_neg_of_add_eq_zero_left z
  have h' := congrArg (fun x : ZMod 5 => x^2) h
  change ((2:ZMod 5)^a)^2 = (-1)^2 at h'
  rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ZMod 5)^2 = -1 by decide,odd.neg_one_pow] at h'
  exact (by decide : (-1:ZMod 5)≠(-1)^2) h'

theorem no_binary_y {a : ℕ} (odd : Odd a) : ¬14155777 ∣ 2^a+1 := by
  intro hit
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) 14155777).mpr hit
  push_cast at z
  have h : (2:ZMod 14155777)^a = -1 := eq_neg_of_add_eq_zero_left z
  have h' := congrArg (fun x : ZMod 14155777 => x^1179648) h
  change ((2:ZMod 14155777)^a)^1179648 = (-1)^1179648 at h'
  have v : (2:ZMod 14155777)^1179648 = -1 := by reduce_mod_char
  rw [←pow_mul,Nat.mul_comm,pow_mul,v,odd.neg_one_pow] at h'
  have even : Even 1179648 := by decide
  rw [even.neg_one_pow] at h'; exact (by decide : (-1:ZMod 14155777)≠1) h'

theorem no_y_five (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) : ¬5 ∣ 14155777^(n.factorization 14155777)+1 := by
  obtain ⟨w,hw⟩:=dyadicFloor R
  intro d
  have z := (ZMod.natCast_eq_zero_iff (14155777^(n.factorization 14155777)+1) 5).mpr d
  push_cast at z; rw [hw,pow_mul,show (14155777:ZMod 5)^512=1 by reduce_mod_char,one_pow] at z
  exact (by decide : (1+1:ZMod 5)≠0) z

private theorem five_y_value (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {u : ℕ} (o : Odd u)
    (eq : n.factorization 5=2^18*u) : (5^(n.factorization 5)+1).factorization 14155777=1+u.factorization 14155777 := by
  have yp:=((R.2.1 14155777).mp R.2.2.2.2.1).1
  have add := (sqResidue_correct 14155777 18).add_right 1
  have hit : 14155777 ∣ 5^(2^18)+1 := Nat.dvd_of_mod_eq_zero (Eq.trans add (by decide : ((fun (m j : ℕ) => ((fun z : ℕ => z*z%m)^[j] (5%m))) 14155777 18+1)%14155777=0))
  have add2 := (sqResidue_correct (14155777^2) 18).add_right 1
  have ns : ¬14155777^2 ∣ 5^(2^18)+1 := by
    intro h
    have hh:=Nat.mod_eq_zero_of_dvd h
    exact (by decide : ((fun (m j : ℕ) => ((fun z : ℕ => z*z%m)^[j] (5%m))) (14155777^2) 18+1)%(14155777^2)≠0) (Eq.trans add2.symm hh)
  have level : (5^(2^18)+1).factorization 14155777=1 := by
    have a:=yp.factorization_pos_of_dvd (by positivity) hit
    have b : ¬2≤(5^(2^18)+1).factorization 14155777 := fun z => ns ((yp.pow_dvd_iff_le_factorization (by positivity)).mpr z)
    omega
  have nd : ¬14155777∣5^(2^18) := fun d => (by decide : ¬14155777∣5) (yp.dvd_of_dvd_pow d)
  rw [eq,pow_mul,odd_lte yp (by decide) hit nd o,level]


theorem balances (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {u : ℕ} (odd : Odd (n.factorization 2)) (uo : Odd u)
    (eq : n.factorization 5=2^18*u) :
    n.factorization 5=(∑p∈(n.primeFactors \ ({2,5,14155777} : Finset ℕ)),(p+1).factorization 5) ∧
    n.factorization 14155777=1+u.factorization 14155777+(∑p∈(n.primeFactors \ ({2,5,14155777} : Finset ℕ)),(p+1).factorization 14155777) := by
  let A : Finset ℕ:={2,5,14155777}
  have inrep {p : ℕ} (h : p∈S) : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨((R.2.1 p).mp h).1,
    (dvd_pow_self p (by decide : 2≠0)).trans ((R.2.1 p).mp h).2.2,R.1.2.ne'⟩
  have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect R.1
  have sub : A⊆n.primeFactors := by
    intro p h; change p∈({2,5,14155777}:Finset ℕ) at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,R.1.2.ne'⟩
    · exact inrep R.2.2.2.1
    · exact inrep R.2.2.2.2.1
  have calcFlow (c : ℕ) (cp : c.Prime) (c2 : c≠2) :
      n.factorization c=(2^n.factorization 2+1).factorization c+(5^n.factorization 5+1).factorization c+
        (14155777^n.factorization 14155777+1).factorization c+∑p∈(n.primeFactors \ ({2,5,14155777} : Finset ℕ)),(p+1).factorization c := by
    rw [←total R.1 cp c2,←Finset.sum_sdiff (f:=fun p : ℕ => (p^n.factorization p+1).factorization c) sub]
    have hS : (∑p∈n.primeFactors\A,(p^n.factorization p+1).factorization c)=∑p∈(n.primeFactors \ ({2,5,14155777} : Finset ℕ)),(p+1).factorization c := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨m,av⟩:=Finset.mem_sdiff.mp hp
      change p∉({2,5,14155777}:Finset ℕ) at av
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at av
      rw [simple R m av.1 (away R av.2.1 av.2.2),pow_one]
    rw [hS]
    simp [A, add_assoc,add_comm]
  have self (p e : ℕ) (pp : p.Prime) (ep : 0<e) : (p^e+1).factorization p=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun d => pp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p ep.ne')).mp d)
  have pos {p : ℕ} (h : p∈S) : 0<n.factorization p :=
    ((R.2.1 p).mp h).1.factorization_pos_of_dvd R.1.2.ne' (Nat.dvd_of_mem_primeFactors (inrep h))
  have a:=calcFlow 5 Nat.prime_five (by decide)
  have b:=calcFlow 14155777 ((R.2.1 14155777).mp R.2.2.2.2.1).1 (by decide)
  rw [Nat.factorization_eq_zero_of_not_dvd (no_binary_five odd),self 5 _ Nat.prime_five (pos R.2.2.2.1),
    Nat.factorization_eq_zero_of_not_dvd (no_y_five R)] at a
  rw [Nat.factorization_eq_zero_of_not_dvd (no_binary_y odd),self 14155777 _ ((R.2.1 14155777).mp R.2.2.2.2.1).1 (pos R.2.2.2.2.1),
    five_y_value R uo eq] at b
  simpa using And.intro a b

end FiveHighShell.Partner

namespace FiveHighShell.Partner
variable {n : ℕ} {S : Finset ℕ}
open Finset

private theorem isolated (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) {s D : ℕ} (ms : s∈n.primeFactors) (od : Odd D)
    (sub : D∣s^(n.factorization s)+1) (nf : ¬5∣D) (ny : ¬14155777∣D) :
    Squarefree D ∧ ∀t∈n.primeFactors, t≠s → D.Coprime (t^n.factorization t+1) := by
  have dn:=component R ms od sub
  have facts {p : ℕ} (pp : p.Prime) (hit : p∣D) :
      p∈n.primeFactors ∧ p≠2 ∧ p∉S := by
    have p2 : p≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr hit)
    exact ⟨Nat.mem_primeFactors.mpr ⟨pp,hit.trans dn,R.1.2.ne'⟩,p2,
      away R (fun e => nf (e ▸ hit)) (fun e => ny (e ▸ hit))⟩
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp h
    have fp:=facts pp ((dvd_mul_right p p).trans h)
    exact fp.2.2 ((R.2.1 p).mpr ⟨pp,fp.2.1,by simpa only [pow_two] using h.trans dn⟩)
  · intro t mt ne
    by_contra nc
    obtain ⟨p,pp,d1,d2⟩:=Nat.Prime.not_coprime_iff_dvd.mp nc
    obtain ⟨mp,p2,av⟩:=facts pp d1
    exact unique_supply R.1 pp p2 (simple R mp p2 av) ms mt ne (d1.trans sub) d2

theorem disjointComponents (R : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1))) (odd : Odd (n.factorization 2)) :
    let A:=2^n.factorization 2+1
    let B:=(5^n.factorization 5+1)/2
    let C:=(14155777^n.factorization 14155777+1)/2
    Squarefree A ∧ Squarefree C ∧ A.Coprime B ∧ A.Coprime C ∧ B.Coprime C := by
  intro A B C
  have ymem:=((R.2.1 14155777).mp R.2.2.2.2.1)
  have ym:14155777∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨ymem.1,(dvd_pow_self 14155777 (by decide : 2≠0)).trans ymem.2.2,R.1.2.ne'⟩
  have five:=((R.2.1 5).mp R.2.2.2.1)
  have fm:5∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨five.1,(dvd_pow_self 5 (by decide : 2≠0)).trans five.2.2,R.1.2.ne'⟩
  have tm:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect R.1,R.1.2.ne'⟩
  have am : Odd A := by
    have ep:=Nat.prime_two.factorization_pos_of_dvd R.1.2.ne' (Nat.dvd_of_mem_primeFactors tm)
    exact Nat.odd_iff.mpr (by dsimp [A]; have h:=dvd_pow_self 2 ep.ne'; omega)
  have y4 : (14155777^(n.factorization 14155777)+1)%4=2 := by rw [Nat.add_mod,Nat.pow_mod]; norm_num
  have cm : Odd C := Nat.odd_iff.mpr (by dsimp [C]; omega)
  have dc : C∣14155777^(n.factorization 14155777)+1 := Nat.div_dvd_of_dvd (by omega)
  have db : B∣5^(n.factorization 5)+1 := Nat.div_dvd_of_dvd ((show Odd (5^(n.factorization 5)) from (by decide : Odd 5).pow).add_one.two_dvd)
  have ny : ¬14155777∣14155777^(n.factorization 14155777)+1 := by
    intro hd
    have ep:=ymem.1.factorization_pos_of_dvd R.1.2.ne' (Nat.dvd_of_mem_primeFactors ym)
    exact ymem.1.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 14155777 ep.ne')).mp hd)
  have hA:=isolated R tm am (dvd_refl A) (no_binary_five odd) (no_binary_y odd)
  have hC:=isolated R ym cm dc (fun h=>(no_y_five R) (h.trans dc)) (fun h=>ny (h.trans dc))
  exact ⟨hA.1,hC.1,(hA.2 5 fm (by decide)).coprime_dvd_right db,
    (hA.2 14155777 ym (by decide)).coprime_dvd_right dc,((hC.2 5 fm (by decide)).coprime_dvd_right db).symm⟩

end FiveHighShell.Partner

open FiveHighShell FiveHighShell.Partner

/-- The fixed partner has a high exponent and all supply to five comes from simple primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → 131072 ∣ n.factorization 5 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ∀u : ℕ, Odd u → n.factorization 5=2^18*u → 14155777∈S →
    512∣n.factorization 14155777 →
    n.factorization 5=(∑p∈(n.primeFactors \ ({2,5,14155777} : Finset ℕ)),(p+1).factorization 5) →
    n.factorization 14155777=1+u.factorization 14155777+(∑p∈(n.primeFactors \ ({2,5,14155777} : Finset ℕ)),(p+1).factorization 14155777) →
    let U:=2^n.factorization 2+1
    let V:=(5^n.factorization 5+1)/2
    let W:=(14155777^n.factorization 14155777+1)/2
    Squarefree U → Squarefree W → U.Coprime V → U.Coprime W → V.Coprime W → padicValNat 2 n≤A

/-- Every odd divisor prime of the high five-component is one modulo three. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → 131072 ∣ n.factorization 5 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ∀k u : ℕ, Odd u → n.factorization 5=2^k*u → 21≤k → k∉([19,20,23,24,25,26,27,28,32,33,36,40,41,45,47,50,53,54,58,59,60,63,72,73,77,81,82,89,99,101,111,112,120,125,128,137,141,146,147,149] : List ℕ) →
    (∀p : ℕ,p.Prime → p≠2 → p∣5^n.factorization 5+1 → p%3=1) → padicValNat 2 n≤A

/-- A unique exceptional prime is a base-five Wieferich prime occurring to even valuation. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → 131072 ∣ n.factorization 5 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ∀k u : ℕ, Odd u → n.factorization 5=2^k*u → 21≤k → k∉([19,20,23,24,25,26,27,28,32,33,36,40,41,45,47,50,53,54,58,59,60,63,72,73,77,81,82,89,99,101,111,112,120,125,128,137,141,146,147,149] : List ℕ) →
    ∀p∈S, p.Prime → p≠2 → p≠5 → p%3=2 → p∣5^n.factorization 5+1 →
    (∀q : ℕ,q.Prime → q≠2 → q%3=2 → q∣5^n.factorization 5+1 → q=p) →
    ¬p∣n.factorization 5 → Even ((5^n.factorization 5+1).factorization p) →
    p^2∣5^(p-1)-1 → padicValNat 2 n≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.H3 := by
  rintro ⟨A,b₁⟩ ⟨B,b₂⟩ ⟨C,b₃⟩
  refine ⟨max A (max B C),?_⟩
  intro n good S hs hc five high h3 phase aPrimes res ev supply small large
  let e:=n.factorization 5
  let k:=padicValNat 2 e
  let u:=Nat.divMaxPow e 2
  have pos : e≠0 := by have h:=(((hs 5).mp five).1.pow_dvd_iff_le_factorization good.2.ne').mp ((hs 5).mp five).2.2; dsimp [e]; omega
  have eq : e=2^k*u := (Nat.pow_padicValNat_mul_divMaxPow 2 e).symm
  have uo : Odd u := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_divMaxPow (by decide : 1<2) pos (even_iff_two_dvd.mp h))
  have lo : 17≤k := by
    change 17≤padicValNat 2 e
    rw [←Nat.factorization_def e Nat.prime_two]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization pos).mp high
  have ex:=exclude_list good hs hc five res uo eq
  have n17 : k≠17 := fun hk => not_seventeen good hs hc five res uo (by rw [←hk]; exact eq)
  have even : Even e := even_iff_two_dvd.mpr ((by decide : 2∣131072).trans high)
  by_cases at18 : k=18
  · have eq18 : n.factorization 5=2^18*u := by rw [←at18]; exact eq
    have yy:=eighteen_forces good hs hc five uo eq18
    let row : (Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card=2 ∧ 5∈S ∧ 14155777∈S ∧
    (∀r∈n.primeFactors,r≠2 → r≠3 → r∉S → r%3=1)):=⟨good,hs,hc,five,yy,res⟩
    have odd : Odd (n.factorization 2) := Nat.odd_iff.mpr (by rw [Nat.factorization_def n Nat.prime_two];omega)
    obtain ⟨v5,vy⟩:=balances row odd uo eq18
    obtain ⟨sqa,sqc,ab,ac,bc⟩:=disjointComponents row odd
    exact (b₁ n good S hs hc five high h3 phase aPrimes res ev supply small large u uo eq18 yy
      (dyadicFloor row) v5 vy sqa sqc ab ac bc).trans (le_max_left _ _)
  have n19 : k≠19 := fun h => ex (by rw [h]; exact (by decide : 19∈([19,20,23,24,25,26,27,28,32,33,36,40,41,45,47,50,53,54,58,59,60,63,72,73,77,81,82,89,99,101,111,112,120,125,128,137,141,146,147,149] : List ℕ)))
  have n20 : k≠20 := fun h => ex (by rw [h]; exact (by decide : 20∈([19,20,23,24,25,26,27,28,32,33,36,40,41,45,47,50,53,54,58,59,60,63,72,73,77,81,82,89,99,101,111,112,120,125,128,137,141,146,147,149] : List ℕ)))
  have lower : 21≤k := by omega
  by_cases exceptional : ∃p : ℕ,p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣5^e+1
  · obtain ⟨p,pp,p2,pm,hit⟩:=exceptional
    obtain ⟨m,n5⟩:=captured good hs five res pp p2 pm hit
    have unique : ∀q : ℕ,q.Prime → q≠2 → q%3=2 → q∣5^e+1 → q=p := by
      intro q qp q2 qm qhit
      obtain ⟨mq,q5⟩:=captured good hs five res qp q2 qm qhit
      exact same_other hc five mq m q5 n5
    obtain ⟨avoid,v,w⟩:=singular good hs hc five res even pp p2 pm hit
    exact (b₃ n good S hs hc five high h3 phase aPrimes res ev supply small large k u uo eq lower ex p m pp p2 n5 pm hit unique avoid v w).trans ((le_max_right B C).trans (le_max_right A _))
  · have all : ∀p : ℕ,p.Prime → p≠2 → p∣5^e+1 → p%3=1 := by
      intro p pp p2 hit
      have not2 : p%3≠2 := fun h => exceptional ⟨p,pp,p2,h,hit⟩
      have nad : ¬3∣5^e+1 := by
        obtain ⟨v,h⟩:=even
        have v3:(5^e+1)%3=2 := by rw [h,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod];norm_num
        omega
      have not0 : p%3≠0 := fun h => nad ((Nat.dvd_of_mod_eq_zero h).trans hit)
      omega
    exact (b₂ n good S hs hc five high h3 phase aPrimes res ev supply small large k u uo eq lower ex all).trans ((le_max_left B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1

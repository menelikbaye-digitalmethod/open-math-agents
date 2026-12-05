import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1
import Mathlib

/-!
# Fermat factors in the branch with a repeated factor 3967

The Fermat cofactor argument and the twelve-index factor table are adapted from
@jaredsaintaubin's reduction in commit 3c090972f5, which uses the FermatSearch
factor list and the component and distinct-source lemmas of PR 39881.
Here three forced repeated primes are counted in residue class two modulo three.
At indices 15 and 25 an additional prime in residue class one forces a fifth
repeated prime. At the other listed indices, 3967 and the three forced primes
exhaust the repeated-prime set.
-/

/- Lucas primality certificates for factors of Fermat numbers. -/
namespace OMA.FermatCertificates

theorem prime15 : Nat.Prime 1214251009 := by
  refine lucas_primality 1214251009 (7 : ZMod 1214251009) ?_ (fun q hq hd => ?_)
  · rw [show 1214251009 - 1 = 1214251008 by decide]
    reduce_mod_char
  · have fac : 1214251009 - 1 = [2^21, 3^1, 193^1].prod := by decide
    rw [fac] at hd
    obtain ⟨d, hd, hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst q
      rw [show (1214251009 - 1) / 2 = 607125504 by decide]
      have powmod : (7 : ZMod 1214251009) ^ 607125504 = 1214251008 := by reduce_mod_char
      rw [powmod]
      decide
    · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst q
      rw [show (1214251009 - 1) / 3 = 404750336 by decide]
      have powmod : (7 : ZMod 1214251009) ^ 404750336 = 1178454085 := by reduce_mod_char
      rw [powmod]
      decide
    · have eq : q = 193 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst q
      rw [show (1214251009 - 1) / 193 = 6291456 by decide]
      have powmod : (7 : ZMod 1214251009) ^ 6291456 = 566651089 := by reduce_mod_char
      rw [powmod]
      decide

theorem prime25 : Nat.Prime 2170072644496392193 := by
  refine lucas_primality 2170072644496392193 (59 : ZMod 2170072644496392193) ?_ (fun q hq hd => ?_)
  · rw [show 2170072644496392193 - 1 = 2170072644496392192 by decide]
    reduce_mod_char
  · have fac : 2170072644496392193 - 1 = [2^27, 3^1, 487^1, 11066599^1].prod := by decide
    rw [fac] at hd
    obtain ⟨d, hd, hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst q
      rw [show (2170072644496392193 - 1) / 2 = 1085036322248196096 by decide]
      have powmod : (59 : ZMod 2170072644496392193) ^ 1085036322248196096 = 2170072644496392192 := by reduce_mod_char
      rw [powmod]
      decide
    · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst q
      rw [show (2170072644496392193 - 1) / 3 = 723357548165464064 by decide]
      have powmod : (59 : ZMod 2170072644496392193) ^ 723357548165464064 = 1791450705304494352 := by reduce_mod_char
      rw [powmod]
      decide
    · have eq : q = 487 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst q
      rw [show (2170072644496392193 - 1) / 487 = 4456001323401216 by decide]
      have powmod : (59 : ZMod 2170072644496392193) ^ 4456001323401216 = 549571463056999986 := by reduce_mod_char
      rw [powmod]
      decide
    · have eq : q = 11066599 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst q
      rw [show (2170072644496392193 - 1) / 11066599 = 196092100608 by decide]
      have powmod : (59 : ZMod 2170072644496392193) ^ 196092100608 = 502429092692521595 := by reduce_mod_char
      rw [powmod]
      decide

end OMA.FermatCertificates

namespace OMA.MixedFermat
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

/-- Every odd divisor of the unitary sum of one prime power divides the perfect number. -/
lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

lemma no_second_source {n p d r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hpr : p ≠ r) (hr : r.Prime) (hrn : r ∣ n)
    (hrsq : ¬ r^2 ∣ n) (hc : (s^2).Coprime 2) (hsr : s ∣ 1+r)
    (hssq : ¬ s^2 ∣ n) (hdiv : s ∣ p^d + 1) :
    n.factorization p % (2*d) ≠ d := by
  intro he
  obtain ⟨hpos,hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have her : n.factorization r = 1 := by
    have hle := mt (hr.pow_dvd_iff_le_factorization hpos.ne').mpr hrsq
    have hge := hr.factorization_pos_of_dvd hpos.ne' hrn
    omega
  have hds : s ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hdiv.trans (odd_multiple_factor he)
  have hs : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hpos.ne'⟩, Nat.mem_primeFactors.mpr ⟨hr,hrn,hpos.ne'⟩⟩
  have hsub := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^n.factorization x) hs
  rw [Finset.prod_insert (by simpa using hpr), Finset.prod_singleton, her, pow_one, hprod] at hsub
  apply hssq
  apply hc.dvd_of_dvd_mul_left
  simpa only [pow_two] using (Nat.mul_dvd_mul hds hsr).trans hsub

theorem sqResidue_correct (m k : ℕ) :
    (fun x : ℕ => x*x%m)^[k] (2%m) = (2:ℕ)^(2^k)%m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ (2:ℕ) k,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ _).symm

theorem dvdOfResidue {k m : ℕ} (pos : 1 < m) (value : ((fun x : ℕ => x*x%m)^[k] (2%m)) = m - 1) : m ∣ Nat.fermatNumber k := by
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.fermatNumber
  rw [Nat.add_mod,←sqResidue_correct,Nat.mod_eq_of_lt pos,value,Nat.sub_add_cancel (by omega),Nat.mod_self]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem residueDivisor {n k t m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n) (n5 : 5∣n)
    (threeSimple : ¬3^2∣n) (fiveSimple : ¬5^2∣n)
    (lk : 2≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (md : m ∣ Nat.fermatNumber k) (res : m%3=2) :
    ∃ p : ℕ, p.Prime ∧ p∣m ∧ p%3=2 ∧ p≠2 ∧ p^2∣n ∧ Even (n.factorization p) := by
  obtain ⟨p,pr,pm,mod⟩ := exists_prime_mod3 m res
  have pf := pm.trans md
  have ntwo : p≠2 := fun h=>(Nat.odd_fermatNumber k).not_two_dvd_nat (h ▸ pf)
  have nf : ¬5∣Nat.fermatNumber k := by
    have cop := Nat.coprime_fermatNumber_fermatNumber (m:=1) (n:=k) (by omega)
    exact (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mp (by simpa [Nat.fermatNumber] using cop)
  have nfive : p≠5 := fun h=>nf (h ▸ pf)
  have root := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^k)) 1
  rw [one_pow,←pow_mul,←eq] at root
  have pn := component_divisor hn Nat.prime_two n2
    (((Nat.prime_two.coprime_iff_not_dvd.mpr (fun dv=>ntwo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dv).symm))).symm)
    (pf.trans (show Nat.fermatNumber k ∣ 2^n.factorization 2+1 by simpa [Nat.fermatNumber] using root))
  have blocked := no_second_source (d:=1) (s:=3) (r:=5) hn pr pn nfive (by norm_num) n5 fiveSimple
    (by decide) (by decide) threeSimple (by simpa only [pow_one] using (show 3∣p+1 by omega))
  have even : Even (n.factorization p) := by
    rcases Nat.even_or_odd (n.factorization p) with yes|no
    · exact yes
    · exfalso
      apply blocked
      change n.factorization p%2=1
      obtain ⟨u,hu⟩ := no
      rw [hu]
      omega
  have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have pos := pr.factorization_pos_of_dvd n0 pn
  exact ⟨p,pr,pm,mod,ntwo,(pr.pow_dvd_iff_le_factorization n0).mpr (by omega),even⟩

theorem threeFromFactors {n k t a b r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (threeSimple : ¬3^2∣n) (fiveSimple : ¬5^2∣n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (lk : 2≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (ar : a%3=2) (br : b%3=2) (ab : a.Coprime b)
    (md : ((fun x : ℕ => x*x%(a*b))^[k] (2%(a*b)))=a*b-1)
    (rem : (((fun x : ℕ => x*x%((a*b)*(a*b)))^[k] (2%((a*b)*(a*b))))+1)%((a*b)*(a*b))=(a*b)*r)
    (rcop : r.Coprime (a*b)) : 3≤(S.filter (fun p => p%3=2)).card := by
  let M := a*b
  have ap : 1<a := by omega
  have bp : 1<b := by omega
  have mpos : 1 < M := by dsimp [M]; nlinarith
  have mdv : M∣Nat.fermatNumber k := dvdOfResidue mpos md
  obtain ⟨c,fc⟩ := mdv
  have fr : Nat.fermatNumber k % (M*M)=M*r := by
    change (2^(2^k)+1)%(M*M)=M*r
    rw [←Nat.mod_add_mod (2^(2^k)) (M*M) 1,←sqResidue_correct]
    exact rem
  rw [fc,Nat.mul_mod_mul_left] at fr
  have cr := Nat.mul_left_cancel (by omega : 0 < M) fr
  have mcc : M.Coprime c := by
    change M.gcd c=1
    rw [Nat.gcd_rec,cr,rcop.gcd_eq_one]
  have mr : M%3=1 := by dsimp [M]; rw [Nat.mul_mod,ar,br]
  have f3 : Nat.fermatNumber k % 3=2 := by
    obtain ⟨i,hi⟩ : ∃i,k=i+1 := ⟨k-1,by omega⟩
    have pow : (2:ℕ)^(2^k)%3=1 := by rw [hi,pow_succ',pow_mul,Nat.pow_mod]; norm_num
    unfold Nat.fermatNumber
    omega
  rw [fc,Nat.mul_mod,mr,one_mul,Nat.mod_mod] at f3
  have ad : a∣M := dvd_mul_right a b
  have bd : b∣M := dvd_mul_left b a
  have ask := fun (v : ℕ) (dv : v∣Nat.fermatNumber k) (rs : v%3=2) =>
    residueDivisor hn n2 n5 threeSimple fiveSimple lk odd eq dv rs
  obtain ⟨p,pp,pa,pm,p2,ps,_⟩ := ask a (ad.trans (fc ▸ dvd_mul_right M c)) ar
  obtain ⟨q,qp,qb,qm,q2,qs,_⟩ := ask b (bd.trans (fc ▸ dvd_mul_right M c)) br
  obtain ⟨w,wp,wc,wm,w2,ws,_⟩ := ask c (fc ▸ dvd_mul_left c M) f3
  have distinct {p q a b : ℕ} (pr : p.Prime) (pd : p∣a) (qd : q∣b) (cop : a.Coprime b) : p≠q := by
    rintro rfl
    exact pr.not_dvd_one (by simpa only [cop.gcd_eq_one] using Nat.dvd_gcd pd qd)
  have pq := distinct pp pa qb ab
  have pw := distinct pp (pa.trans ad) wc mcc
  have qw := distinct qp (qb.trans bd) wc mcc
  have sub : ({p,q,w}:Finset ℕ)⊆S.filter (fun p => p%3=2) := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_filter.mpr ⟨(hS p).mpr ⟨pp,p2,ps⟩,pm⟩,Finset.mem_filter.mpr ⟨(hS q).mpr ⟨qp,q2,qs⟩,qm⟩,Finset.mem_filter.mpr ⟨(hS w).mpr ⟨wp,w2,ws⟩,wm⟩⟩
  simpa [pq,pw,qw] using Finset.card_le_card sub


set_option maxRecDepth 4500 in
set_option maxHeartbeats 450000 in
theorem twelveRestricted {n k t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (threeSimple : ¬3^2∣n) (fiveSimple : ¬5^2∣n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (idx : k∈([9,11,12,13,15,18,19,25,30,36,77,284]:List ℕ)) : 3≤(S.filter (fun p => p%3=2)).card := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact threeFromFactors (a:=2424833) (b:=7455602825647884208337395736200454918783366342657) (r:=16047544146865790846851485334023118849214258869038859168) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=974849) (b:=3560841906445833920513) (r:=1332705293834229015138251381) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=114689) (b:=26017793) (r:=725581717398) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=2710954639361) (b:=2663848877152141313) (r:=227896617905053916014502585657) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=2327042503868417) (b:=168768817029516972383024127016961) (r:=36742872039837895006892899919583518754572747515) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=13631489) (b:=81274690703860512587777) (r:=747038899202493850734043305549) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=70525124609) (b:=37590055514133754286524446080499713) (r:=2024552128071305700804317645396975027316757095) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=25991531462657) (b:=204393464266227713) (r:=2324798924652629477571418069769) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=640126220763137) (b:=1095981164658689) (r:=428134798964429465636179023279) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=2748779069441) (b:=1033434552359452673) (r:=699007334567215327377784945389) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=256896736668108699625062401) (b:=3590715923977960355577974656860161) (r:=633071208467327994434841457352348544410675527540247203341907) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=13925050619474025980350702948110983522812772222325736088332991353008465916350934514925569) (b:=131957449045304910698095744085372069143037300769353295703839631164445734977400288187812709138433) (r:=1593056327094432769355946037037157817590926172296376903860307774281769731412102959094020698416980170473700808495993602523798729305700339734175524602518243842312589701922541604165024701) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


theorem mixed_contradiction {n k t q b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (many : 3≤(S.filter (fun p => p%3=2)).card) (hq : q.Prime) (hq2 : q≠2) (hqmod : q%3=1) (hne : q≠3967)
    (hb : b.Prime) (hb2 : b≠2) (hbn : ¬b∣n) (hsucc : b∣q+1) (hqF : q∣Nat.fermatNumber k)
    (h39 : 3967∈S) (hsize : S.card≤4) : False := by
  have cop {p : ℕ} (hp : p.Prime) (h2 : p≠2) : p.Coprime 2 :=
    hp.coprime_iff_not_dvd.mpr (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have lift := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^k)) 1
  rw [one_pow, ←pow_mul, ←eq] at lift
  have qn := component_divisor hn Nat.prime_two n2 (cop hq hq2)
    (hqF.trans (show Nat.fermatNumber k ∣ 2^n.factorization 2+1 by simpa [Nat.fermatNumber] using lift))
  have qS : q∈S := by
    refine (hS q).mpr ⟨hq,hq2,?_⟩
    by_contra h
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
    have e1 := hq.factorization_pos_of_dvd n0 qn
    have e2 := mt (hq.pow_dvd_iff_le_factorization n0).mpr h
    have es : n.factorization q=1 := by omega
    exact hbn (component_divisor hn hq qn (cop hb hb2) (by simpa [es] using hsucc))
  let T := S.filter (fun p => p%3=2)
  have h3 : 3≤T.card := many
  have nq : q∉T := by simp [T,hqmod]
  have n39 : 3967∉insert q T := by simp [T,Ne.symm hne]
  have sub : insert 3967 (insert q T) ⊆ S :=
    Finset.insert_subset h39 (Finset.insert_subset qS (Finset.filter_subset _ S))
  have hle := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem n39,Finset.card_insert_of_notMem nq] at hle
  omega
theorem phases {n k t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀z∈S, 128≤z ∧ S.card+3≤z) (n5 : 5∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (h39 : 3967∈S) (hs : S.card≤4) (odd : Odd t) (eq : padicValNat 2 n=2^k*t)
    (idx : k∈([9,11,12,13,15,18,19,25,30,36,77,284]:List ℕ)) :
    k≠15 ∧ k≠25 ∧ S.card=4 ∧ (S.filter (fun p => p%3=2)).card=3 := by
  have e := (Nat.factorization_def n Nat.prime_two).trans eq
  have n2 : 2∣n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at e
    obtain ⟨j,hj⟩ := odd
    have ht : 0<t := by omega
    have hp : 0<(2:ℕ)^k*t := Nat.mul_pos (by positivity) ht
    omega
  have noRep {p : ℕ} (hp : p.Prime) (h2 : p≠2) (hl : p<128) : ¬p^2∣n := by
    intro h
    exact (Nat.not_le_of_gt hl) (hmin _ ((hS p).mpr ⟨hp,h2,h⟩)).1
  have s3 := noRep (by decide : Nat.Prime 3) (by decide) (by decide)
  have s5 := noRep (by decide : Nat.Prime 5) (by decide) (by decide)
  have many := twelveRestricted hn n2 n5 s3 s5 hS odd e idx
  have simp13 : ¬13∣n := by
    intro h
    rcases small 13 (by decide) h (by decide) with h|h|h|h|h|h <;> omega
  have simp17 : ¬17∣n := by
    intro h
    rcases small 17 (by decide) h (by decide) with h|h|h|h|h|h <;> omega
  have ne15 : k≠15 := by
    rintro rfl
    exact mixed_contradiction hn n2 hS odd e many
      OMA.FermatCertificates.prime15 (by decide) (by decide) (by decide)
      (by decide : Nat.Prime 17) (by decide) simp17 (by decide)
      (dvdOfResidue (by decide) (by decide)) h39 hs
  have ne25 : k≠25 := by
    rintro rfl
    exact mixed_contradiction hn n2 hS odd e many
      OMA.FermatCertificates.prime25 (by decide) (by decide) (by decide)
      (by decide : Nat.Prime 13) (by decide) simp13 (by decide)
      (dvdOfResidue (by decide) (by decide)) h39 hs
  let T := S.filter (fun p => p%3=2)
  have h3 : 3≤T.card := many
  have n39 : 3967∉T := by simp [T]
  have sub : insert 3967 T ⊆ S := Finset.insert_subset h39 (Finset.filter_subset _ S)
  have hle := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem n39] at hle
  exact ⟨ne15,ne25,by omega,show T.card=3 by omega⟩

end OMA.MixedFermat

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H1_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p q, p ≠ q ∧ v p = 1 ∧ v q = 1 ∧ 7933 ∣ p+1 ∧ 8191 ∣ q+1 ∧
      ¬8191 ∣ p+1 ∧ ¬7933 ∣ q+1 ∧ (p = 63463 ∨ 1015423 ≤ p) ∧
      (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) →
    (∃ k t : ℕ, k ∈ ([9, 11, 12, 13, 18, 19, 30, 36, 77, 284] : List ℕ) ∧ Odd t ∧ a = 2^k*t) → S.card = 4 →
    (S.filter (fun p => p % 3 = 2)).card = 3 → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p q, p ≠ q ∧ v p = 1 ∧ v q = 1 ∧ 7933 ∣ p+1 ∧ 8191 ∣ q+1 ∧
      ¬8191 ∣ p+1 ∧ ¬7933 ∣ q+1 ∧ (p = 63463 ∨ 1015423 ≤ p) ∧
      (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) →
    ¬ (∃ k t : ℕ, k ∈ ([9, 11, 12, 13, 15, 18, 19, 25, 30, 36, 77, 284] : List ℕ) ∧ Odd t ∧ a = 2^k*t) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨M, active⟩ ⟨B, outside⟩
  refine ⟨max M B, ?_⟩
  intro n a v hn nonsquare S repetitions geometry weight four n3 n5 n7 n19
    supersets sixteen mod64 n31 small n607 n223 no433 no991 no1213 no1783 n3967
    seed anchor cap mod4096 mod8192 v7933 v8191 size power large distinct
  by_cases hit : (∃ k t : ℕ, k ∈ ([9, 11, 12, 13, 15, 18, 19, 25, 30, 36, 77, 284] : List ℕ) ∧ Odd t ∧ a = 2^k*t)
  · obtain ⟨k,t,idx,odd,eq⟩ := hit
    obtain ⟨not15,not25,card,residues⟩ := OMA.MixedFermat.phases
      hn repetitions geometry n5 small anchor cap odd eq idx
    have keep : k ∈ ([9, 11, 12, 13, 18, 19, 30, 36, 77, 284] : List ℕ) := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false, not15, not25, false_or] using idx
    exact (active n hn nonsquare S repetitions geometry weight four n3 n5 n7 n19 supersets sixteen mod64 n31 small n607 n223 no433 no991 no1213 no1783 n3967 seed anchor cap mod4096 mod8192 v7933 v8191 size power large distinct
      ⟨k,t,keep,odd,eq⟩ card residues).trans (le_max_left _ _)
  · exact (outside n hn nonsquare S repetitions geometry weight four n3 n5 n7 n19 supersets sixteen mod64 n31 small n607 n223 no433 no991 no1213 no1783 n3967 seed anchor cap mod4096 mod8192 v7933 v8191 size power large distinct
      hit).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H1_R2

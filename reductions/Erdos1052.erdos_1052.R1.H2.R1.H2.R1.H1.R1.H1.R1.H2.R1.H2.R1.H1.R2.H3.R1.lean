import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-! Repeated odd prime divisors in the remaining branch of #44380.
If the exponent of 2 in n is an odd multiple of 2^k, the Fermat number F_k divides n.
Every coprime piece of F_k that is 2 modulo 3 supplies a different prime with even
positive exponent, since the simple prime 5 already supplies the factor 3.
At twelve indices there are at least three such pieces. At index 12 there are seven.
The numerical inputs are from the FermatSearch factor list. All modular powers and
coprimality statements are checked here. The component and distinct-source lemmas
are from #39881. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1

namespace Fermat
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
    (rcop : r.Coprime (a*b)) : 3≤S.card := by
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
  obtain ⟨p,pp,pa,_,p2,ps,_⟩ := ask a (ad.trans (fc ▸ dvd_mul_right M c)) ar
  obtain ⟨q,qp,qb,_,q2,qs,_⟩ := ask b (bd.trans (fc ▸ dvd_mul_right M c)) br
  obtain ⟨w,wp,wc,_,w2,ws,_⟩ := ask c (fc ▸ dvd_mul_left c M) f3
  have distinct {p q a b : ℕ} (pr : p.Prime) (pd : p∣a) (qd : q∣b) (cop : a.Coprime b) : p≠q := by
    rintro rfl
    exact pr.not_dvd_one (by simpa only [cop.gcd_eq_one] using Nat.dvd_gcd pd qd)
  have pq := distinct pp pa qb ab
  have pw := distinct pp (pa.trans ad) wc mcc
  have qw := distinct qp (qb.trans bd) wc mcc
  have sub : ({p,q,w}:Finset ℕ)⊆S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨(hS p).mpr ⟨pp,p2,ps⟩,(hS q).mpr ⟨qp,q2,qs⟩,(hS w).mpr ⟨wp,w2,ws⟩⟩
  simpa [pq,pw,qw] using Finset.card_le_card sub

theorem countFactors {n k t : ℕ} {S : Finset ℕ} (D : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (s3 : ¬3^2∣n) (s5 : ¬5^2∣n) (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (lk : 2≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (data : ∀d∈D, d∣Nat.fermatNumber k ∧ d%3=2)
    (apart : ∀a∈D,∀b∈D,a≠b → a.Coprime b) : D.card≤S.card := by
  classical
  have choosePrime (d : ℕ) (hd : d∈D) : ∃ p : ℕ,p∈S ∧ p.Prime ∧ p∣d := by
    obtain ⟨p,pr,pd,_,p2,ps,_⟩ := residueDivisor hn n2 n5 s3 s5 lk odd eq (data d hd).1 (data d hd).2
    exact ⟨p,(hS p).mpr ⟨pr,p2,ps⟩,pr,pd⟩
  let f (d : ℕ) := if h : d∈D then (choosePrime d h).choose else 0
  have spec (d : ℕ) (h : d∈D) : f d∈S ∧ (f d).Prime ∧ f d∣d := by
    simpa [f,h] using (choosePrime d h).choose_spec
  apply Finset.card_le_card_of_injOn f (fun d h=>(spec d h).1)
  intro a ha b hb feq
  by_contra diff
  have cp := apart a ha b hb diff
  have da := (spec a ha).2.2
  have db : f a∣b := feq ▸ (spec b hb).2.2
  exact (spec a ha).2.1.not_dvd_one (by simpa only [cp.gcd_eq_one] using Nat.dvd_gcd da db)

theorem countWithCofactor {n k t M r : ℕ} {S : Finset ℕ} (D : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (s3 : ¬3^2∣n) (s5 : ¬5^2∣n) (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (lk : 2≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (mpos : 1 < M) (mres : M%3=1)
    (data : ∀d∈D, 1<d ∧ d∣M ∧ d%3=2) (apart : ∀a∈D,∀b∈D,a≠b → a.Coprime b)
    (md : ((fun x : ℕ => x*x%M)^[k] (2%M))=M-1)
    (rem : (((fun x : ℕ => x*x%(M*M))^[k] (2%(M*M)))+1)%(M*M)=M*r) (rcop : r.Coprime M) :
    D.card+1≤S.card := by
  have dv := dvdOfResidue mpos md
  obtain ⟨c,fc⟩ := dv
  have fr : Nat.fermatNumber k%(M*M)=M*r := by
    change (2^(2^k)+1)%(M*M)=M*r
    rw [←Nat.mod_add_mod (2^(2^k)) (M*M) 1,←sqResidue_correct]
    exact rem
  rw [fc,Nat.mul_mod_mul_left] at fr
  have cr := Nat.mul_left_cancel (by omega : 0 < M) fr
  have cop : M.Coprime c := by
    change M.gcd c=1
    rw [Nat.gcd_rec,cr,rcop.gcd_eq_one]
  have f3 : Nat.fermatNumber k%3=2 := by
    obtain ⟨i,hi⟩ : ∃i,k=i+1 := ⟨k-1,by omega⟩
    have pow : (2:ℕ)^(2^k)%3=1 := by rw [hi,pow_succ',pow_mul,Nat.pow_mod]; norm_num
    unfold Nat.fermatNumber
    omega
  rw [fc,Nat.mul_mod,mres,one_mul,Nat.mod_mod] at f3
  have new : c∉D := by
    intro h
    have one := cop.symm.eq_one_of_dvd (data c h).2.1
    exact (Nat.ne_of_gt (data c h).1) one
  have full : (insert c D).card≤S.card := by
    apply countFactors (insert c D) hn n2 n5 s3 s5 hS lk odd eq
    · intro x hx
      rcases Finset.mem_insert.mp hx with e|h
      · subst x
        exact ⟨fc ▸ dvd_mul_left c M,f3⟩
      · exact ⟨(data x h).2.1.trans (fc ▸ dvd_mul_right M c),(data x h).2.2⟩
    · intro a ha b hb ne
      by_cases ac : a=c
      · subst a
        have bin : b∈D := (Finset.mem_insert.mp hb).resolve_left ne.symm
        exact (Nat.Coprime.of_dvd_left (data b bin).2.1 cop).symm
      have ain : a∈D := (Finset.mem_insert.mp ha).resolve_left ac
      by_cases bc : b=c
      · subst b
        exact Nat.Coprime.of_dvd_left (data a ain).2.1 cop
      exact apart a ain b ((Finset.mem_insert.mp hb).resolve_left bc) ne
  simpa only [Finset.card_insert_of_notMem new] using full

set_option maxRecDepth 4500 in
set_option maxHeartbeats 450000 in
theorem twelveIndicesRequireThree {n k t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (threeSimple : ¬3^2∣n) (fiveSimple : ¬5^2∣n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (idx : k∈([9,11,12,13,15,18,19,25,30,36,77,284]:List ℕ)) : 3≤S.card := by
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

set_option maxRecDepth 5500 in
set_option maxHeartbeats 650000 in
theorem sevenAtTwelve {n t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (s3 : ¬3^2∣n) (s5 : ¬5^2∣n) (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (odd : Odd t) (eq : n.factorization 2=2^12*t) : 7≤S.card := by
  let D := ([114689,26017793,63766529,190274191361,1256132134125569,568630647535356955169033410940867804839360742060818433]:List ℕ).toFinset
  have nD : D.card=6 := by decide
  have bound := countWithCofactor (M:=25860116183332395113497853167940236083358054650286886725246241569916604094012679963198712829716480001) (r:=5113836310833368134417156569665335880249604568127492426357447092075704992683750518490976946529413002) D hn n2 n5 s3 s5 hS
    (by decide : 2≤12) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [nD] using bound

theorem oddMultiplier {a k : ℕ} (phase : a%(2^(k+1))=2^k) : ∃t : ℕ, Odd t ∧ a=2^k*t := by
  let u := a/(2^(k+1))
  refine ⟨2*u+1,⟨u,rfl⟩,?_⟩
  have h := Nat.div_add_mod a (2^(k+1))
  rw [phase] at h
  calc
    a = 2^(k+1)*u+2^k := h.symm
    _ = 2^k*(2*u+1) := by rw [pow_succ]; ring

end Fermat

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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    S.card = 2 →
    (∀ k ∈ ([9,11,12,13,15,18,19,25,30,36,77,284] : List ℕ), padicValNat 2 n % (2^(k+1)) ≠ 2^k) →
    padicValNat 2 n ≤ A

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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    3 ≤ S.card →
    (padicValNat 2 n % 8192 = 4096 → 7 ≤ S.card) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap hD hqr card
  have ep : n.factorization 2=padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have nd : 2∣n := Nat.dvd_of_factorization_pos (by rw [ep]; exact (lt_of_lt_of_le (by decide : 0<48) h48).ne')
  have simple {p : ℕ} (pr : p.Prime) (ne : p≠2) (small : p<25000) : ¬p^2∣n :=
    fun sq => (Nat.not_le_of_gt small) (hge p ((hS p).mpr ⟨pr,ne,sq⟩))
  have s3 := simple Nat.prime_three (by decide) (by decide)
  have s5 := simple (by norm_num : Nat.Prime 5) (by decide) (by decide)
  by_cases two : S.card=2
  · apply le_trans (hA n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap hD hqr two ?_) (le_max_left _ _)
    intro k mem phase
    obtain ⟨t,odd,eq⟩ := Fermat.oddMultiplier phase
    have three := Fermat.twelveIndicesRequireThree hn nd h5 s3 s5 hS odd (ep.trans eq) mem
    exact (by decide : ¬3≤(2:ℕ)) (by simpa only [two] using three)
  · apply le_trans (hB n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap hD hqr (lt_of_le_of_ne card (fun e => two e.symm)) ?_) (le_max_right _ _)
    intro phase
    have h : padicValNat 2 n%(2^(12+1))=2^12 := by simpa only [show 2^(12+1)=(8192:ℕ) by decide,show 2^12=(4096:ℕ) by decide] using phase
    obtain ⟨t,odd,eq⟩ := Fermat.oddMultiplier h
    exact Fermat.sevenAtTwelve hn nd h5 s3 s5 hS odd (ep.trans eq)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1

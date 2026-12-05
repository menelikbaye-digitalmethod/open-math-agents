import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3

/-! Simple prime factors and roots of their divisibility paths. -/

namespace NoFive
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child path_bound kernel_balance two_dvd_of_isUnitaryPerfect two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

theorem triple_form {p r z : ℕ} (hp : Odd p) (hr : 7≤r) (hz : r<z)
    (h : ∀ d : ℕ, d.Prime → d ∣ p+1 → d=2 ∨ d=r ∨ d=z) :
    ∃ i j k : ℕ, p+1 = 2^(i+1)*r^j*z^k := by
  classical
  let s : Finset ℕ := {2,r,z}
  let f := (p+1).factorization
  have h0 : p+1≠0 := by omega
  have hsub : (p+1).primeFactors ⊆ s := by
    intro d hd
    have ⟨hdp,hdv,_⟩ := Nat.mem_primeFactors.mp hd
    simpa [s] using h d hdp hdv
  have E := Nat.prod_primeFactors_pow_factorization h0
  have eq : (∏ q∈(p+1).primeFactors, q^(f q)) = ∏ q∈s, q^(f q) := by
    apply Finset.prod_subset hsub
    intro q _ hq
    have hf : f q=0 := by
      by_contra hne
      exact hq (by rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
    simp [hf]
  have htwo : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := hp; exact ⟨k+1,by omega⟩
  have hf : 1≤f 2 := (Nat.prime_two.pow_dvd_iff_le_factorization h0).mp (by simpa using htwo)
  refine ⟨f 2-1,f r,f z,?_⟩
  rw [Nat.sub_add_cancel hf]
  have h2r : (2:ℕ)≠r := by omega
  have h2z : (2:ℕ)≠z := by omega
  simpa [s,h2r,h2z,hz.ne,mul_assoc] using E.trans eq

theorem path_roots {n r z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : 7≤r) (hz : r<z)
    (squares : ∀ q, q ∈ ({r,z}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (nf : ¬5∣n) (simple : ∀ q ∈ n.primeFactors, q≠2 → n.factorization q=1 → q%3≠2)
    (w : ℕ→ℚ)
    (start : ∀ p : ℕ, p.Prime → 7≤p → p%6=1 → p%5≠4 → 1+1/(p:ℚ)≤w p)
    (step : ∀ c p : ℕ, c.Prime → 7≤c → c%6=1 → c%5≠4 →
      p.Prime → 7≤p → p%6=1 → p%5≠4 → c∣p+1 → (1+1/(c:ℚ))*w p≤w c) :
    ∃ L : Finset ℕ, (∀ p∈L, p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p≠r ∧ p≠z ∧
        ∃ i j k : ℕ, p+1=2^(i+1)*r^j*z^k) ∧
      (∏ p∈(n.primeFactors.erase 2).filter (fun p => p ∉ ({3,r,z}:Finset ℕ)), (1+1/(p:ℚ))) ≤
        ∏ p∈L,w p := by
  classical
  let N : Finset ℕ := {3,r,z}
  let P := (n.primeFactors.erase 2).filter fun p => p∉N
  have simp_exp : ∀ q∈n.primeFactors, q≠2 → q∉N → n.factorization q=1 := by
    intro q hq hq2 hout
    have pos := fact_pos hq
    by_contra he
    have pp := Nat.prime_of_mem_primeFactors hq
    have mem := (squares q).mpr ⟨pp,hq2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact hout (by simpa [N] using Or.inr (show q=r ∨ q=z by simpa using mem))
  have hP (p) (hp : p∈P) : p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p≠r ∧ p≠z := by
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hm⟩ := Finset.mem_erase.mp he
    have ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hm
    have pe := simp_exp p hm h2 ho
    have pm := simple p hm h2 pe
    have h3 : p≠3 := by intro h; subst p; exact ho (by simp [N])
    have hmod : p%3≠0 := by
      intro heq
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero heq)).symm
    have oddp := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have pbig := pp.two_le
    have pf : p%5≠4 := by
      intro m
      apply nf
      apply Erdos1052H2R3.factor_dvd_n (d:=1) hn pp pn (by decide : Nat.Prime 5) (by decide)
      · simp [pe]
      · rw [pow_one,Nat.dvd_iff_mod_eq_zero]; omega
    exact ⟨pp,by omega,by omega,pf,fun h => ho (by simp [N,h]),fun h => ho (by simp [N,h])⟩
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have hprime : ∀ p∈P, p.Prime ∧ p≠2 := fun p hp => ⟨(hP p hp).1,by have := (hP p hp).2.1; omega⟩
  have base : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v∈(n.primeFactors.erase 2).filter (fun v => v∈N), v^n.factorization v) → c∈N := by
    intro c hc hd
    obtain ⟨v,hv,hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv',hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  obtain ⟨g,hg⟩ := exists_child N
  let L := P.filter fun q => g q∉P
  have ge {p} (hp:p∈P) (hn1:g p≠1) : g p∈P := by
    obtain ⟨hgp,hg2,hgN⟩ := (hg p).2.2.1 hn1
    exact hf.1 _ hgp hg2 hgN p hp (hg p).1
  have pbound := path_bound g w _ P rfl (fun p hp => by have := (hP p hp).2.1; omega) (by
    intro p hp hp'
    have cp := (hP _ hp').1
    have pp := (hP _ hp).1
    have le := two_mul_le cp (hprime _ hp').2 pp (hprime _ hp).2 (hg p).1
    have := cp.two_le
    omega) (by
    intro p hp q hq hgP eq
    have cprime := (hP _ hgP).1
    have hn1 := cprime.ne_one
    obtain ⟨_,h2,hN⟩ := (hg p).2.2.1 hn1
    exact hf.2.2.1 _ cprime h2 hN p hp q hq (hg p).1 (eq.symm ▸ (hg q).1)) (by
    intro p hp
    obtain ⟨pp,big,modd,modf,_⟩ := hP p hp
    exact start p pp big modd modf) (by
    intro p hp hgp
    obtain ⟨cp,cb,cm,cf,_⟩ := hP _ hgp
    obtain ⟨pp,pb,pm,pf,_⟩ := hP _ hp
    exact step _ p cp cb cm cf pp pb pm pf (hg p).1)
  refine ⟨L,?_,pbound⟩
  intro p hp
  obtain ⟨hpP,hnot⟩ := Finset.mem_filter.mp hp
  obtain ⟨pp,big,modd,modf,rne,zne⟩ := hP p hpP
  have hg1 : g p=1 := by by_contra he; exact hnot (ge hpP he)
  refine ⟨pp,big,modd,modf,rne,zne,triple_form (pp.odd_of_ne_two (by omega)) hr hz ?_⟩
  intro d dp dvd
  by_cases d2 : d=2
  · exact Or.inl d2
  · have H := (hg p).2.1 hg1 d dp d2 dvd
    have hd3 : d≠3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd dvd; omega
    simpa [N,hd3,d2] using H


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

theorem abundance_two {n r z b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (hb : 1 ≤ b) (ha : b ≤ padicValNat 2 n) (hr : 7 ≤ r) (hz : r < z)
    (squares : ∀ q, q ∈ ({r,z}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n) :
    2 ≤ (1+(1:ℚ)/2^b)*(4/3)*(1+1/(r:ℚ)^2)*(1+1/(z:ℚ)^2)*
      ∏ p∈(n.primeFactors.erase 2).filter (fun p => p ∉ ({3,r,z}:Finset ℕ)), (1+1/(p:ℚ)) := by
  classical
  let a := padicValNat 2 n
  let T := (n.primeFactors.erase 2).erase 3
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3,r,z}:Finset ℕ))
  let f := fun p : ℕ => (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p
  have rep {q : ℕ} (hq : q∈({r,z}:Finset ℕ)) : q∈T ∧ 2≤n.factorization q := by
    obtain ⟨pp,ntwo,dd⟩ := (squares q).mp hq
    have e := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp dd
    have neq3 : q≠3 := by intro he; subst q; omega
    exact ⟨mem_erase.mpr ⟨neq3,mem_erase.mpr ⟨ntwo,Nat.mem_primeFactors.mpr
      ⟨pp,dvd_trans (dvd_pow_self q (by decide : 2≠0)) dd,hn.2.ne'⟩⟩⟩,e⟩
  have rr := rep (Finset.mem_insert_self r {z})
  have zz := rep (show z∈({r,z}:Finset ℕ) by simp)
  have sep : (T.erase r).erase z = P := by
    ext p
    simp [T,P,and_left_comm,and_assoc,and_comm]
  have ff {q : ℕ} (qp : 1 < q) : f q = 1+1/(q:ℚ)^n.factorization q := by
    have pq : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
    dsimp [f]
    field_simp <;> ring
  have fb {q : ℕ} (qp : 1<q) (ex : 2≤n.factorization q) : f q ≤ 1+1/(q:ℚ)^2 := by
    rw [ff qp]
    have ge : (1:ℚ) ≤ q := by exact_mod_cast (show 1≤q by omega)
    gcongr
  have same : ∏ p∈P, f p = ∏ p∈P, (1+1/(p:ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨he,hout⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hmem⟩ := Finset.mem_erase.mp he
    have pp := Nat.prime_of_mem_primeFactors hmem
    have e : n.factorization p=1 := by
      have pos := fact_pos hmem
      by_contra hh
      have pin := (squares p).mpr ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
      exact hout (Finset.mem_insert_of_mem pin)
    rw [ff pp.one_lt,e,pow_one]
  have splitProd : ∏ p∈T, f p = f r*f z*(∏ p∈P,(1+1/(p:ℚ))) := by
    rw [← Finset.mul_prod_erase T f rr.1,← Finset.mul_prod_erase (T.erase r) f
      (Finset.mem_erase.mpr ⟨hz.ne',zz.1⟩),sep,same,mul_assoc]
  have exactProd : 2 = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈T,f p) := by
    change 2 = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈(n.primeFactors.erase 2).erase 3,
      ((1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p))
    rw [Erdos1052H2R3.weight_R_eq hn h3]
    change 2 = (1+(1:ℚ)/2^a)*(4/3)*(3*2^(a-1)/(1+2^a))
    have a1 : a = (a-1)+1 := by dsimp [a]; omega
    have pwr : (2:ℚ)^a = 2*(2:ℚ)^(a-1) := by nth_rw 1 [a1]; rw [pow_succ,mul_comm]
    rw [pwr]
    have pos : (0:ℚ)<2^(a-1) := by positivity
    field_simp <;> ring
  have base : 1+(1:ℚ)/2^a ≤ 1+1/2^b := by
    have aa : b≤a := ha
    gcongr <;> norm_num
  have fr := fb (q:=r) (by omega) rr.2
  have fz := fb (q:=z) (by omega) zz.2
  have fq (p : ℕ) : 0≤f p := by dsimp [f]; positivity
  have prodpos : 0≤∏ p∈P,(1+1/(p:ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
  change 2 ≤ _ * (∏ p∈P,(1+1/(p:ℚ)))
  calc
    2 = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈T,f p) := exactProd
    _ = (1+(1:ℚ)/2^a)*(4/3)*f r*f z*(∏ p∈P,(1+1/(p:ℚ))) := by rw [splitProd]; ring
    _ ≤ _ := by gcongr


open Finset

theorem small_simple_prod (P : Finset ℕ) (facts : ∀ p∈P, p.Prime ∧ 7≤p)
    {d : ℕ} (hc : P.card≤d+1) :
    (∏ p∈P,(1+1/(p:ℚ))) ≤ (8/7)*(12/11)^d := by
  classical
  have pw : ∀ p∈P, (1+1/(p:ℚ)) ≤ (12/11)* (if p=7 then (22/21:ℚ) else 1) := by
    intro p hp
    obtain ⟨pp,big⟩ := facts p hp
    by_cases se : p=7
    · subst p; norm_num
    · have hi : 11≤p := by
        by_contra hh
        interval_cases p <;> first | omega | norm_num at pp
      have qh : (11:ℚ)≤p := by exact_mod_cast hi
      rw [if_neg se,mul_one]
      have inv : 1/(p:ℚ) ≤ 1/11 := by gcongr <;> norm_num
      linarith
  have hhom := Finset.prod_le_prod (fun p (_:p∈P) => (by positivity : (0:ℚ)≤1+1/(p:ℚ))) pw
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_ite_eq'] at hhom
  have j : (if 7∈P then (22/21:ℚ) else 1) ≤ 22/21 := by split <;> norm_num
  have powb : (12/11:ℚ)^P.card ≤ (12/11)^(d+1) := pow_le_pow_right₀ (by norm_num) hc
  calc
    _ ≤ _ := hhom
    _ ≤ (12/11:ℚ)^(d+1)*(22/21) := mul_le_mul powb j (by split <;> norm_num) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem small_exponents {n r z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (ha : padicValNat 2 n ≤ 6) (hr : 7 ≤ r) (hz : r<z)
    (nf : ¬5∣n) (squares : ∀ q, q ∈ ({r,z}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n) : False := by
  classical
  let T := (n.primeFactors.erase 2).erase 3
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3,r,z}:Finset ℕ))
  let a := padicValNat 2 n
  have inT {q : ℕ} (hq:q∈({r,z}:Finset ℕ)) : q∈T := by
    obtain ⟨pp,h2,dd⟩ := (squares q).mp hq
    have nq : q≠3 := by
      rintro rfl
      have := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp dd
      omega
    exact mem_erase.mpr ⟨nq,mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr
      ⟨pp,dvd_trans (dvd_pow_self q (by decide : 2≠0)) dd,hn.2.ne'⟩⟩⟩
  have rr := inT (Finset.mem_insert_self r {z})
  have zz := inT (show z∈({r,z}:Finset ℕ) by simp)
  have sep : (T.erase r).erase z = P := by ext p; simp [T,P,and_left_comm,and_assoc,and_comm]
  have cc : P.card+2=T.card := by
    rw [←sep,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz.ne',zz⟩),Finset.card_erase_of_mem rr]
    have two : 2≤T.card := by
      have sub : ({r,z}:Finset ℕ) ⊆ T := fun _ h => inT h
      simpa [hz.ne] using Finset.card_le_card sub
    omega
  have lc : T.card+1≤a := by
    have sum := Erdos1052H2R3.v2_sum_eq hn h3
    have l : ∑ _p∈T, 1 ≤ ∑ p∈T,padicValNat 2 (1+p^n.factorization p) := by
      apply Finset.sum_le_sum
      intro p hp
      have he := (mem_erase.mp (mem_erase.mp hp).2)
      exact Erdos1052H2R3.one_le_v2_odd_pow_add_one (Nat.prime_of_mem_primeFactors he.2) he.1
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at l
    change (∑ p∈T,padicValNat 2 (1+p^n.factorization p))+1=a at sum
    omega
  have members : ∀ p∈P, p.Prime ∧ 7≤p := by
    intro p hp
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨neq,hm⟩ := Finset.mem_erase.mp he
    have ⟨pp,dvd,_⟩ := Nat.mem_primeFactors.mp hm
    have p3 : p≠3 := by intro e; subst p; exact ho (by simp)
    have p5 : p≠5 := by rintro rfl; exact nf dvd
    refine ⟨pp,?_⟩
    by_contra hh
    interval_cases p <;> first | omega | norm_num at pp
  have repBound (q : ℕ) (big : 7≤q) : 1+1/(q:ℚ)^2 ≤ 50/49 := by
    have rq : (7:ℚ) ≤ q := by exact_mod_cast big
    have pq : 1/(q:ℚ)^2 ≤ 1/7^2 := by gcongr <;> norm_num
    linarith
  have rle := repBound r hr
  have zle := repBound z (by omega)
  have ppos : 0 ≤ ∏ p∈P,(1+1/(p:ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
  have h6 : a≤6 := ha
  by_cases low : a≤4
  · have b := abundance_two (b:=3) hn h3 (by decide) (show 3≤a by omega) hr hz squares
    have pr := small_simple_prod (d:=0) P members (by omega)
    have impossible : (1+(1:ℚ)/2^3)*(4/3)*(1+1/(r:ℚ)^2)*(1+1/(z:ℚ)^2)*
        (∏ p∈P,(1+1/(p:ℚ))) ≤ (1+1/2^3)*(4/3)*(50/49)*(50/49)*((8/7)*(12/11)^0) := by gcongr
    exact (by norm_num : ¬ (2:ℚ) ≤ (1+1/2^3)*(4/3)*(50/49)*(50/49)*((8/7)*(12/11)^0)) (b.trans impossible)
  · have b := abundance_two (b:=5) hn h3 (by decide) (show 5≤a by omega) hr hz squares
    have pr := small_simple_prod (d:=2) P members (by omega)
    have impossible : (1+(1:ℚ)/2^5)*(4/3)*(1+1/(r:ℚ)^2)*(1+1/(z:ℚ)^2)*
        (∏ p∈P,(1+1/(p:ℚ))) ≤ (1+1/2^5)*(4/3)*(50/49)*(50/49)*((8/7)*(12/11)^2) := by gcongr
    exact (by norm_num : ¬ (2:ℚ) ≤ (1+1/2^5)*(4/3)*(50/49)*(50/49)*((8/7)*(12/11)^2)) (b.trans impossible)

end NoFive

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1
open Finset

/-- A rational path-weight certificate, independent of a unitary perfect number. -/
def H1 : Prop :=
  ∃ w : ℕ → ℚ,
    (∀ p : ℕ, p.Prime → 7≤p → p%6=1 → p%5≠4 → 1+1/(p:ℚ)≤w p) ∧
    (∀ c p : ℕ, c.Prime → 7≤c → c%6=1 → c%5≠4 →
      p.Prime → 7≤p → p%6=1 → p%5≠4 → c∣p+1 → (1+1/(c:ℚ))*w p≤w c) ∧
    ∀ r z : ℕ, r.Prime → z.Prime → 7≤r → r<z → ∀ L : Finset ℕ,
      (∀ p∈L, p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p≠r ∧ p≠z ∧
        ∃ i j k : ℕ, p+1=2^(i+1)*r^j*z^k) →
      (1+(1:ℚ)/2^7)*(4/3)*(1+1/(r:ℚ)^2)*(1+1/(z:ℚ)^2)*(∏ p∈L,w p) < 2

/-- Only the branch with at least three repeated odd primes needs a bound. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 25 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    ¬ 5 ∣ n →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

/-- Two repeated odd primes are impossible for every binary exponent under the
path-weight certificate and the simple-prime residue hypothesis. -/
theorem excludes_two (certificate : H1) {n r z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (hr : 7≤r) (hz : r<z) (nf : ¬5∣n)
    (hs : ∀ q, q ∈ ({r,z}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (simple : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3≠2) : False := by
  by_cases small : padicValNat 2 n≤6
  · exact NoFive.small_exponents hn h3 small hr hz nf hs
  obtain ⟨w,start,step,upper⟩ := certificate
  have rp := ((hs r).mp (Finset.mem_insert_self ..)).1
  have zp := ((hs z).mp (show z∈({r,z}:Finset ℕ) by simp)).1
  obtain ⟨L,roots,lower⟩ := NoFive.path_roots hn hr hz hs nf simple w start step
  have low := NoFive.abundance_two (b:=7) hn h3 (by decide) (by omega) hr hz hs
  have high := upper r z rp zp hr hz L roots
  exact (not_le_of_gt high) (low.trans (mul_le_mul_of_nonneg_left lower (by positivity)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3.H2 := by
  rintro certificate ⟨A,bound⟩
  refine ⟨A,?_⟩
  intro n hn S hs hc hbad h3 h6 ha hpar hsum nf h5 h7 h11 simple heven hprime hsupply
  by_cases three : 3≤S.card
  · exact bound n hn S hs three hbad h3 h6 ha hpar hsum nf h5 h7 h11 simple heven hprime hsupply
  obtain ⟨x,y,diff,hxy⟩ := Finset.card_eq_two.mp (show S.card=2 by omega)
  have pair : ∃ r z : ℕ, r<z ∧ S={r,z} := by
    rcases lt_or_gt_of_ne diff with h | h
    · exact ⟨x,y,h,hxy⟩
    · exact ⟨y,x,h,by rw [hxy,Finset.pair_comm]⟩
  obtain ⟨r,z,hz,rfl⟩ := pair
  have ⟨rp,r2,rd⟩ := (hs r).mp (Finset.mem_insert_self ..)
  have hr : 7≤r := by
    by_contra hh
    have h5r : r≠5 := by rintro rfl; exact nf (dvd_trans (by decide : 5∣5^2) rd)
    have h3r : r≠3 := by
      rintro rfl
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp rd
      omega
    interval_cases r <;> first | omega | norm_num at rp
  exact (excludes_two certificate hn h3 hr hz nf hs simple).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1

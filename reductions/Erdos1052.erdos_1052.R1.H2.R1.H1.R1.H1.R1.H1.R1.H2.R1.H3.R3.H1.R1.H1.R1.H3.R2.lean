import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1

/-! The ten mandatory primes leave an odd supply of 3² · 11 · 13 · 31 · 37.
A rational price for each available valuation bounds the Euler product unless
the least remaining prime is at most 61. A direct check then leaves 43, 47,
and 61. Each hypothesis removes this least prime and gives the new supply.

The ten-prime cancellation comes from @sobrien032 in PR 82324. The valuation
argument uses the path estimate for Mersenne primes from @adammcarter's
ancestor reduction. @rautej1 reported the seven-start search in note 432095.
-/
-- uses note #432095
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2
open Finset

/-- After removing the ten fixed primes and 43, the residual odd supply is 5770557. -/
def H1 : Prop :=
  ∀Q : Finset ℕ, (∀q∈Q,q.Prime ∧ 43<q ∧ q≠137 ∧ q≠547) →
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*5770557*(∏q∈Q,q)) →
    2^24*(∏q∈Q,(q+1)) < 3*5770557*(∏q∈Q,q) →
    2^256*(3*5770557)*(∏q∈Q,q) ≤ (2^256+1)*(2^24)*(∏q∈Q,(q+1)) → False

/-- After removing the ten fixed primes and 47, the residual odd supply is 23126961. -/
def H2 : Prop :=
  ∀Q : Finset ℕ, (∀q∈Q,q.Prime ∧ 47<q ∧ q≠137 ∧ q≠547) →
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*23126961*(∏q∈Q,q)) →
    2^26*(∏q∈Q,(q+1)) < 3*23126961*(∏q∈Q,q) →
    2^256*(3*23126961)*(∏q∈Q,q) ≤ (2^256+1)*(2^26)*(∏q∈Q,(q+1)) → False

/-- After removing the ten fixed primes and 61, the residual odd supply is 2904759. -/
def H3 : Prop :=
  ∀Q : Finset ℕ, (∀q∈Q,q.Prime ∧ 61<q ∧ q≠137 ∧ q≠547) →
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*2904759*(∏q∈Q,q)) →
    2^23*(∏q∈Q,(q+1)) < 3*2904759*(∏q∈Q,q) →
    2^256*(3*2904759)*(∏q∈Q,q) ≤ (2^256+1)*(2^23)*(∏q∈Q,(q+1)) → False

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti B_nonneg two_mul_le two_pow_of_no_odd_prime tail_bound)

private theorem primeProductVal (R : Finset ℕ) (pr : ∀q∈R,Nat.Prime q) (f : ℕ) :
    (∏q∈R,q).factorization f=if f∈R then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun q hq=>(pr q hq).ne_zero),Finsupp.finsetSum_apply]
  have single (q : ℕ) (hq : q∈R) : q.factorization f=if f=q then 1 else 0 := by
    rw [(pr q hq).factorization,Finsupp.single_apply]; simp [eq_comm]
  rw [sum_congr rfl single]
  simp

private theorem valuationBudget {R : Finset ℕ} {K a : ℕ} (nz : K≠0) (pr : ∀q∈R,Nat.Prime q)
    (ledger : (∏q∈R,(q+1)) ∣ 2^a*K*(∏q∈R,q)) {f : ℕ} (fp : f.Prime) (odd : f≠2) :
    (∑q∈R,(q+1).factorization f) ≤ K.factorization f + (if f∈R then 1 else 0) := by
  have rs := prod_ne_zero_iff.mpr (fun q hq=>(pr q hq).ne_zero)
  have sp : (∏q∈R,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _=>Nat.succ_ne_zero q)
  have bp : (2:ℕ)^a≠0 := by positivity
  have v := (Nat.factorization_le_iff_dvd sp (Nat.mul_ne_zero (Nat.mul_ne_zero bp nz) rs)).mpr ledger f
  have z : (2^a).factorization f=0 := Nat.factorization_eq_zero_of_not_dvd (fun dv=>
    odd ((Nat.prime_dvd_prime_iff_eq fp Nat.prime_two).mp (fp.dvd_of_dvd_pow dv)))
  simpa only [Nat.factorization_prod (fun q _=>Nat.succ_ne_zero q),Finsupp.finsetSum_apply,
    Nat.factorization_mul (Nat.mul_ne_zero bp nz) rs,Nat.factorization_mul bp nz,Finsupp.add_apply,
    primeProductVal R pr,z,zero_add] using v

private theorem multiplicativeDual {R F : Finset ℕ} (sub : R⊆F) (v : ℕ→ℕ→ℕ) (extra e : ℕ→ℕ)
    (c w slack : ℕ→ℚ) (one : ∀r∈F,1≤c r) (wp : ∀p∈R,0≤w p) (sp : ∀p∈R,0≤ slack p)
    (ledger : ∀r∈F,(∑p∈R,v p r)≤extra r+(if r∈R then e r else 0))
    (each : ∀p∈R,w p*c p^e p≤ slack p*(∏r∈F,c r^v p r)) :
    (∏p∈R,w p)≤(∏p∈R,slack p)*(∏r∈F,c r^extra r) := by
  classical
  have rep : (∏r∈F,c r^(if r∈R then e r else 0))=∏r∈R,c r^e r := by
    have eq : F.filter (fun r=>r∈R)=R := by ext r; simpa only [mem_filter] using and_iff_right_of_imp (fun h=>sub h)
    calc
      _ = ∏r∈F,(if r∈R then c r^e r else 1) := prod_congr rfl (fun r _=>by split_ifs <;> simp_all)
      _ = ∏r∈F.filter (fun r=>r∈R),c r^e r := (prod_filter ..).symm
      _ = _ := by rw [eq]
  have cap : (∏p∈R,∏r∈F,c r^v p r)≤(∏r∈F,c r^extra r)*(∏p∈R,c p^e p) := by
    rw [prod_comm,←rep,←prod_mul_distrib]
    apply prod_le_prod
    · exact fun r hr=>prod_nonneg (fun _ _=>pow_nonneg (zero_le_one.trans (one r hr)) _)
    intro r hr
    rw [prod_pow_eq_pow_sum,←pow_add]
    exact pow_le_pow_right₀ (one r hr) (ledger r hr)
  have pos : (0:ℚ)<∏p∈R,c p^e p := prod_pos (fun p hp=>pow_pos (lt_of_lt_of_le zero_lt_one (one p (sub hp))) _)
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = ∏p∈R,(w p*c p^e p) := (prod_mul_distrib).symm
    _ ≤ ∏p∈R,(slack p*(∏r∈F,c r^v p r)) := prod_le_prod
      (fun p hp=>mul_nonneg (wp p hp) (pow_nonneg (zero_le_one.trans (one p (sub hp))) _)) each
    _ = _ := prod_mul_distrib
    _ ≤ (∏p∈R,slack p)*((∏r∈F,c r^extra r)*(∏p∈R,c p^e p)) :=
      mul_le_mul_of_nonneg_left cap (prod_nonneg sp)
    _ = _ := by ring

private theorem finiteDualCut {R : Finset ℕ} {K D H M : ℕ} (nz : K≠0) (oddK : ¬2∣K)
    (pr : ∀p∈R,p.Prime ∧ 3<p) (sep : ∀p∈R,¬p∣K)
    (led : ∃a : ℕ,(∏p∈R,(p+1))∣2^a*K*(∏p∈R,p))
    (near0 : 2^256*(3*K)*(∏p∈R,p)≤(2^256+1)*D*(∏p∈R,(p+1)))
    (A S : Finset ℕ) (c t : ℕ→ℚ) (hh : 2≤H) (hm : 4≤M)
    (costOne : ∀r,2≤r → 1≤c r) (below : ∀r,2≤r → c r≤((r:ℚ)/((r:ℚ)-1)))
    (defaultC : ∀r,r∉A → c r=((r:ℚ)/((r:ℚ)-1))) (high : ∀r∈A,(((H:ℚ)+1)/((H:ℚ)-1))≤c r)
    (tOne : ∀p,1≤t p) (defaultT : ∀p,p∉S → t p=1)
    (mers : ∀p∈R,H≤p → (∃j : ℕ,p+1=2^j) → M≤p)
    (small : ∀p∈R,p<H → (∃j d : ℕ,p+1=2^j*d ∧ d∣K*(∏r∈A\K.primeFactors,r)) →
      (1+1/(p:ℚ))*c p≤t p*(∏f∈(p+1).primeFactors.erase 2,c f^(p+1).factorization f))
    (gap : (2^256+1:ℚ)*D*(((∏p∈S,t p)*(((M:ℚ)+1)/((M:ℚ)-3)))*
      (∏f∈K.primeFactors,c f^K.factorization f)) < 2^256*(3*K)) : False := by
  classical
  let weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let IsMersenne (p : ℕ) := ∃j : ℕ,p+1=2^j
  let baseCost (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let oddCost (cost : ℕ→ℚ) (m : ℕ) := ∏r∈m.primeFactors.erase 2,cost r^m.factorization r
  have mersenneBound {M : Finset ℕ} {N : ℕ} (low : 4≤N)
      (floor : ∀q∈M,N≤q) (form : ∀q∈M,IsMersenne q) :
      (∏q∈M,weight q)≤((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ N rfl low floor
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i<j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0<2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have valuationDual (c slack : ℕ→ℚ)
      (one : ∀r∈R∪K.primeFactors,1≤c r) (sp : ∀p∈R,0≤ slack p)
      (each : ∀p∈R,(1+1/(p:ℚ))*c p≤ slack p*(∏r∈R∪K.primeFactors,c r^(p+1).factorization r)) :
      (∏p∈R,(1+1/(p:ℚ)))≤(∏p∈R,slack p)*(∏r∈K.primeFactors,c r^K.factorization r) := by
    classical
    obtain ⟨a,sup⟩ := led
    have cap := multiplicativeDual (subset_union_left (s₂:=K.primeFactors) : R⊆R∪K.primeFactors)
      (fun p r=>(p+1).factorization r) (fun r=>K.factorization r) (fun _=>1)
      c (fun p=>1+1/(p:ℚ)) slack one (fun _ _=>by positivity) sp
    have led (r) (hr : r∈R∪K.primeFactors) : (∑p∈R,(p+1).factorization r)≤
        K.factorization r + (if r∈R then 1 else 0) := by
      obtain h|h := mem_union.mp hr
      · exact valuationBudget nz (fun p hp=>(pr p hp).1) sup (pr r h).1 (by have := (pr r h).2; omega)
      · exact valuationBudget nz (fun p hp=>(pr p hp).1) sup (Nat.prime_of_mem_primeFactors h)
          (fun eq=>oddK (eq ▸ Nat.dvd_of_mem_primeFactors h))
    have result := cap led (by simpa only [pow_one] using each)
    have dis : Disjoint R K.primeFactors := disjoint_left.mpr (fun q hq h=>sep q hq (Nat.dvd_of_mem_primeFactors h))
    have zero (q : ℕ) (hq : q∈R) : c q^K.factorization q=1 := by
      rw [Nat.factorization_eq_zero_of_not_dvd (sep q hq),pow_zero]
    simpa only [prod_union dis,prod_eq_one zero,one_mul] using result
  have oddShiftMem {p f : ℕ}
      (hp : p∈R) (hf : f∈(p+1).primeFactors.erase 2) : f∈R∪K.primeFactors := by
    obtain ⟨odd,mem⟩ := mem_erase.mp hf
    obtain ⟨fp,dv,_⟩ := Nat.mem_primeFactors.mp mem
    obtain ⟨a,lg⟩ := led
    by_contra no
    have out := not_or.mp (fun h=>no (mem_union.mpr h))
    have bound := valuationBudget nz (fun q h=>(pr q h).1) lg fp odd
    have nk : ¬f∣K := fun h=>out.2 (Nat.mem_primeFactors.mpr ⟨fp,h,nz⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nk,if_neg out.1] at bound
    have val : 0 < (p+1).factorization f := fp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    have le := single_le_sum (f:=fun q : ℕ=>(q+1).factorization f) (fun _ _=>Nat.zero_le _) hp
    omega
  have oddCost_le {p : ℕ} (hp : p∈R)
      (c : ℕ→ℚ) (one : ∀f∈R∪K.primeFactors,1≤c f) :
      oddCost c (p+1)≤∏r∈R∪K.primeFactors,c r^(p+1).factorization r := by
    unfold oddCost
    exact prod_le_prod_of_subset_of_one_le (fun f h=>oddShiftMem hp h)
      (fun f hf=>pow_nonneg (zero_le_one.trans (one f (oddShiftMem hp hf))) _)
      (fun f hf _=>one_le_pow₀ (one f hf))
  have singlePrice {p f : ℕ} (ff : f∈(p+1).primeFactors.erase 2) (c : ℕ→ℚ)
      (one : ∀r∈(p+1).primeFactors.erase 2,1≤c r) : c f≤oddCost c (p+1) := by
    obtain ⟨fp,dv,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp ff).2
    have pos : 1≤(p+1).factorization f := fp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    calc
      c f = c f^1 := (pow_one _).symm
      _ ≤ c f^(p+1).factorization f := pow_le_pow_right₀ (one f ff) pos
      _ ≤ _ := by
        unfold oddCost
        rw [←mul_prod_erase _ (fun r : ℕ=>c r^(p+1).factorization r) ff]
        exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (one f ff)) _)
          (one_le_prod (fun r hr=>one_le_pow₀ (one r (mem_of_mem_erase hr))))
  have basePays {p f : ℕ} (pp : p.Prime) (big : 3<p) (hf : f∈(p+1).primeFactors.erase 2) :
      weight p≤baseCost f := by
    obtain ⟨odd,mem⟩ := mem_erase.mp hf
    obtain ⟨fp,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have bound := two_mul_le fp odd pp (by omega) dv
    have le : 2*f-1≤p := by omega
    have f2 := fp.two_le
    have h := B_anti (by omega : 2≤2*f-1) le
    apply h.trans
    unfold baseCost
    have fpos : (2:ℚ)≤f := by exact_mod_cast f2
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2*f)]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have baseMajorant {p : ℕ} (hp : 2≤p) (c : ℕ→ℚ) (cap : c p≤baseCost p) :
      (1+1/(p:ℚ))*c p≤weight p := by
    have pos : (2:ℚ)≤p := by exact_mod_cast hp
    apply (mul_le_mul_of_nonneg_left cap (by positivity : 0≤1+1/(p:ℚ))).trans_eq
    unfold baseCost weight
    field_simp
  have coveredShape {p : ℕ} (hp : p∈R)
      (A : Finset ℕ) (covered : (p+1).primeFactors.erase 2⊆A) :
      ∃j d : ℕ,p+1=2^j*d ∧ d∣K*(∏r∈A\K.primeFactors,r) := by
    obtain ⟨j,d,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
    have part : d∣p+1 := eq ▸ dvd_mul_left _ _
    obtain ⟨a,ledger⟩ := led
    have div := part.trans ((dvd_prod_of_mem (fun q : ℕ=>q+1) hp).trans ledger)
    let T := R∩A
    have sub : T⊆R := inter_subset_left
    have split := prod_sdiff (f:=fun q : ℕ=>q) sub
    have cop : d.Coprime (∏r∈R\T,r) := Nat.coprime_prod_right_iff.mpr (fun r hr=>by
      obtain ⟨hR,hT⟩ := mem_sdiff.mp hr
      obtain ⟨pr,gt⟩ := pr r hR
      refine (pr.coprime_iff_not_dvd.mpr (fun hd=>?_)).symm
      have mem := Nat.mem_primeFactors.mpr ⟨pr,hd.trans part,Nat.succ_ne_zero _⟩
      exact hT (mem_inter.mpr ⟨hR,covered (mem_erase.mpr ⟨by omega,mem⟩)⟩))
    have bcop := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm.pow_right a
    have tidy : d∣(2^a*(K*(∏r∈T,r)))*(∏r∈R\T,r) := by
      rw [←split] at div
      simpa only [mul_comm,mul_left_comm,mul_assoc] using div
    have out : T⊆A\K.primeFactors := by
      intro r hr
      obtain ⟨hR,hA⟩ := mem_inter.mp hr
      exact mem_sdiff.mpr ⟨hA,fun h=>sep r hR (Nat.dvd_of_mem_primeFactors h)⟩
    refine ⟨j,d,eq,(bcop.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right tidy)).trans ?_⟩
    exact Nat.mul_dvd_mul_left K (prod_dvd_prod_of_subset T (A\K.primeFactors) (fun r : ℕ=>r) out)
  have productExcludes (U : ℚ)
      (cap : (∏q∈R,(1+1/(q:ℚ)))≤U) (gap : (2^256+1:ℚ)*D*U<2^256*(3*K)) : False := by
    have iden : (∏q∈R,(1+1/(q:ℚ)))*(∏q∈R,(q:ℚ))=∏q∈R,((q:ℚ)+1) := by
      rw [←prod_mul_distrib]
      apply prod_congr rfl
      intro q hq
      have pos : (0:ℚ)<q := by exact_mod_cast (pr q hq).1.pos
      field_simp
    have nonzero : (0:ℚ)<∏q∈R,(q:ℚ) := prod_pos (fun q hq=>by exact_mod_cast (pr q hq).1.pos)
    have le := (Nat.cast_le (α:=ℚ)).mpr near0
    push_cast at le
    rw [←iden] at le
    have near : (2^256*(3*(K:ℚ))) ≤ (2^256+1)*(D:ℚ)*(∏q∈R,(1+1/(q:ℚ))) := by
      apply le_of_mul_le_mul_right _ nonzero
      norm_num [mul_assoc] at le ⊢
      exact le
    exact (not_lt_of_ge (near.trans (mul_le_mul_of_nonneg_left cap (by positivity)))) gap
  let F := R∪K.primeFactors
  let Z := R.filter (fun p=>H≤p ∧ IsMersenne p)
  let slack (p : ℕ) := t p*(if p∈Z then weight p else 1)
  have fOne (f : ℕ) (hf : f∈F) : 1≤c f := by
    obtain h|h := mem_union.mp hf
    · exact costOne f (pr f h).1.two_le
    · exact costOne f (Nat.prime_of_mem_primeFactors h).two_le
  have zOne (p : ℕ) (hp : p∈Z) : 1≤weight p := by
    have big := (pr p (mem_filter.mp hp).1).2
    have big' : (3:ℚ)<p := by exact_mod_cast big
    unfold weight
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have boost (p : ℕ) : t p≤ slack p := by
    unfold slack
    split_ifs with h
    · exact le_mul_of_one_le_right (zero_le_one.trans (tOne p)) (zOne p h)
    · simp
  have one (p : ℕ) := (tOne p).trans (boost p)
  have localBound (p : ℕ) (hp : p∈R) :
      (1+1/(p:ℚ))*c p≤ slack p*oddCost c (p+1) := by
    obtain ⟨pp,pbig⟩ := pr p hp
    have parts (f : ℕ) (hf : f∈(p+1).primeFactors.erase 2) := fOne f (oddShiftMem hp hf)
    have nonneg : 1≤oddCost c (p+1) := one_le_prod (fun f hf=>one_le_pow₀ (parts f hf))
    have initial := baseMajorant pp.two_le c (below p pp.two_le)
    have pays (h : weight p≤oddCost c (p+1)) : (1+1/(p:ℚ))*c p≤ slack p*oddCost c (p+1) := by
      apply (initial.trans h).trans
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one p) (zero_le_one.trans nonneg)
    by_cases covered : (p+1).primeFactors.erase 2⊆A
    · by_cases low : p<H
      · exact (small p hp low (coveredShape hp A covered)).trans
          (mul_le_mul_of_nonneg_right (boost p) (zero_le_one.trans nonneg))
      by_cases form : IsMersenne p
      · have hZ : p∈Z := mem_filter.mpr ⟨hp,by omega,form⟩
        have ps : weight p≤ slack p := by
          simpa only [slack,if_pos hZ,one_mul] using mul_le_mul_of_nonneg_right (tOne p) (zero_le_one.trans (zOne p hZ))
        exact (initial.trans ps).trans (le_mul_of_one_le_right (zero_le_one.trans (one p)) nonneg)
      have ex : ∃f,f∈(p+1).primeFactors.erase 2 := by
        by_contra! none
        exact form (two_pow_of_no_odd_prime (fun f fp odd dv=>
          none f (mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr ⟨fp,dv,Nat.succ_ne_zero _⟩⟩)))
      obtain ⟨f,hf⟩ := ex
      exact pays (((B_anti hh (by omega : H≤p)).trans (high f (covered hf))).trans (singlePrice hf c parts))
    · obtain ⟨f,hf,out⟩ := not_subset.mp covered
      apply pays
      have pay := basePays pp pbig hf
      change weight p≤(f:ℚ)/((f:ℚ)-1) at pay
      rw [←defaultC f out] at pay
      exact pay.trans (singlePrice hf c parts)
  have loc (p : ℕ) (hp : p∈R) := (localBound p hp).trans (mul_le_mul_of_nonneg_left
    (oddCost_le hp c fOne) (zero_le_one.trans (one p)))
  have all := valuationDual c slack fOne (fun p _=>zero_le_one.trans (one p)) loc
  have table : (∏p∈R,t p)≤∏p∈S,t p := by
    have split := prod_sdiff (f:=t) (inter_subset_left : R∩S⊆R)
    have clear (p : ℕ) (hp : p∈R\(R∩S)) : t p=1 := defaultT p (fun h=> (mem_sdiff.mp hp).2 (mem_inter.mpr ⟨(mem_sdiff.mp hp).1,h⟩))
    rw [←split,prod_eq_one clear,one_mul]
    exact prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _=>zero_le_one.trans (tOne p)) (fun p _ _=>tOne p)
  have zCap := mersenneBound (M:=Z) hm
    (fun p hp=>mers p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2)
    (fun _ hp=>(mem_filter.mp hp).2.2)
  have zProd : (∏p∈R,(if p∈Z then weight p else 1))=∏p∈Z,weight p := by
    rw [←prod_filter]
    have eq : R.filter (fun p=>p∈Z)=Z := by
      ext p; exact mem_filter.trans (and_iff_right_of_imp (fun h=>(mem_filter.mp h).1))
    rw [eq]
  have zPos : 0≤∏p∈Z,weight p := prod_nonneg (fun p hp=>zero_le_one.trans (zOne p hp))
  have sCap : (∏p∈R,slack p)≤(∏p∈S,t p)*(((M:ℚ)+1)/((M:ℚ)-3)) := by
    simp only [slack,prod_mul_distrib,zProd]
    exact mul_le_mul table zCap zPos (prod_nonneg (fun p _=>zero_le_one.trans (tOne p)))
  exact productExcludes _ (all.trans (mul_le_mul_of_nonneg_right sCap
    (prod_nonneg (fun f hf=>pow_nonneg (zero_le_one.trans (costOne f (Nat.prime_of_mem_primeFactors hf).two_le)) _)))) gap


set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem smallCandidates {p : ℕ} (pp : p.Prime) (lo : 61<p) (hi : p<14805)
    (dv : p+1∣4997774779408659987774377312256) : p∈([71,73,103,127,131,191,197,233,263,283,311,383,443,467,523,557,571,617,743,761,823,857,887,991,1151,1277,1487,1523,1571,1583,1627,1663,1697,1871,2111,2287,2293,2357,2417,2441,2663,2677,3137,3167,3301,3407,3691,3847,3967,4091,4201,4463,4583,4817,4937,4943,5147,5693,6143,6247,6287,6791,6863,7103,7253,7487,7591,7621,7873,8191,8447,8803,9151,9343,9371,9397,9413,9431,9767,9887,9931,10223,10711,11527,11903,12451,12671,13183,13577,13597,13751,13763,14057,14207,14767] : List ℕ) := by
  let candidates : List ℕ := [71,73,103,127,131,191,197,233,263,283,311,383,443,467,523,557,571,617,743,761,823,857,887,991,1151,1277,1487,1523,1571,1583,1627,1663,1697,1871,2111,2287,2293,2357,2417,2441,2663,2677,3137,3167,3301,3407,3691,3847,3967,4091,4201,4463,4583,4817,4937,4943,5147,5693,6143,6247,6287,6791,6863,7103,7253,7487,7591,7621,7873,8191,8447,8803,9151,9343,9371,9397,9413,9431,9767,9887,9931,10223,10711,11527,11903,12451,12671,13183,13577,13597,13751,13763,14057,14207,14767]
  let divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]
  let elim (n : ℕ) := divisors.any (fun d=>decide (1<d ∧ d<n ∧ n%d=0))
  let check (n : ℕ) := 4997774779408659987774377312256 % (n+1) != 0 || decide (n≤61 ∨ 14805≤n) ||
    elim n || candidates.contains n
  let block (i : ℕ) := (List.range 128).all (fun j=>check (128*i+j))
  have rows (i : ℕ) (h : i<116) : block i=true := by
    interval_cases i <;> dsimp only [block,check,elim,divisors,candidates] <;> decide +kernel
  have ok := List.all_eq_true.mp (rows (p/128) (by omega)) (p%128) (List.mem_range.mpr (by omega))
  have atp : 128*(p/128)+p%128=p := by omega
  rw [atp] at ok
  have cannot : elim p=false := by
    by_contra! hn
    have htrue : elim p=true := by cases h : elim p <;> simp_all
    obtain ⟨r,_,hr⟩ := List.any_eq_true.mp htrue
    obtain ⟨one,small,mod⟩ := of_decide_eq_true hr
    exact (pp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero mod)).elim (by omega) (by omega)
  simpa [check,Nat.mod_eq_zero_of_dvd dv,Nat.not_le_of_gt lo,Nat.not_le_of_gt hi,cannot,List.contains_iff_mem,candidates] using ok

private theorem checkedFactors (c : ℕ→ℚ) {p k d : ℕ} {F : List ℕ} (eq : p+1=2^k*d)
    (prodF : F.prod=d) (good : ∀r∈F,r.Prime ∧ r≠2) :
    ((p+1).primeFactorsList.map (fun r=>if r=2 then 1 else c r)).prod=(F.map c).prod := by
  let factors := List.replicate k 2 ++ F
  have prod : factors.prod=p+1 := by simp [factors,prodF,eq]
  have all (r : ℕ) (h : r∈factors) : r.Prime := by
    rcases List.mem_append.mp h with left|right
    · have val := (List.mem_replicate.mp left).2
      exact val.symm ▸ Nat.prime_two
    · exact (good r right).1
  have perm := Nat.primeFactorsList_unique prod all
  let g (r : ℕ) : ℚ := if r=2 then 1 else c r
  have mapEq : F.map g=F.map c := List.map_congr_left (fun r hr=>by simp [g,(good r hr).2])
  change ((p+1).primeFactorsList.map g).prod=(F.map c).prod
  rw [←(perm.map g).prod_eq]
  simp only [factors,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,mapEq]
  simp [g]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem rationalRows :
    let c (p : ℕ) : ℚ := if p=3 then 10088763/10000000 else if p=11 then 5000833/5000000 else if p=13 then 10033417/10000000 else if p=31 then 10005043/10000000 else if p=37 then 5005317/5000000 else if p=71 then 2509237/2500000 else if p=73 then 312551/312500 else if p=103 then 5000759/5000000 else if p=127 then 2000309/2000000 else if p=131 then 5007/5000 else if p=191 then 10003097/10000000 else if p=283 then 10001607/10000000 else if p=523 then 156273/156250 else if p=823 then 10001351/10000000 else (p:ℚ)/((p:ℚ)-1)
    let t (p : ℕ) : ℚ := if p=73 then 10127871/10000000 else if p=103 then 5032493/5000000 else if p=127 then 5040149/5000000 else if p=283 then 10000001/10000000 else if p=523 then 10006587/10000000 else if p=823 then 625749/625000 else if p=991 then 625947/625000 else if p=8191 then 10002443/10000000 else if p=9343 then 10000509/10000000 else 1
    ∀p : ℕ,p.Prime → 61<p → p<14805 → p+1∣4997774779408659987774377312256 →
      (1+1/(p:ℚ))*c p≤t p*((p+1).primeFactorsList.map (fun r=>if r=2 then 1 else c r)).prod := by
  intro c t p pp lo hi dv
  have mem := smallCandidates pp lo hi dv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · subst p
    rw [checkedFactors c (k:=3) (d:=9) (F:=[3,3]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=37) (F:=[37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=13) (F:=[13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=1) (F:=[]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=33) (F:=[3,11]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=6) (d:=3) (F:=[3]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=99) (F:=[3,3,11]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=117) (F:=[3,3,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=33) (F:=[3,11]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=71) (F:=[71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=39) (F:=[3,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=3) (F:=[3]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=111) (F:=[3,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=117) (F:=[3,3,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=131) (F:=[131]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=279) (F:=[3,3,31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=143) (F:=[11,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=309) (F:=[3,103]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=93) (F:=[3,31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=381) (F:=[3,127]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=103) (F:=[103]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=429) (F:=[3,11,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=111) (F:=[3,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=5) (d:=31) (F:=[31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=9) (F:=[3,3]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=639) (F:=[3,3,71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=93) (F:=[3,31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=381) (F:=[3,127]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=393) (F:=[3,131]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=99) (F:=[3,3,11]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=407) (F:=[11,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=13) (F:=[13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=849) (F:=[3,283]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=117) (F:=[3,3,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=6) (d:=33) (F:=[3,11]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=143) (F:=[11,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=1147) (F:=[31,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=1179) (F:=[3,3,131]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=1209) (F:=[3,13,31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=1221) (F:=[3,11,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=333) (F:=[3,3,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=1339) (F:=[13,103]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=1569) (F:=[3,523]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=5) (d:=99) (F:=[3,3,11]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=1651) (F:=[13,127]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=213) (F:=[3,71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=923) (F:=[13,71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=481) (F:=[13,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=31) (F:=[31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=1023) (F:=[3,11,31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=2101) (F:=[11,191]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=279) (F:=[3,3,31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=573) (F:=[3,191]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=2409) (F:=[3,11,73]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=2469) (F:=[3,823]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=309) (F:=[3,103]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=1287) (F:=[3,3,11,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=2847) (F:=[3,13,73]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=11) (d:=3) (F:=[3]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=781) (F:=[11,71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=393) (F:=[3,131]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=849) (F:=[3,283]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=429) (F:=[3,11,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=6) (d:=111) (F:=[3,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=3627) (F:=[3,3,13,31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=6) (d:=117) (F:=[3,3,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=949) (F:=[13,73]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=3811) (F:=[37,103]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=3937) (F:=[31,127]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=13) (d:=1) (F:=[]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=8) (d:=33) (F:=[3,11]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=2201) (F:=[31,71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=6) (d:=143) (F:=[11,13]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=73) (F:=[73]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=2343) (F:=[3,11,71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=4699) (F:=[37,127]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=4707) (F:=[3,3,523]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=1179) (F:=[3,3,131]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=1221) (F:=[3,11,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=5) (d:=309) (F:=[3,103]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=2483) (F:=[13,191]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=639) (F:=[3,3,71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=1339) (F:=[13,103]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=1441) (F:=[11,131]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=93) (F:=[3,31]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=3113) (F:=[11,283]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=99) (F:=[3,3,11]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=103) (F:=[103]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=6789) (F:=[3,31,73]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=6799) (F:=[13,523]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=3) (d:=1719) (F:=[3,3,191]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=2) (d:=3441) (F:=[3,31,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=1) (d:=7029) (F:=[3,3,11,71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=7) (d:=111) (F:=[3,37]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel
  · subst p
    rw [checkedFactors c (k:=4) (d:=923) (F:=[13,71]) (by decide) (by decide) (by decide)]
    dsimp only [c,t]
    decide +kernel

private theorem rootVal (q : ℕ) : (1476189:ℕ).factorization q =
    (if 3=q then 2 else 0)+(if 11=q then 1 else 0)+(if 13=q then 1 else 0)+
    (if 31=q then 1 else 0)+(if 37=q then 1 else 0) := by
  change ((3^2*11*13*31*37:ℕ).factorization q)=_
  simp (disch := decide) only [Nat.factorization_mul,Finsupp.add_apply,Nat.prime_three.factorization_pow,
    (by decide : Nat.Prime 11).factorization,(by decide : Nat.Prime 13).factorization,
    (by decide : Nat.Prime 31).factorization,(by decide : Nat.Prime 37).factorization,Finsupp.single_apply]

private theorem rootPrimes : (1476189:ℕ).primeFactors={3,11,13,31,37} := by
  change (3^2*11*13*31*37:ℕ).primeFactors=_
  simp (disch := decide) only [Nat.primeFactors_mul,Nat.primeFactors_pow]
  decide +kernel

private theorem leastAtMost61 (R : Finset ℕ) (pr : ∀p∈R,Nat.Prime p ∧ 3<p)
    (sep : ∀p∈R,¬p∣1476189) (ledger : ∃a : ℕ,(∏p∈R,(p+1))∣2^a*1476189*(∏p∈R,p))
    (near : 2^256*(3*1476189)*(∏p∈R,p)≤(2^256+1)*(2^22)*(∏p∈R,(p+1))) : ∃p∈R,p≤61 := by
  classical
  by_contra! allLarge
  let adjusted : Finset ℕ := {3,11,13,31,37,71,73,103,127,131,191,283,523,823}
  let surplus : Finset ℕ := {73,103,127,283,523,823,991,8191,9343}
  let baseCost (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let c (p : ℕ) : ℚ := if p=3 then 10088763/10000000 else if p=11 then 5000833/5000000 else if p=13 then 10033417/10000000 else if p=31 then 10005043/10000000 else if p=37 then 5005317/5000000 else if p=71 then 2509237/2500000 else if p=73 then 312551/312500 else if p=103 then 5000759/5000000 else if p=127 then 2000309/2000000 else if p=131 then 5007/5000 else if p=191 then 10003097/10000000 else if p=283 then 10001607/10000000 else if p=523 then 156273/156250 else if p=823 then 10001351/10000000 else baseCost p
  let t (p : ℕ) : ℚ := if p=73 then 10127871/10000000 else if p=103 then 5032493/5000000 else if p=127 then 5040149/5000000 else if p=283 then 10000001/10000000 else if p=523 then 10006587/10000000 else if p=823 then 625749/625000 else if p=991 then 625947/625000 else if p=8191 then 10002443/10000000 else if p=9343 then 10000509/10000000 else 1
  let W : ℕ := 2^14*(1476189*∏r∈adjusted\(1476189:ℕ).primeFactors,r)
  let fastCost (p : ℕ) : ℚ := ((p+1).primeFactorsList.map (fun r=>if r=2 then 1 else c r)).prod
  let oddCost (cost : ℕ→ℚ) (m : ℕ) := ∏r∈m.primeFactors.erase 2,cost r^m.factorization r
  have outside (p : ℕ) (h : p∉adjusted) : c p=baseCost p := by
    have h3 : p≠3 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 3∈adjusted))
    have h11 : p≠11 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 11∈adjusted))
    have h13 : p≠13 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 13∈adjusted))
    have h31 : p≠31 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 31∈adjusted))
    have h37 : p≠37 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 37∈adjusted))
    have h71 : p≠71 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 71∈adjusted))
    have h73 : p≠73 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 73∈adjusted))
    have h103 : p≠103 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 103∈adjusted))
    have h127 : p≠127 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 127∈adjusted))
    have h131 : p≠131 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 131∈adjusted))
    have h191 : p≠191 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 191∈adjusted))
    have h283 : p≠283 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 283∈adjusted))
    have h523 : p≠523 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 523∈adjusted))
    have h823 : p≠823 := fun e=>h (e ▸ (by dsimp only [adjusted]; decide : 823∈adjusted))
    simp only [c,if_neg h3,if_neg h11,if_neg h13,if_neg h31,if_neg h37,if_neg h71,if_neg h73,if_neg h103,if_neg h127,if_neg h131,if_neg h191,if_neg h283,if_neg h523,if_neg h823]
  have costBounds (p : ℕ) (hp : 2≤p) : 1≤c p ∧ c p≤baseCost p := by
    by_cases mem : p∈adjusted
    · simp only [adjusted,mem_insert,mem_singleton] at mem
      rcases mem with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst p <;> dsimp only [c,t,baseCost,weight] <;> decide +kernel
    · rw [outside p mem]
      have pr : (2:ℚ)≤p := by exact_mod_cast hp
      refine ⟨?_,le_rfl⟩
      unfold baseCost
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
  have highCost (p : ℕ) (mem : p∈adjusted) : weight 14805≤c p := by
      simp only [adjusted,mem_insert,mem_singleton] at mem
      rcases mem with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst p <;> dsimp only [c,t,baseCost,weight] <;> decide +kernel
  have surplusOutside (p : ℕ) (h : p∉surplus) : t p=1 := by
    have h73 : p≠73 := fun e=>h (e ▸ (by dsimp only [surplus]; decide : 73∈surplus))
    have h103 : p≠103 := fun e=>h (e ▸ (by dsimp only [surplus]; decide : 103∈surplus))
    have h127 : p≠127 := fun e=>h (e ▸ (by dsimp only [surplus]; decide : 127∈surplus))
    have h283 : p≠283 := fun e=>h (e ▸ (by dsimp only [surplus]; decide : 283∈surplus))
    have h523 : p≠523 := fun e=>h (e ▸ (by dsimp only [surplus]; decide : 523∈surplus))
    have h823 : p≠823 := fun e=>h (e ▸ (by dsimp only [surplus]; decide : 823∈surplus))
    have h991 : p≠991 := fun e=>h (e ▸ (by dsimp only [surplus]; decide : 991∈surplus))
    have h8191 : p≠8191 := fun e=>h (e ▸ (by dsimp only [surplus]; decide : 8191∈surplus))
    have h9343 : p≠9343 := fun e=>h (e ▸ (by dsimp only [surplus]; decide : 9343∈surplus))
    simp only [t,if_neg h73,if_neg h103,if_neg h127,if_neg h283,if_neg h523,if_neg h823,if_neg h991,if_neg h8191,if_neg h9343]
  have surplusOne (p : ℕ) : 1≤t p := by
    by_cases mem : p∈surplus
    · simp only [surplus,mem_insert,mem_singleton] at mem
      rcases mem with eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst p <;> dsimp only [t] <;> decide +kernel
    · rw [surplusOutside p mem]
  have wval : W = 4997774779408659987774377312256 := by
    unfold W
    rw [rootPrimes]
    dsimp only [adjusted]
    decide +kernel
  have fast_eq (p : ℕ) : fastCost p=oddCost c (p+1) := by
    unfold fastCost oddCost
    rw [prod_list_map_count,Nat.toFinset_factors]
    have eq : (p+1).primeFactors.erase 2=(p+1).primeFactors.filter (fun r=>r≠2) := by
      ext r; simp [and_comm]
    rw [eq,prod_filter]
    apply prod_congr rfl
    intro r _
    by_cases h : r=2 <;> simp [h,Nat.primeFactorsList_count_eq]
  have gap : (2^256+1:ℚ)*(2^22)*(((∏p∈surplus,t p)*(((131071:ℚ)+1)/(131071-3)))*
        (∏f∈(1476189:ℕ).primeFactors,c f^(1476189:ℕ).factorization f)) < 2^256*(3*1476189) := by
    simp only [rootPrimes,rootVal]
    dsimp only [surplus,c,t,baseCost]
    decide +kernel
  apply finiteDualCut (by decide : (1476189:ℕ)≠0) (by decide) pr sep ledger near adjusted surplus c t
    (by decide : 2≤14805) (by decide : 4≤131071) (fun f hf=>(costBounds f hf).1)
    (fun f hf=>(costBounds f hf).2) outside highCost surplusOne surplusOutside _ _ gap
  · intro p hp hi form
    obtain ⟨k,eq⟩ := form
    by_cases big : 17≤k
    · have := Nat.pow_le_pow_right (by decide : 0<2) big; omega
    have val : 2^k-1=p := by omega
    have pk : (2^k-1).Prime := val ▸ (pr p hp).1
    have low : 14≤k := by
      by_contra! small
      have bound := Nat.pow_le_pow_right (by decide : 0<2) (show k≤13 by omega)
      omega
    rcases (show k=14 ∨ k=15 ∨ k=16 by omega) with rfl|rfl|rfl
    · have bad := pk.eq_one_or_self_of_dvd 3 (by decide)
      norm_num at bad
    · have bad := pk.eq_one_or_self_of_dvd 7 (by decide)
      norm_num at bad
    · have bad := pk.eq_one_or_self_of_dvd 3 (by decide)
      norm_num at bad
  · intro p hp hi h
    obtain ⟨j,d,eq,dv⟩ := h
    have power : 2^j≤p+1 := Nat.le_of_dvd (by omega) (eq ▸ dvd_mul_right _ _)
    have exp : j≤14 := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 15≤j by omega)
      omega
    have div : p+1∣W := eq ▸ Nat.mul_dvd_mul (pow_dvd_pow 2 exp) dv
    rw [wval] at div
    change (1+1/(p:ℚ))*c p≤t p*oddCost c (p+1)
    rw [←fast_eq]
    exact rationalRows p (pr p hp).1 (allLarge p hp) hi div

private theorem core_cancel (X Y : ℕ) :
    ((∃ a : ℕ, 355946704404480*Y ∣ 2^a*3^6*(343692063715*X)) ∧
      2188*(355946704404480*Y)<4374*(187999558852105*X) ∧
      2^256*4374*(187999558852105*X)≤(2^256+1)*2188*(355946704404480*Y)) ↔
    ((∃ a : ℕ, Y ∣ 2^a*(1476189*X)) ∧ 2^22*Y<3*(1476189*X) ∧
      2^256*(3*(1476189*X))≤(2^256+1)*(2^22*Y)) := by
  have shift (a : ℕ) : 2^a*3^6*(343692063715*X) = 169728615*(2^a*(1476189*X)) := by ring
  have fact : 355946704404480*Y=169728615*(2^21*Y) := by ring
  constructor
  · rintro ⟨⟨a,div⟩,lo,hi⟩
    rw [shift,fact] at div
    exact ⟨⟨a, (dvd_mul_left Y (2^21)).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<169728615) div)⟩,by omega,by omega⟩
  · rintro ⟨⟨a,t,div⟩,lo,hi⟩
    refine ⟨⟨a+21,t,?_⟩,by omega,by omega⟩
    rw [shift,pow_add,fact]
    calc
      169728615*(2^a*2^21*(1476189*X)) = 169728615*(2^21*(2^a*(1476189*X))) := by ring
      _ = 169728615*(2^21*Y)*t := by rw [div];ring

private theorem removeLeast {R : Finset ℕ} {K D p k d : ℕ} (nz : 0<K)
    (hp : p∈R) (div : d∣K) (eq : p+1=2^k*d)
    (ledger : ∃a : ℕ,(∏q∈R,(q+1))∣2^a*K*(∏q∈R,q))
    (below : D*(∏q∈R,(q+1)) < 3*K*(∏q∈R,q))
    (near : 2^256*(3*K)*(∏q∈R,q) ≤ (2^256+1)*D*(∏q∈R,(q+1))) :
    let Q:=R.erase p
    let u:=p*(K/d)
    let v:=D*2^k
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*u*(∏q∈Q,q)) ∧
      v*(∏q∈Q,(q+1))<3*u*(∏q∈Q,q) ∧ 2^256*(3*u)*(∏q∈Q,q)≤(2^256+1)*v*(∏q∈Q,(q+1)) := by
  dsimp only
  have dp : 0<d := Nat.pos_of_dvd_of_pos div nz
  have mul := Nat.div_mul_cancel div
  have hsucc := mul_prod_erase R (fun q : ℕ=>q+1) hp
  have hprod := mul_prod_erase R (fun q : ℕ=>q) hp
  generalize hu : K/d=u at *
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,w,hw⟩ := ledger
    refine ⟨a,2^k*w,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a*K*(∏q∈R,q) := by rw [←hprod,←mul]; ring
      _ = _ := hw.trans (by rw [←hsucc,eq]; ring)
  · apply (Nat.mul_lt_mul_left dp).mp
    calc
      _ = D*(∏q∈R,(q+1)) := by rw [←hsucc,eq]; ring
      _ < _ := below
      _ = _ := by rw [←hprod,←mul]; ring
  · apply (mul_le_mul_iff_right₀ dp).mp
    calc
      _ = 2^256*(3*K)*(∏q∈R,q) := by rw [←hprod,←mul]; ring
      _ ≤ _ := near
      _ = _ := by rw [←hsucc,eq]; ring

private theorem leastDiv {R : Finset ℕ} {K p : ℕ} (pr : ∀q∈R,Nat.Prime q ∧ 3<q)
    (ledger : ∃a : ℕ,(∏q∈R,(q+1))∣2^a*K*(∏q∈R,q)) (hp : p∈R) (least : ∀q∈R,p≤q) :
    ∃k d : ℕ,p+1=2^k*d ∧ d∣K := by
  obtain ⟨k,d,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have part : d∣p+1 := eq ▸ dvd_mul_left _ _
  obtain ⟨a,lg⟩ := ledger
  have all := part.trans ((dvd_prod_of_mem (fun q : ℕ=>q+1) hp).trans lg)
  have cop : d.Coprime (∏q∈R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq=>by
    refine ((pr q hq).1.coprime_iff_not_dvd.mpr (fun dv=>?_)).symm
    have h := two_mul_le (pr q hq).1 (by have := (pr q hq).2; omega)
      (pr p hp).1 (by have := (pr p hp).2; omega) (dv.trans part)
    have := least q hq
    have := (pr q hq).2
    omega)
  have bin := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm.pow_right a
  exact ⟨k,d,eq,bin.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right all)⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H3 := by
  rintro first second third P pr included ledger below near no17
  let F : Finset ℕ := {5,7,11,13,19,23,31,37,137,547}
  let R := P\F
  let X := ∏p∈R,p
  let Y := ∏p∈R,(p+1)
  have ss : F⊆P := included
  have k1 : (∏p∈F,p)=187999558852105 := by decide +kernel
  have k2 : (∏p∈F,(p+1))=355946704404480 := by decide +kernel
  have p547 := ss (by decide : 547∈F)
  have px : (∏p∈P,p)=187999558852105*X := by rw [←prod_sdiff (f:=fun p : ℕ=>p) ss,k1]; exact Nat.mul_comm ..
  have py : (∏p∈P,(p+1))=355946704404480*Y := by rw [←prod_sdiff (f:=fun p : ℕ=>p+1) ss,k2]; exact Nat.mul_comm ..
  have er : (∏p∈P.erase 547,p)=343692063715*X := by
    have eras := mul_prod_erase P (fun p : ℕ=>p) p547
    rw [px] at eras
    omega
  rw [py,er] at ledger
  rw [px,py] at below near
  obtain ⟨⟨a,sup⟩,lo,hi⟩ := (core_cancel X Y).mp ⟨ledger,below,near⟩
  have rp (p : ℕ) (hp : p∈R) := pr p (mem_sdiff.mp hp).1
  have sep (q : ℕ) (hq : q∈R) (dv : q∣1476189) : False := by
    have pf := Nat.mem_primeFactors.mpr ⟨(rp q hq).1,dv,(by decide : (1476189:ℕ)≠0)⟩
    rw [rootPrimes] at pf
    have alt : q=3 ∨ q∈F := by
      simp only [mem_insert,mem_singleton] at pf
      rcases pf with eq|eq|eq|eq|eq <;> subst q <;> decide
    exact alt.elim (fun eq=>by have := (rp q hq).2; omega) (mem_sdiff.mp hq).2
  have lg : ∃a : ℕ,Y∣2^a*1476189*X := ⟨a,by simpa only [mul_assoc] using sup⟩
  have lower : 2^22*Y<3*1476189*X := by simpa only [mul_assoc] using lo
  have upper : 2^256*(3*1476189)*X≤(2^256+1)*(2^22)*Y := by simpa only [mul_assoc] using hi
  obtain ⟨z,hz,lim⟩ := leastAtMost61 R rp sep lg upper
  have nz : R.Nonempty := ⟨z,hz⟩
  let p := R.min' nz
  have hp : p∈R := min'_mem _ _
  have least : ∀q∈R,p≤q := fun q hq=>min'_le _ q hq
  have small := (least z hz).trans lim
  obtain ⟨k,d,eq,dv⟩ := leastDiv rp lg hp least
  have pow : 2^k≤p+1 := Nat.le_of_dvd (by omega) (eq ▸ dvd_mul_right _ _)
  have exp : k≤6 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤k by omega)
    omega
  have fac : p+1∣64*1476189 := eq ▸ Nat.mul_dvd_mul (show 2^k∣2^6 from pow_dvd_pow 2 exp) dv
  have test : ∀v : Fin 62,v.val+1∣64*1476189 → 3<v.val → v.val∉insert 17 F →
      v.val.Prime → v.val=43 ∨ v.val=47 ∨ v.val=61 := by dsimp only [F]; decide +kernel
  have off : p∉insert 17 F := by
    intro mem
    obtain eq|inF := mem_insert.mp mem
    · exact no17 (eq ▸ (mem_sdiff.mp hp).1)
    · exact (mem_sdiff.mp hp).2 inF
  have candidates := test ⟨p,by omega⟩ fac (rp p hp).2 off (rp p hp).1
  have rest (q : ℕ) (hq : q∈R.erase p) : q.Prime ∧ p<q ∧ q≠137 ∧ q≠547 := by
    obtain ⟨ne,hr⟩ := mem_erase.mp hq
    have nf := (mem_sdiff.mp hr).2
    have le := least q hr
    refine ⟨(rp q hr).1,by omega,fun e=>nf (e ▸ (by decide : 137∈F)),fun e=>nf (e ▸ (by decide : 547∈F))⟩
  rcases candidates with h|h|h
  · have pp : p=43 := h
    rw [pp] at hp rest
    obtain ⟨newLedger,newLower,newUpper⟩ := removeLeast (by decide : 0<1476189) hp
      (by decide : 11∣1476189) (by decide : 43+1=2^2*11) lg lower upper
    exact first _ rest newLedger newLower newUpper
  · have pp : p=47 := h
    rw [pp] at hp rest
    obtain ⟨newLedger,newLower,newUpper⟩ := removeLeast (by decide : 0<1476189) hp
      (by decide : 3∣1476189) (by decide : 47+1=2^4*3) lg lower upper
    exact second _ rest newLedger newLower newUpper
  · have pp : p=61 := h
    rw [pp] at hp rest
    obtain ⟨newLedger,newLower,newUpper⟩ := removeLeast (by decide : 0<1476189) hp
      (by decide : 31∣1476189) (by decide : 61+1=2^1*31) lg lower upper
    exact third _ rest newLedger newLower newUpper

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2

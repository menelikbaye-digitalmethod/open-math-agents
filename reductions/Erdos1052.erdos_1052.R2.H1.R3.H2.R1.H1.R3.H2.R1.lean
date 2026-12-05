import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3

/-! Let P be the simple odd primes of a unitary perfect n. A terminal p in P has
no q in P dividing p+1. Its odd prime factors in p+1 are all repeated in n.
The sum of 1/(p+1) over the large members of P is controlled by the same
sum over terminals, uniformly in the upper endpoint of the interval.

The analytic input H1 concerns all primes. It follows on paper from Kevin
Ford, Poisson Approximation of Prime Divisors of Shifted Primes, IMRN 2025,
Theorem 1 and equation (1.2), DOI 10.1093/imrn/rnaf079. For shift +1 the
model has independent exponent-one probabilities 1/q. Discount each such
odd divisor outside E by 1/2. When the reciprocal sum of E is bounded,
Mertens' estimate, Ford's total variation bound at log y = sqrt(log x),
and partial summation give the uniform tail in H1. This contribution
checks the reduction in Lean. H1 is an explicit formalization obligation.

H2 restricts to repeated bases of large total reciprocal sum. It allows
discarding an arbitrary set E of repeated bases whose reciprocal sum is
uniformly bounded. Only terminal successors with more than K odd primes
of multiplicity one outside E enter its sum. This case remains unresolved.

S. W. Graham introduced the disjoint prime paths for squarefree odd parts.
@adammcarter formalized the unique-supplier reasoning and the finite paths.
@Rexarrior used disjoint children for a forest count in #45732.
The target here is @Pixelstorm44's reciprocal-tail question in #52661. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 3000 in
theorem primeForest {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P:=n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
    let R:=n.primeFactors.filter (fun q=>q≠2 ∧ 2≤n.factorization q)
    let V:=P.filter (fun p=>∀q∈P,¬q∣p+1)
    (∀p∈V,p+1∈Nat.factoredNumbers (insert 2 R)) ∧
    (∀T M : ℕ,(∑p∈(P.filter (·≤M)).filter (fun p=>T≤p+1),((p:ℝ)+1)⁻¹) ≤
      10*∑p∈V.filter (·≤M),((T:ℝ)+(p+1))⁻¹) := by
  let simples (n : ℕ) := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
  let repeats (n : ℕ) := n.primeFactors.filter (fun p=>p≠2 ∧ 2≤n.factorization p)
  let terminals (n : ℕ) := (simples n).filter (fun p=>∀q∈simples n,¬q∣p+1)
  have uniqueSuccessor {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (qp : q.Prime) (q2 : q≠2) (free : ¬q^2∣n)
      (pn : p∈n.primeFactors) (rn : r∈n.primeFactors)
      (pd : q∣p^n.factorization p+1) (rd : q∣r^n.factorization r+1) : p=r := by
    classical
    by_contra ne
    let g (z : ℕ) := z^n.factorization z+1
    have sub : ({p,r}:Finset ℕ)⊆n.primeFactors := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro pn rn
    have divides:=Finset.prod_dvd_prod_of_subset _ _ g sub
    rw [Finset.prod_pair ne] at divides
    have all : (∏z∈n.primeFactors,g z)=2*n := by
      obtain ⟨pos,total⟩:=sum_udiv_of_isUnitaryPerfect hn
      rw [sum_udiv_eq_prod pos.ne'] at total
      simpa only [g,Nat.add_comm 1] using total
    have sq : q^2∣2*n := by
      rw [pow_two,←all]
      exact (mul_dvd_mul pd rd).trans divides
    exact free ((((Nat.coprime_primes qp Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left sq)
  have simpleData {n p : ℕ} (hp : p∈simples n) :
      p.Prime ∧ p≠2 ∧ p∈n.primeFactors ∧ n.factorization p=1 ∧ ¬p^2∣n := by
    obtain ⟨pn,p2,pe⟩:=Finset.mem_filter.mp hp
    obtain ⟨pr,_,nz⟩:=Nat.mem_primeFactors.mp pn
    exact ⟨pr,p2,pn,pe,fun h=>by have:= (pr.pow_dvd_iff_le_factorization nz).mp h; omega⟩
  have growth {n p q : ℕ} (pp : p∈simples n) (qp : q∈simples n) (d : q∣p+1) : 2*q≤p+1 := by
    obtain ⟨pr,p2,_⟩:=simpleData pp
    obtain ⟨qr,q2,_⟩:=simpleData qp
    have evenp : 2∣p+1 := by obtain ⟨v,hv⟩:=pr.odd_of_ne_two p2; exact ⟨v+1,by omega⟩
    have cop := (Nat.coprime_primes Nat.prime_two qr).mpr (Ne.symm q2)
    exact Nat.le_of_dvd (by omega) (cop.mul_dvd_of_dvd_of_dvd evenp d)
  have terminalSmooth {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈terminals n) :
      p+1 ∈ Nat.factoredNumbers (insert 2 (repeats n)) := by
    obtain ⟨ps,terminal⟩:=Finset.mem_filter.mp hp
    obtain ⟨_,_,pn,pe,_⟩:=simpleData ps
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro q hq
    obtain ⟨qr,d,_⟩:=Nat.mem_primeFactors.mp hq
    by_cases two : q=2
    · simp [two]
    apply Finset.mem_insert_of_mem
    have succD : p+1∣2*n := by
      obtain ⟨pos,total⟩:=sum_udiv_of_isUnitaryPerfect hn
      rw [sum_udiv_eq_prod pos.ne'] at total
      rw [←total]
      simpa [pe,Nat.add_comm 1] using Finset.dvd_prod_of_mem (fun t=>1+t^n.factorization t) pn
    have qn : q∣n := ((Nat.coprime_primes qr Nat.prime_two).mpr two).dvd_of_dvd_mul_left (d.trans succD)
    have mem := Nat.mem_primeFactors.mpr ⟨qr,qn,hn.2.ne'⟩
    have pos:=qr.factorization_pos_of_dvd hn.2.ne' qn
    apply Finset.mem_filter.mpr
    refine ⟨mem,two,?_⟩
    by_contra! low
    exact terminal q (Finset.mem_filter.mpr ⟨mem,two,by omega⟩) d
  have forestCharge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a b : ℕ → ℝ)
      (non : ∀q∈simples n,b q≤a q)
      (step : ∀p∈simples n,∀q∈simples n,q∣p+1 → a p ≤ a q-b q) :
      (∑p∈simples n,b p) ≤ ∑p∈terminals n,a p := by
    classical
    let P:=simples n
    let T:=terminals n
    let N:=P\T
    have ts : T⊆P := Finset.filter_subset _ _
    have child (p : ℕ) (hp : p∈N) : ∃q∈P,q∣p+1 := by
      obtain ⟨pp,nt⟩:=Finset.mem_sdiff.mp hp
      by_contra! h
      exact nt (Finset.mem_filter.mpr ⟨pp,h⟩)
    let g (p : ℕ):=if h:p∈N then (child p h).choose else 1
    have prop (p : ℕ) (hp : p∈N) : g p∈P ∧ g p∣p+1 := by simpa [g,hp] using (child p hp).choose_spec
    have inj : Set.InjOn g N := by
      intro p hp r hr eq
      have qprop:=simpleData (prop p hp).1
      have pd:=simpleData (Finset.mem_sdiff.mp hp).1
      have rd:=simpleData (Finset.mem_sdiff.mp hr).1
      exact uniqueSuccessor (p:=p) (r:=r) (q:=g p) hn qprop.1 qprop.2.1 qprop.2.2.2.2 pd.2.2.1 rd.2.2.1
        (by simpa only [pd.2.2.2.1,pow_one] using (prop p hp).2)
        (by simpa only [rd.2.2.2.1,pow_one,eq] using (prop r hr).2)
    have sub : N.image g⊆P := by
      intro q hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
      exact (prop p hp).1
    let h (q : ℕ):=a q-b q
    have le : (∑p∈N,a p) ≤ ∑q∈P,h q := calc
      _ ≤ ∑p∈N,h (g p) := Finset.sum_le_sum (fun p hp=>step p (Finset.mem_sdiff.mp hp).1 _ (prop p hp).1 (prop p hp).2)
      _ = ∑q∈N.image g,h q := (Finset.sum_image inj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun q hp _=>sub_nonneg.mpr (non q hp))
    have split:=Finset.sum_sdiff ts (f:=a)
    change (∑p∈N,a p)+(∑p∈T,a p)=∑p∈P,a p at split
    dsimp only [h] at le
    rw [Finset.sum_sub_distrib] at le
    change (∑p∈P,b p) ≤ ∑p∈T,a p
    linarith only [split,le]
  have truncStep {t x y : ℝ} (tp : 0≤t) (xp : 0<x) (gr : 3*x≤2*y) :
      (t+y)⁻¹ ≤ (t+x)⁻¹ - (if t≤x then (1/10)*x⁻¹ else 0) := by
    have yp : 0<y := by linarith
    have xp' : 0<t+x := by linarith
    have yp' : 0<t+y := by linarith
    have mid : 0<t+3*x/2 := by linarith
    have lower := inv_anti₀ mid (show t+3*x/2 ≤ t+y by linarith)
    by_cases low : t≤x
    · simp only [low,if_true]
      have gap : (t+x)⁻¹-(t+3*x/2)⁻¹=(x/2)/((t+x)*(t+3*x/2)) := by field_simp; ring
      have u : (t+x)*(t+3*x/2)≤(2*x)*(5*x/2) := mul_le_mul (by linarith) (by linarith) mid.le (by linarith)
      have fact : 1/(10*x) ≤ (x/2)/((t+x)*(t+3*x/2)) := by
        apply (div_le_div_iff₀ (by positivity) (mul_pos xp' mid)).mpr
        nlinarith only [u]
      have eq : (1/10)*x⁻¹=1/(10*x) := by ring
      linarith only [fact,eq,gap,lower]
    · rw [if_neg low,sub_zero]
      exact inv_anti₀ xp' (by linarith)
  have localCharge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (M : ℕ) (a b : ℕ→ℝ)
      (non : ∀q∈simples n,b q≤a q)
      (step : ∀p∈simples n,∀q∈simples n,q∣p+1 → a p≤a q-b q) :
      (∑p∈(simples n).filter (·≤M),b p) ≤ ∑p∈(terminals n).filter (·≤M),a p := by
    classical
    have master:=forestCharge hn (fun p=>if p≤M then a p else 0) (fun p=>if p≤M then b p else 0) (by
      intro q hq; split_ifs <;> simp_all only [le_refl]) (by
      intro p hp q hq d
      by_cases pm:p≤M
      · have g:=growth hp hq d
        have pos := (simpleData hq).1.two_le
        have qm:q≤M:=by omega
        simpa only [pm,qm,if_true] using step p hp q hq d
      · rw [if_neg pm]
        by_cases qm:q≤M
        · simp only [qm,if_true]; exact sub_nonneg.mpr (non q hq)
        · simp [qm])
    simpa only [←Finset.sum_filter] using master
  have localizedTruncatedCharge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T M : ℕ) :
      (∑p∈((simples n).filter (·≤M)).filter (fun p=>T≤p+1),((p:ℝ)+1)⁻¹) ≤
        10*∑p∈(terminals n).filter (·≤M),((T:ℝ)+(p+1))⁻¹ := by
    classical
    let h (p : ℕ) : ℝ:=((T:ℝ)+((p:ℝ)+1))⁻¹
    let b (p : ℕ) : ℝ:=if T≤p+1 then (1/10)*((p:ℝ)+1)⁻¹ else 0
    have non (q : ℕ) (_ : q∈simples n) : b q ≤ h q := by
      dsimp [b,h]
      split_ifs with low
      · have big : (T:ℝ)≤(q:ℝ)+1 := by exact_mod_cast low
        have qb : (0:ℝ)<q+1 := by positivity
        have t := inv_anti₀ (show (0:ℝ)<T+(q+1) by positivity) (show (T:ℝ)+(q+1) ≤ 10*(q+1) by linarith)
        have iden : (1/10)*((q:ℝ)+1)⁻¹ = (10*((q:ℝ)+1))⁻¹ := by rw [mul_inv_rev]; ring
        rwa [iden]
      · positivity
    have f:=localCharge hn M h b non (by
      intro p hp q hq d
      have gr:=growth hp hq d
      have data:=simpleData hq
      have mn:=data.1.two_le
      have nn:=data.2.1
      have rel : 3*((q:ℝ)+1)≤2*((p:ℝ)+1) := by exact_mod_cast (show 3*(q+1)≤2*(p+1) by omega)
      have v:=truncStep (t:=(T:ℝ)) (Nat.cast_nonneg _) (by positivity : (0:ℝ)<q+1) rel
      have iff : ((T:ℝ)≤(q:ℝ)+1) ↔ T≤q+1 := by exact_mod_cast Iff.rfl
      simpa only [h,b,iff] using v)
    change (∑p∈(simples n).filter (·≤M),if T≤p+1 then (1/10)*((p:ℝ)+1)⁻¹ else 0) ≤ _ at f
    rw [←Finset.sum_filter,←Finset.mul_sum] at f
    dsimp only [h] at f
    linarith only [f]
  exact ⟨fun _ hp=>terminalSmooth hn hp,localizedTruncatedCharge hn⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 3000 in
theorem terminalTail (A : ℕ) {δ : ℝ} (dp : 0<δ) :
    ∃T : ℕ,∀n M : ℕ,Erdos1052.IsUnitaryPerfect n →
    let P:=n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
    let V:=P.filter (fun p=>∀q∈P,¬q∣p+1)
    (∑p∈V.filter (fun p=>A<p ∧ p≤M),((p:ℝ)+1)⁻¹)≤2*δ →
    (∑p∈P.filter (fun p=>T<p ∧ p≤M),((p:ℝ)+1)⁻¹)≤30*δ := by
  let simples (n : ℕ) := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
  let repeats (n : ℕ) := n.primeFactors.filter (fun p=>p≠2 ∧ 2≤n.factorization p)
  let terminals (n : ℕ) := (simples n).filter (fun p=>∀q∈simples n,¬q∣p+1)
  have localizedTruncatedCharge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) := (primeForest hn).2
  have transferTerminals (A : ℕ) {δ : ℝ} (dp : 0<δ) :
      ∃T : ℕ,∀n M : ℕ,Erdos1052.IsUnitaryPerfect n →
      (∑p∈(terminals n).filter (fun p=>A<p ∧ p≤M),((p:ℝ)+1)⁻¹)≤2*δ →
      (∑p∈(simples n).filter (fun p=>T<p ∧ p≤M),((p:ℝ)+1)⁻¹)≤30*δ := by
    classical
    obtain ⟨T,big⟩:=exists_nat_gt (((A:ℝ)+1)/δ)
    have tp : (0:ℝ)<T := (div_pos (by positivity) dp).trans big
    refine ⟨T,?_⟩
    intro n M hn tail
    let X:=(terminals n).filter (·≤M)
    let L:=X.filter (·≤A)
    let U:=X\L
    let h (p : ℕ):ℝ:=((T:ℝ)+((p:ℝ)+1))⁻¹
    let w (p : ℕ):ℝ:=((p:ℝ)+1)⁻¹
    have ls : L⊆X := Finset.filter_subset _ _
    have cap : (∑p∈L,h p)≤δ := by
      have pt (p : ℕ) (_ : p∈L) : h p≤(T:ℝ)⁻¹ := inv_anti₀ tp (by linarith [Nat.cast_nonneg (α:=ℝ) p])
      have s:=Finset.sum_le_sum pt
      rw [Finset.sum_const,nsmul_eq_mul,←div_eq_mul_inv] at s
      have incl : L⊆Finset.range (A+1) := fun p hp=>Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
      have count : L.card≤A+1 := by simpa using Finset.card_le_card incl
      have realCount : (L.card:ℝ)≤(A:ℝ)+1 := by exact_mod_cast count
      exact s.trans ((div_le_iff₀ tp).mpr (by nlinarith only [realCount,(div_lt_iff₀ dp).mp big]))
    have inc : U⊆(terminals n).filter (fun p=>A<p ∧ p≤M) := by
      intro p hp
      obtain ⟨px,pl⟩:=Finset.mem_sdiff.mp hp
      obtain ⟨pv,pm⟩:=Finset.mem_filter.mp px
      exact Finset.mem_filter.mpr ⟨pv,lt_of_not_ge (fun le=>pl (Finset.mem_filter.mpr ⟨px,le⟩)),pm⟩
    have term : (∑p∈U,h p) ≤ 2*δ := calc
      _ ≤ ∑p∈U,w p := Finset.sum_le_sum (fun p _=>inv_anti₀ (by positivity : (0:ℝ)<p+1) (by linarith only [tp]))
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg inc (fun p _ _=>by dsimp [w]; positivity)).trans tail
    have split:=Finset.sum_sdiff ls (f:=h)
    change (∑p∈U,h p)+(∑p∈L,h p)=∑p∈X,h p at split
    have est:=localizedTruncatedCharge hn T M
    change _ ≤ 10*∑p∈X,h p at est
    have sub : (simples n).filter (fun p=>T<p ∧ p≤M) ⊆ ((simples n).filter (·≤M)).filter (fun p=>T≤p+1) := by
      intro p hp
      obtain ⟨ps,pt,pm⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ps,pm⟩,by omega⟩
    have included:=Finset.sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun p _ _=>by dsimp [w]; positivity)
    dsimp only [w] at included
    linarith only [included,est,split,cap,term]
  exact transferTerminals A dp

def H1 : Prop :=
  ∀ H K D : ℕ,0<D → ∃A : ℕ,∀E : Finset ℕ,(∀q∈E,q.Prime) →
    (∑q∈E,1/(q:ℚ)) ≤ H → ∀W : Finset ℕ,
    (∀p∈W,p.Prime ∧ A<p ∧ ((((p+1).primeFactors.erase 2).filter (fun q=>(p+1).factorization q=1))\E).card≤K) →
    (∑p∈W,1/((p:ℚ)+1)) ≤ 1/(D:ℚ)

def H2 : Prop :=
  ∀ c D : ℕ, 0 < D → ∃ H K A B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (H:ℚ) < ∑q∈R,1/(q:ℚ) →
      let V:=P.filter (fun p=>∀q∈P,¬q∣p+1)
      let J:=fun p : ℕ=>((p+1).primeFactors.erase 2).filter (fun q=>(p+1).factorization q=1)
      ∃E : Finset ℕ,E⊆R ∧ (∑q∈E,1/(q:ℚ))≤H ∧
        (∑p∈V.filter (fun p=>A<p ∧ p≤ m ∧ K<(J p\E).card),1/((p:ℚ)+1))≤1/(D:ℚ)

theorem castBridge (W : Finset ℕ) (d : ℕ) :
    (∑p∈W,1/((p:ℚ)+1))≤1/(d:ℚ) ↔ (∑p∈W,((p:ℝ)+1)⁻¹)≤(d:ℝ)⁻¹ := by
  let v : ℚ:=∑p∈W,1/((p:ℚ)+1)
  let u : ℚ:=1/(d:ℚ)
  have eq : (v:ℝ)=∑p∈W,((p:ℝ)+1)⁻¹ := by simp [v,one_div]
  have eq' : (u:ℝ)=(d:ℝ)⁻¹ := by simp [u,one_div]
  change v≤u ↔ _
  rw [←eq,←eq']
  exact_mod_cast Iff.rfl

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 := by
  classical
  intro analytic difficult c D dp
  have dd : 0<30*D := by omega
  have dq : (0:ℝ)<D := by exact_mod_cast dp
  let δ:ℝ:=((30*D:ℕ):ℝ)⁻¹
  have pos : 0<δ := inv_pos.mpr (by exact_mod_cast dd)
  obtain ⟨H,K,A,B,hard⟩:=difficult c (30*D) dd
  obtain ⟨A₀,easy⟩:=analytic H K (30*D) dd
  let cutoff:=max A A₀
  obtain ⟨T,control⟩:=terminalTail cutoff pos
  refine ⟨T,B,?_⟩
  intro n hn
  dsimp only
  intro four U sub prod sorted nonempty mb far
  let P:=n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
  let R:=n.primeFactors.filter (fun q=>q≠2 ∧ n.factorization q≠1)
  let m:=(n.primeFactors\(R\U)).card
  let V:=P.filter (fun p=>∀q∈P,¬q∣p+1)
  let J:=fun p : ℕ=>((p+1).primeFactors.erase 2).filter (fun q=>(p+1).factorization q=1)
  let W:=fun E : Finset ℕ=>V.filter (fun p=>A<p ∧ p≤ m ∧ K<(J p\E).card)
  have covers (p : ℕ) (hp : p∈V) : J p⊆R := by
    intro q hq
    obtain ⟨q2,qf⟩:=Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    have fac := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp ((primeForest hn).1 p hp)).2 qf
    have rep:=(Finset.mem_insert.mp fac).resolve_left q2
    obtain ⟨qn,odd,ex⟩:=Finset.mem_filter.mp rep
    exact Finset.mem_filter.mpr ⟨qn,odd,by omega⟩
  have kernel : ∃E : Finset ℕ,E⊆R ∧ (∑q∈E,1/(q:ℚ))≤H ∧ (∑p∈W E,1/((p:ℚ)+1))≤1/(30*D:ℕ) := by
    by_cases low : (∑q∈R,1/(q:ℚ))≤H
    · refine ⟨R,Finset.Subset.rfl,low,?_⟩
      have empty : W R=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨pv,_,_,large⟩:=Finset.mem_filter.mp hp
        rw [Finset.sdiff_eq_empty_iff_subset.mpr (covers p pv),Finset.card_empty] at large
        omega
      rw [empty,Finset.sum_empty]
      positivity
    · exact hard n hn four U sub prod sorted nonempty mb far (lt_of_not_ge low)
  obtain ⟨E,er,eh,ew⟩:=kernel
  let X:=V.filter (fun p=>cutoff<p ∧ p≤ m)
  let G:=X.filter (fun p=>(J p\E).card≤K)
  let Z:=X\G
  let w (p : ℕ):ℝ:=((p:ℝ)+1)⁻¹
  have gs : G⊆X := Finset.filter_subset _ _
  have gp (q : ℕ) (hq : q∈E) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (er hq)).1
  have g:=easy E gp eh G (by
    intro p hp
    obtain ⟨px,pc⟩:=Finset.mem_filter.mp hp
    obtain ⟨pv,lower,_⟩:=Finset.mem_filter.mp px
    have pp:=(Finset.mem_filter.mp pv).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp pp).1,(le_max_right _ _).trans_lt lower,pc⟩)
  have zs : Z⊆W E := by
    intro p hp
    obtain ⟨px,ng⟩:=Finset.mem_sdiff.mp hp
    obtain ⟨pv,ap,pm⟩:=Finset.mem_filter.mp px
    exact Finset.mem_filter.mpr ⟨pv,(le_max_left _ _).trans_lt ap,pm,lt_of_not_ge (fun h=>ng (Finset.mem_filter.mpr ⟨px,h⟩))⟩
  have h1 : (∑p∈G,w p)≤δ := (castBridge G (30*D)).mp g
  have h2 : (∑p∈Z,w p)≤δ := (Finset.sum_le_sum_of_subset_of_nonneg zs (fun p _ _=>by dsimp [w]; positivity)).trans ((castBridge (W E) (30*D)).mp ew)
  have split:=Finset.sum_sdiff gs (f:=w)
  change (∑p∈Z,w p)+(∑p∈G,w p)=∑p∈X,w p at split
  have xt : (∑p∈X,w p)≤2*δ := by linarith only [h1,h2,split]
  have result:=control n m hn xt
  have iden : 30*δ=(D:ℝ)⁻¹ := by dsimp [δ]; push_cast; field_simp
  rw [iden] at result
  exact (castBridge (P.filter (fun p=>T<p ∧ p≤ m)) D).mpr result

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1

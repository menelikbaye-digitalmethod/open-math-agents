import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1

/-! Follow the largest prime factor of x+1 until it leaves the support of n.
At marked exponent-one vertices the least odd prime in the side cofactor
either spends a repeated-prime supply or identifies the vertex uniquely. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H2_R2

open scoped BigOperators Classical


private theorem parent_spec {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ((p + 1).primeFactors.sup id).Prime ∧ (p + 1).primeFactors.sup id ∣ p+1 ∧ (p + 1).primeFactors.sup id < p := by
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have d : 2 ∣ p+1 := by omega
  have mem : 2 ∈ (p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,by omega⟩
  obtain ⟨r,hr,eq⟩ := Finset.exists_mem_eq_sup (p+1).primeFactors ⟨2,mem⟩ id
  have hm : (p + 1).primeFactors.sup id ∈ (p+1).primeFactors := by simpa [eq] using hr
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hm
  refine ⟨rp,rd,?_⟩
  have ne : (p + 1).primeFactors.sup id ≠ p+1 := by
    rintro e
    rw [e] at rp
    have := hp.two_le
    have := (Nat.dvd_prime rp).mp d
    omega
  have le := Nat.le_of_dvd (Nat.succ_pos _) rd
  have diff : (p + 1).primeFactors.sup id ≠ p := by
    intro e
    rw [e] at rd
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp rd))
  omega


open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)



private theorem comp {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩)

private theorem liftPrime {n p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ 2*n) : p ∣ n :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr hne).dvd_of_dvd_mul_left hd

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have := hp.factorization_pos_of_dvd h.2.ne' hd
  have := mt (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hn
  omega

private theorem side_spec :
  let L (x : ℕ) := (x+1).primeFactors.sup id
  let d (x : ℕ) := (x+1)/L x
  let Mark (x : ℕ) := 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1
  let side (x : ℕ) := (ordCompl[2] (d x)).minFac
  ∀ {x : ℕ} (hx : x.Prime) (h2 : x ≠ 2) (hm : Mark x),
(side x).Prime ∧ side x ≠ 2 ∧ side x ∣ x+1 := by
  intro L d Mark side x hx h2 hm
  have hp := parent_spec hx h2
  have hd : L x ∣ x+1 := hp.2.1
  have hpos : 0 < d x := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.1.pos
  have hodd := Nat.not_dvd_ordCompl Nat.prime_two hpos.ne'
  have hs := Nat.minFac_dvd (ordCompl[2] (d x))
  have heq : d x * L x = x+1 := Nat.div_mul_cancel hd
  refine ⟨Nat.minFac_prime hm.2.2, fun e => hodd (Eq.mp (congrArg (fun r => r ∣ ordCompl[2] (d x)) e) hs), ?_⟩
  exact (hs.trans (Nat.ordCompl_dvd _ _)).trans ⟨L x,heq.symm⟩

private theorem make_trace :
  let L (x : ℕ) := (x+1).primeFactors.sup id
  let d (x : ℕ) := (x+1)/L x
  let Mark (x : ℕ) := 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1
  let Walk (n : ℕ) := Relation.ReflTransGen (fun x y : ℕ => x≠2 ∧ y=L x ∧ y∣n)
  let Counter (f : ℕ → ℕ) := f 2=0 ∧ ∀ x, x.Prime → x≠2 → f x=f (L x)+(if Mark x then 1 else 0)
  ∀ {n p : ℕ} (hp : p.Prime) (hnp : p ∣ n),
∃ (U : Finset ℕ) (b : ℕ), Walk n p b ∧ (∀ x ∈ U, Walk n p x) ∧ b.Prime ∧ b ∣ n ∧ (b=2 ∨ ¬ L b ∣ n) ∧
      (∀ x ∈ U, x ≤ p ∧ x.Prime ∧ x ≠ 2 ∧ x ∣ n ∧ Mark x) ∧
      ∀ f, Counter f → f p = f b + U.card := by
  intro L d Mark Walk Counter n p hp hnp
  classical
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases endNow : p=2 ∨ ¬ L p ∣ n
    · exact ⟨∅,p,.refl,by simp,hp,hnp,endNow,by simp,by simp⟩
    push Not at endNow
    obtain ⟨lp, _, lt⟩ := parent_spec hp endNow.1
    change L p < p at lt
    obtain ⟨U,b,path,reachable,bp,bd,stop,mem,val⟩ := ih (L p) lt lp endNow.2
    have first : Walk n p (L p) := .single ⟨endNow.1,rfl,endNow.2⟩
    refine ⟨if Mark p then insert p U else U,b,first.trans path,?_,bp,bd,stop,?_,?_⟩
    · intro x hx
      split at hx
      next =>
        rcases Finset.mem_insert.mp hx with rfl | old
        · exact .refl
        · exact first.trans (reachable x old)
      next => exact first.trans (reachable x hx)
    · intro x hx
      split at hx
      next m =>
        rcases Finset.mem_insert.mp hx with rfl | old
        · exact ⟨le_rfl,hp,endNow.1,hnp,m⟩
        · exact ⟨(mem x old).1.trans lt.le,(mem x old).2⟩
      next => exact ⟨(mem x hx).1.trans lt.le,(mem x hx).2⟩
    · intro f cf
      have fresh : p ∉ U := fun h => (mem p h).1.not_gt lt
      rw [cf.2 p hp endNow.1, val f cf]
      by_cases m : Mark p <;> simp [m,fresh,Nat.add_assoc]

private theorem small_value :
  let L (x : ℕ) := (x+1).primeFactors.sup id
  let d (x : ℕ) := (x+1)/L x
  let Mark (x : ℕ) := 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1
  let Counter (f : ℕ → ℕ) := f 2=0 ∧ ∀ x, x.Prime → x≠2 → f x=f (L x)+(if Mark x then 1 else 0)
  ∀ {f : ℕ → ℕ} (cf : Counter f) {x : ℕ} (hx : x.Prime),
f x ≤ x := by
  intro L d Mark Counter f cf x hx
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases x2 : x=2
    · subst x; simp [cf.1]
    have par := parent_spec hx x2
    have lt : L x < x := par.2.2
    have prev := ih (L x) lt par.1
    rw [cf.2 x hx x2]
    split <;> omega

/-- Each exponent-one source spends one copy of r in the divisor sum. -/
private lemma source_capacity {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (r2 : r ≠ 2) (T : Finset ℕ)
    (mem : ∀ x ∈ T, x ∈ n.primeFactors ∧ n.factorization x=1 ∧ r ∣ x+1) :
    T.card ≤ n.factorization r := by
  let g (x : ℕ) := 1 + x^n.factorization x
  have one (x) (hx : x ∈ T) : r ∣ g x := by
    simpa [g,(mem x hx).2.1,add_comm] using (mem x hx).2.2
  have localProd : r ^ T.card ∣ ∏ x ∈ T, g x := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ => r) g one
  have allProd := Finset.prod_dvd_prod_of_subset T n.primeFactors g (fun x hx => (mem x hx).1)
  have d : r ^ T.card ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact localProd.trans allProd
  apply (rp.pow_dvd_iff_le_factorization hn.2.ne').mp
  exact (((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left T.card).dvd_of_dvd_mul_left d

private lemma unique_source {n x y r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (xp : x.Prime) (xd : x ∣ n) (xe : n.factorization x=1)
    (yp : y.Prime) (yd : y ∣ n) (ye : n.factorization y=1)
    (rp : r.Prime) (r2 : r ≠ 2) (rs : ¬ r^2 ∣ n)
    (rx : r ∣ x+1) (ry : r ∣ y+1) : x=y := by
  by_contra ne
  apply collision hn (Nat.mem_primeFactors.mpr ⟨xp,xd,hn.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨yp,yd,hn.2.ne'⟩) ne ye rp r2 rs ry
  simpa [xe] using rx

set_option maxHeartbeats 1600000 in
private lemma small_charge :
  let L (x : ℕ) := (x+1).primeFactors.sup id
  let d (x : ℕ) := (x+1)/L x
  let Mark (x : ℕ) := 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1
  let side (x : ℕ) := (ordCompl[2] (d x)).minFac
  let smallSet := (Finset.range 2100).filter fun r =>
    r.Prime ∧ (r=31 ∨ 152 ≤ r) ∧ r%3=1 ∧ r≠433 ∧ r≠991 ∧ r≠1213 ∧ r≠1783
  let Branch (t : Fin 1100221) (p n : ℕ) (S : Finset ℕ) :=
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
      (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
      4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
        w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
        ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
      16∣a ∧ a%64≠32 ∧ 31∣n ∧
      (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
      (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  ∀ {t p n S} (br : Branch t p n S) {x : ℕ}
    (xp : x.Prime) (x2 : x≠2) (xd : x∣n) (xs : x∉S) (hm : Mark x)
    (low : side x < 2100),
side x ∈ smallSet := by
  intro L d Mark side smallSet Branch t p n S br x xp x2 xd xs hm low
  obtain ⟨hn,_,spec,good,weight,_,h3,h5,h7,h19,_,_,_,_,small,h607,h223,
    no433,no991,no1213,no1783,_,_,_,_,_,_⟩ := br
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((spec z).mp hz).1, good z hz⟩) weight
  have sq {z : ℕ} (zp : z.Prime) (z2 : z≠2) (zl : z<2100) : ¬ z^2 ∣ n :=
    fun dz => (big z ((spec z).mpr ⟨zp,z2,dz⟩)).not_gt zl
  let r := side x
  obtain ⟨rp,r2,rx⟩ := side_spec xp x2 hm
  have xe := simple hn xp xd (fun dz => xs ((spec x).mpr ⟨xp,x2,dz⟩))
  have cx := comp hn xp xd
  rw [xe,pow_one] at cx
  have rd : r ∣ n := liftPrime rp r2 (rx.trans cx)
  have xhigh : 2100 < x := lt_of_le_of_lt hm.1 (parent_spec xp x2).2.2
  have avoid (z q : ℕ) (zp : z.Prime) (z2 : z ≠ 2) (zl : z<2100) (zd : z ∣ n)
      (qz : q ∣ z+1) (e : r=q) : False := by
    have eq := unique_source hn xp xd xe zp zd (simple hn zp zd (sq zp z2 zl))
      rp r2 (sq rp r2 low) rx (show r ∣ z+1 from e.symm ▸ qz)
    exact (lt_trans zl xhigh).ne eq.symm
  have n3 : r≠3 := avoid 5 3 (by decide) (by decide) (by decide) h5 (by decide)
  have n5 : r≠5 := avoid 19 5 (by decide) (by decide) (by decide) h19 (by decide)
  have n7 : r≠7 := avoid 223 7 (by norm_num) (by decide) (by decide) h223 (by decide)
  have n19 : r≠19 := avoid 607 19 (by norm_num) (by decide) (by decide) h607 (by decide)
  have res : r%3=1 := by
    have nd : ¬3 ∣ r := fun h => n3 ((Nat.prime_dvd_prime_iff_eq (by decide) rp).mp h).symm
    by_contra ne
    have d3 : 3 ∣ r+1 := by omega
    apply n5
    exact unique_source hn rp rd (simple hn rp rd (sq rp r2 low)) (by decide) h5
      (simple hn (by decide) h5 (sq (by decide) (by decide) (by decide)))
      (by decide) (by decide) (sq (by decide) (by decide) (by decide)) d3 (by decide)
  have range' : r=31 ∨ 152 ≤ r := by
    by_cases hr : 152 ≤ r
    · exact Or.inr hr
    · apply Or.inl
      rcases small r rp rd (Nat.lt_of_not_ge hr) with e | e | e | e | e | e
      · exact (r2 e).elim
      · exact (n3 e).elim
      · exact (n5 e).elim
      · exact (n7 e).elim
      · exact (n19 e).elim
      · exact e
  change r ∈ smallSet
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr low,rp,range',res,
    fun e => no433 (e ▸ rd),fun e => no991 (e ▸ rd),
    fun e => no1213 (e ▸ rd),fun e => no1783 (e ▸ rd)⟩

/- Bound the distinct large simple side primes on the supported chain. -/
def H1 : Prop :=
  let L (x : ℕ) := (x+1).primeFactors.sup id
  let d (x : ℕ) := (x+1)/L x
  let Mark (x : ℕ) := 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1
  let side (x : ℕ) := (ordCompl[2] (d x)).minFac
  let Walk (n : ℕ) := Relation.ReflTransGen (fun x y : ℕ => x≠2 ∧ y=L x ∧ y∣n)
  let Branch (t : Fin 1100221) (p n : ℕ) (S : Finset ℕ) :=
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
      (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
      4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
        w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
        ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
      16∣a ∧ a%64≠32 ∧ 31∣n ∧
      (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
      (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  ∀ t, ∃ K : ℕ, ∀ p n S (U : Finset ℕ), Branch t p n S → (p%4=3 ∨ 2100≤L p) →
     (∀ x ∈ U, Walk n p x ∧ Mark x) → (((U \ S).image side).filter fun r => r ∉ S ∧ 2100 ≤ r).card ≤ K

/- Bound charges to a repeated prime only when its exponent exceeds t. -/
def H2 : Prop :=
  let L (x : ℕ) := (x+1).primeFactors.sup id
  let d (x : ℕ) := (x+1)/L x
  let Mark (x : ℕ) := 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1
  let side (x : ℕ) := (ordCompl[2] (d x)).minFac
  let Walk (n : ℕ) := Relation.ReflTransGen (fun x y : ℕ => x≠2 ∧ y=L x ∧ y∣n)
  let Branch (t : Fin 1100221) (p n : ℕ) (S : Finset ℕ) :=
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
      (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
      4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
        w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
        ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
      16∣a ∧ a%64≠32 ∧ 31∣n ∧
      (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
      (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  ∀ t, ∃ K : ℕ, ∀ p n S (U : Finset ℕ), Branch t p n S → (p%4=3 ∨ 2100≤L p) →
     (∀ x ∈ U, Walk n p x ∧ Mark x) → ∀ r ∈ S, (t:ℕ) < n.factorization r → ((U \ S).filter fun x => side x = r).card ≤ K

/- Bound the counter at a large unsupported successor of an even-exponent endpoint. -/
def H3 : Prop :=
  let L (x : ℕ) := (x+1).primeFactors.sup id
  let d (x : ℕ) := (x+1)/L x
  let Mark (x : ℕ) := 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1
  let Walk (n : ℕ) := Relation.ReflTransGen (fun x y : ℕ => x≠2 ∧ y=L x ∧ y∣n)
  let Counter (f : ℕ → ℕ) := f 2=0 ∧ ∀ x, x.Prime → x≠2 → f x=f (L x)+(if Mark x then 1 else 0)
  let Branch (t : Fin 1100221) (p n : ℕ) (S : Finset ℕ) :=
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
      (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
      4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
        w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
        ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
      16∣a ∧ a%64≠32 ∧ 31∣n ∧
      (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
      (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  ∀ t, ∃ K : ℕ, ∀ p n S b, Branch t p n S → (p%4=3 ∨ 2100≤L p) →
    Walk n p b → b ∈ S → Even (n.factorization b) → (t:ℕ) < L b → ¬ L b ∣ n →
    ∀ f, Counter f → f (L b) ≤ K

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro large repeated escape t
  let L (x : ℕ) := (x+1).primeFactors.sup id
  let d (x : ℕ) := (x+1)/L x
  let Mark (x : ℕ) := 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1
  let side (x : ℕ) := (ordCompl[2] (d x)).minFac
  let Walk (n : ℕ) := Relation.ReflTransGen (fun x y : ℕ => x≠2 ∧ y=L x ∧ y∣n)
  let Counter (f : ℕ → ℕ) := f 2=0 ∧ ∀ x, x.Prime → x≠2 → f x=f (L x)+(if Mark x then 1 else 0)
  let smallSet := (Finset.range 2100).filter fun r =>
    r.Prime ∧ (r=31 ∨ 152 ≤ r) ∧ r%3=1 ∧ r≠433 ∧ r≠991 ∧ r≠1213 ∧ r≠1783
  let Branch (t : Fin 1100221) (p n : ℕ) (S : Finset ℕ) :=
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
      (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
      4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
        w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
        ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
      16∣a ∧ a%64≠32 ∧ 31∣n ∧
      (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
      (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  obtain ⟨A,ha⟩ := large t
  obtain ⟨B,hb⟩ := repeated t
  obtain ⟨C,hc⟩ := escape t
  refine ⟨A + 44*max B (t:ℕ) + 44 + smallSet.card + max (t:ℕ) C + 1, ?_⟩
  intro p hp f hf2 hf
  obtain ⟨⟨n,S,br⟩,ad⟩ := hp
  change Branch t p n S at br
  change p%4=3 ∨ 2100≤L p at ad
  have cf : Counter f := ⟨hf2,hf⟩
  have brCopy := br
  obtain ⟨hn,_,spec,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht,size,hpF,_,_,_⟩ := brCopy
  obtain ⟨U,b,path,reachable,bp,bd,stop,verts,score⟩ :=
    make_trace (Nat.prime_of_mem_primeFactors hpF) (Nat.dvd_of_mem_primeFactors hpF)
  have valid (x) (hx : x ∈ U) := And.intro (reachable x hx) (verts x hx).2.2.2.2
  let largeSides := (((U \ S).image side).filter fun r => r ∉ S ∧ 2100 ≤ r)
  have lastBound : f b ≤ max (t:ℕ) C + 1 := by
    rcases stop with rfl | lost
    · simp [hf2]
    by_cases b2 : b=2
    · simp [b2,hf2]
    obtain ⟨lp,ld,_⟩ := parent_spec bp b2
    have lBound : f (L b) ≤ max (t:ℕ) C := by
      by_cases low : L b ≤ (t:ℕ)
      · exact (small_value cf lp).trans (low.trans (le_max_left _ _))
      have l2 : L b ≠ 2 := by
        intro e
        have lowt := ((spec (t:ℕ)).mp ht).1.two_le
        exact low (e.symm ▸ lowt)
      have even : Even (n.factorization b) := by
        by_contra ne
        have odd : Odd (n.factorization b) := Nat.not_even_iff_odd.mp ne
        have hdiv : b+1 ∣ b^n.factorization b+1 := by
          simpa using odd.nat_add_dvd_pow_add_pow b 1
        exact lost (liftPrime lp l2 ((ld.trans hdiv).trans (comp hn bp bd)))
      have bs : b ∈ S := by
        apply (spec b).mpr
        refine ⟨bp,b2,(bp.pow_dvd_iff_le_factorization hn.2.ne').mpr ?_⟩
        have pos := bp.factorization_pos_of_dvd hn.2.ne' bd
        obtain ⟨v,hv⟩ := even
        omega
      exact (hc p n S b br ad path bs even (Nat.lt_of_not_ge low) lost f cf).trans (le_max_right _ _)
    rw [cf.2 b bp b2]
    exact Nat.add_le_add lBound (by split <;> decide)
  let V := U \ S
  have vm {x : ℕ} (hx : x ∈ V) := Finset.mem_sdiff.mp hx
  let W := V.filter fun x => side x ∉ S
  have inject : (W : Set ℕ).InjOn side := by
    intro x hx y hy eq
    obtain ⟨vx,rx⟩ := Finset.mem_filter.mp hx
    obtain ⟨vy,_⟩ := Finset.mem_filter.mp hy
    obtain ⟨_,xp,x2,xd,mx⟩ := verts x (vm vx).1
    obtain ⟨_,yp,y2,yd,my⟩ := verts y (vm vy).1
    have sx := simple hn xp xd (fun h => (vm vx).2 ((spec x).mpr ⟨xp,x2,h⟩))
    have sy := simple hn yp yd (fun h => (vm vy).2 ((spec y).mpr ⟨yp,y2,h⟩))
    obtain ⟨rp,r2,dx⟩ := side_spec xp x2 mx
    have dy := (side_spec yp y2 my).2.2
    exact unique_source hn xp xd sx yp yd sy rp r2 (fun h => rx ((spec _).mpr ⟨rp,r2,h⟩))
      dx (show side x ∣ y+1 from eq.symm ▸ dy)
  have mapTo : Set.MapsTo side (W : Set ℕ) (↑(smallSet ∪ largeSides) : Set ℕ) := by
    intro x hx
    obtain ⟨vx,rx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,xp,x2,xd,mx⟩ := verts x (vm vx).1
    by_cases low : side x < 2100
    · exact Finset.mem_union_left _ (small_charge br xp x2 xd (vm vx).2 mx low)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem side vx,rx,Nat.le_of_not_gt low⟩)
  have wbound := (Finset.card_le_card_of_injOn side mapTo inject).trans
    (Finset.card_union_le smallSet (largeSides))
  have lbound : largeSides.card ≤ A := ha p n S U br ad valid
  have each (r) (hr : r ∈ S) : (V.filter fun x => side x=r).card ≤ max B (t:ℕ) := by
    by_cases hi : (t:ℕ) < n.factorization r
    · exact (hb p n S U br ad valid r hr hi).trans (le_max_left _ _)
    apply le_trans _ ((Nat.le_of_not_gt hi).trans (le_max_right _ _))
    apply source_capacity hn ((spec r).mp hr).1 ((spec r).mp hr).2.1
    intro x hx
    obtain ⟨vx,eq⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,xp,x2,xd,mx⟩ := verts x (vm vx).1
    exact ⟨Nat.mem_primeFactors.mpr ⟨xp,xd,hn.2.ne'⟩,
      simple hn xp xd (fun h => (vm vx).2 ((spec x).mpr ⟨xp,x2,h⟩)),
      eq ▸ (side_spec xp x2 mx).2.2⟩
  have fibers : (V.filter fun x => side x ∈ S).card ≤ 44*max B (t:ℕ) := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter V S side]
    calc
      _ ≤ ∑ _r ∈ S, max B (t:ℕ) := Finset.sum_le_sum each
      _ = S.card * max B (t:ℕ) := by simp
      _ ≤ 44 * max B (t:ℕ) := Nat.mul_le_mul_right _ size
  have partition := Finset.card_filter_add_card_filter_not (s:=V) (fun x => side x ∈ S)
  have cover := Finset.card_le_card_sdiff_add_card (s:=U) (t:=S)
  change U.card ≤ V.card + S.card at cover
  change _ + W.card = V.card at partition
  have total := score f cf
  clear * - total lastBound cover partition fibers lbound wbound size
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H2_R2

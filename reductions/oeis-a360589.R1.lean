import OMAStatements.S_oeis_a360589
-- Credit: @minimumnz
/-! Count smooth nondivisors after dividing by the radical. -/
namespace OMA.R_oeis_a360589_R1
open OMA.S_oeis_a360589

private def bad (P : Finset ℕ) (S : ℕ) : Finset ℕ :=
  (Finset.Icc 1 S).filter (fun d => d.primeFactors ⊆ P ∧ ¬d ∣ S)

/-- Descent when the cofactor already sees every prime up to its own size. -/
private def covered_descent : Prop := ∀ n S : ℕ, 0 < n → rad n * S = n → 2 ≤ (bad n.primeFactors S).card →
  (∀ p : ℕ, p.Prime → p ≤ S → p ∣ n) →
  ∃ m, 0 < m ∧ m < n ∧ (bad n.primeFactors S).card ≤ f m

private def initialSegment (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → q < p → q ∣ n

/-- Descent for squareful candidates supported on an initial segment of primes. -/
def H1 : Prop := ∀ n S : ℕ, 0 < n → rad n * S = n → rad n ∣ S →
  initialSegment n → 2 ≤ (bad n.primeFactors S).card →
  ∃ m, 0 < m ∧ m < n ∧ (bad n.primeFactors S).card ≤ f m

/-- Descent for squareful candidates whose prime support skips a smaller prime. -/
def H2 : Prop := ∀ n S : ℕ, 0 < n → rad n * S = n → rad n ∣ S →
  (¬ initialSegment n) → 2 ≤ (bad n.primeFactors S).card →
  ∃ m, 0 < m ∧ m < n ∧ (bad n.primeFactors S).card ≤ f m

private theorem radpos (n : ℕ) : 0 < rad n := by
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem rad_factors (n : ℕ) : (rad n).primeFactors=n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

private theorem rad_iff {a b : ℕ} : rad a=rad b ↔ a.primeFactors=b.primeFactors := by
  refine ⟨fun h => ?_, fun h => by simp [rad,h]⟩
  simpa only [rad_factors] using congrArg Nat.primeFactors h

private theorem rad_factor (n : ℕ) : rad n*(n/rad n)=n := by
  exact Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)

theorem smooth_nondivisors {n S : ℕ} (hn : 0 < n) (hs : rad n*S=n) :
    f n=(bad n.primeFactors S).card := by
  classical
  let R := rad n
  have hr : 0 < R := radpos n
  have him : ((bad n.primeFactors S).image (fun x => R*x)) =
      (Finset.Ico 1 n).filter (fun k => rad k = rad n ∧ ¬k ∣ n) := by
    ext k
    constructor
    · intro hk
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hdI,hdP,hnd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1,hdS⟩ := Finset.mem_Icc.mp hdI
      have hdlt : d < S := lt_of_le_of_ne hdS (fun e => hnd (e ▸ dvd_rfl))
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.mul_pos hr hd1,?_⟩,rad_iff.mpr ?_,?_⟩
      · rw [←hs]; exact Nat.mul_lt_mul_of_pos_left hdlt hr
      · rw [Nat.primeFactors_mul hr.ne' (by omega),show R.primeFactors=n.primeFactors from rad_factors n]
        exact Finset.union_eq_left.mpr hdP
      · rw [←hs]; change ¬ R*d ∣ R*S; simpa only [Nat.mul_dvd_mul_iff_left hr] using hnd
    · intro hk
      obtain ⟨hkI,he,hnd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1,hkn⟩ := Finset.mem_Ico.mp hkI
      have eqP := rad_iff.mp he
      have hR : R ∣ k := (Nat.prod_primeFactors_dvd_iff (by omega)).mpr eqP.symm.subset
      obtain ⟨d,rfl⟩ := hR
      have hd1 : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hk1)
      have hrd : R*d < R*S := by change R*d < rad n*S; rwa [hs]
      have hds : d < S := (Nat.mul_lt_mul_left hr).mp hrd
      refine Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1,hds.le⟩,?_,?_⟩,rfl⟩
      · exact (Nat.primeFactors_mono (dvd_mul_left d R) (by positivity)).trans eqP.subset
      · intro hh; exact hnd (hs ▸ Nat.mul_dvd_mul_left R hh)
  rw [f,←him,Finset.card_image_of_injective]
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h

private theorem unbounded (B : ℕ) : ∃ n, 0 < n ∧ B < f n := by
  let S := 2^(B+3)
  let n := 6*S
  have hs : 0 < S := by dsimp [S]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have six : Nat.primeFactors 6 = {2,3} := by
    change (2*3).primeFactors = _
    rw [Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,Nat.prime_three.primeFactors]
    decide
  have twos : S.primeFactors={2} := by simp [S,Nat.primeFactors_pow,Nat.prime_two.primeFactors]
  have hP : n.primeFactors={2,3} := by simp [n,Nat.primeFactors_mul (by decide : 6≠0) hs.ne',six,twos]; decide
  have R : rad n=6 := by simp [rad,hP]
  refine ⟨n,hn,?_⟩
  rw [smooth_nondivisors hn (S := S) (by simp [R,n])]
  let g (i : ℕ) := 3*2^i
  have hIn : (Finset.range (B+1)).image g ⊆ bad n.primeFactors S := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have ib : i≤B := by simpa using Finset.mem_range.mp hi
    have ip : 2^i ≤ 2^B := Nat.pow_le_pow_right (by decide) ib
    have gi : 0 < g i := by dsimp [g]; positivity
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨gi,?_⟩,?_,?_⟩
    · dsimp [g,S]; rw [pow_add]; norm_num; omega
    · rw [hP]; dsimp [g]
      rw [Nat.primeFactors_mul (by decide) (by positivity),Nat.prime_three.primeFactors]
      have sub : (2^i).primeFactors ⊆ ({2} : Finset ℕ) := by
        cases i with
        | zero => simp
        | succ i => simp [Nat.primeFactors_pow,Nat.prime_two.primeFactors]
      exact Finset.union_subset (by decide) (sub.trans (by decide))
    · intro hd
      have dv : 3 ∣ 2^(B+3) := (dvd_mul_right 3 (2^i)).trans hd
      have e := Nat.prime_three.dvd_of_dvd_pow dv
      norm_num at e
  have hinj : Function.Injective g := by
    intro i j he
    exact Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he)
  have hcard := Finset.card_le_card hIn
  rw [Finset.card_image_of_injective _ hinj,Finset.card_range] at hcard
  omega

private theorem many_records : (Set.ofPred IsRecord).Infinite := by
  classical
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  let M := (Finset.range (B+1)).sup f
  have hex := unbounded M
  let n := Nat.find hex
  have hn : 0 < n ∧ M < f n := Nat.find_spec hex
  have hnB : B < n := by
    by_contra! he
    have bound : f n ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega : n<B+1))
    omega
  refine ⟨n,⟨hn.1,?_⟩,hnB⟩
  intro j hj hlt
  have neg := Nat.find_min hex hlt
  omega

private theorem no_prime_power {n : ℕ} (hf : 0<f n) : ¬ IsPrimePow n := by
  intro hn
  obtain ⟨p,k,pp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨m,hm⟩ := Finset.card_pos.mp hf
  obtain ⟨hi,hR,hnd⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmpos,hmle⟩ := Finset.mem_Ico.mp hi
  have hp : m.primeFactors = {p} := by
    simpa [Nat.primeFactors_pow _ hk.ne',pp.primeFactors] using rad_iff.mp hR
  obtain ⟨q,j,qp,hj,hq⟩ := (isPrimePow_nat_iff m).mp (by
    exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by simp [hp]))
  have ep : q=p := by
    have mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨qp,hq ▸ dvd_pow_self _ hj.ne',(by omega)⟩
    simpa [hp] using mem
  subst q; subst m
  have hjk : j ≤ k := by by_contra! h; have := Nat.pow_lt_pow_right pp.one_lt h; omega
  exact hnd (pow_dvd_pow p hjk)

private theorem nonsquarefree {n : ℕ} (hf : 0 < f n) : ¬ Squarefree n := by
  intro hn
  obtain ⟨m,hm⟩ := Finset.card_pos.mp hf
  obtain ⟨hi,he,hnd⟩ := Finset.mem_filter.mp hm
  have e : rad n=n := Nat.prod_primeFactors_of_squarefree hn
  have hs : (m.primeFactors ⊆ n.primeFactors) := (rad_iff.mp he).subset
  have hmrad : rad n ∣ m := by rw [←he]; exact Nat.prod_primeFactors_dvd m
  rw [e] at hmrad
  exact (not_le.mpr (Finset.mem_Ico.mp hi).2) (Nat.le_of_dvd (Finset.mem_Ico.mp hi).1 hmrad)


/-- Every prime factor of a record is bounded by its radical cofactor. -/
theorem record_prime_bound {n S : ℕ} (hrec : IsRecord n) (hs : rad n*S=n) :
    ∀ p ∈ n.primeFactors, p ≤ S := by
  classical
  intro p hp
  by_contra! high
  let Q := n.primeFactors.erase p
  let T := ∏ v ∈ Q,v
  have qp (v : ℕ) (hv : v ∈ Q) : v.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hv).2
  have ht : 0 < T := Finset.prod_pos fun v hv => (qp v hv).pos
  have htp : T.primeFactors=Q := Nat.primeFactors_prod qp
  have hn := hrec.1
  have hS : 0 < S := by
    apply Nat.pos_of_ne_zero
    intro hz; rw [hz,mul_zero] at hs; omega
  have hd : S ∣ n := hs ▸ dvd_mul_left _ _
  have sub (d : ℕ) (ds : d ≤ S) (orig : d.primeFactors ⊆ n.primeFactors) :
      d.primeFactors ⊆ Q := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun e => by subst v; have := Nat.le_of_mem_primeFactors hv; omega,orig hv⟩
  have hq : (T*S).primeFactors=Q := by
    rw [Nat.primeFactors_mul ht.ne' hS.ne',htp,Finset.union_eq_left]
    exact sub S le_rfl (Nat.primeFactors_mono hd (by omega))
  have eqrad : rad (T*S)=T := by simp [rad,hq,T]
  have eqb : bad Q S = bad n.primeFactors S := by
    ext d; simp only [bad,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨h,hh,nd⟩; exact ⟨h,hh.trans (Finset.erase_subset _ _),nd⟩
    · rintro ⟨h,hh,nd⟩; exact ⟨h,sub d h.2 hh,nd⟩
  have hT : p*T=rad n := Finset.mul_prod_erase n.primeFactors id hp
  have hlt : T*S < n := by
    rw [←hs,←hT,mul_assoc]
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    have hpos := Nat.mul_pos ht hS
    nlinarith
  have impossible := hrec.2 (T*S) (Nat.mul_pos ht hS) hlt
  rw [smooth_nondivisors (Nat.mul_pos ht hS) (S := S) (by rw [eqrad]),
    smooth_nondivisors hn hs,hq,eqb] at impossible
  omega

private theorem only_multiple {p d S : ℕ} (dp : p ∣ d) (hd : 0 < d) (ub : d ≤ S)
    (large : S < 2*p) : d=p := by
  obtain ⟨k,rfl⟩ := dp
  by_cases z : k=0
  · simp [z] at hd
  by_cases one : k=1
  · simp [one]
  have h : 2 ≤ k := by omega
  have := Nat.mul_le_mul_left p h
  omega

private theorem spare {S p : ℕ} (hs : 7 ≤ S) (hp : S < 2*p) (plt : p < S) :
    ∃ u : ℕ, 0 < u ∧ u ≤ S ∧ Odd u ∧ u ≠ p ∧ ¬u ∣ S := by
  by_cases seven : S=7
  · subst S
    refine ⟨3,by decide,by decide,by decide,by omega,by decide⟩
  let h := (S-2)/2
  let u := 2*h+1
  let v := 2*(h-1)+1
  have hu : 0<u ∧ u<S ∧ S<2*u := by dsimp [u,h]; omega
  have hv : 0<v ∧ v<S ∧ S<2*v := by dsimp [v,h]; omega
  by_cases e : u=p
  · exact ⟨v,hv.1,hv.2.1.le,⟨h-1,rfl⟩,by dsimp [u,v,h] at *; omega,
      fun dv => (ne_of_gt hv.2.1) (only_multiple dv (by omega) le_rfl hv.2.2)⟩
  · exact ⟨u,hu.1,hu.2.1.le,⟨h,rfl⟩,e,
      fun du => (ne_of_gt hu.2.1) (only_multiple du (by omega) le_rfl hu.2.2)⟩

private theorem small_cofactor {P : Finset ℕ} {S : ℕ} (hs : S≤6) :
    (bad P S).card ≤ 3 ∧ (2 ≤ (bad P S).card → 5 ≤ S) := by
  have sub : bad P S ⊆ (Finset.Icc 1 S).filter (fun d => ¬d ∣ S) :=
    fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.2⟩
  have c := Finset.card_le_card sub
  have calc_bound : ∀ i : Fin 7, ((Finset.Icc 1 i.val).filter (fun d => ¬d ∣ i.val)).card ≤ 3 ∧
      (2 ≤ ((Finset.Icc 1 i.val).filter (fun d => ¬d ∣ i.val)).card → 5 ≤ i.val) := by decide +kernel
  have bnd := calc_bound ⟨S,by omega⟩
  exact ⟨c.trans bnd.1,fun h => bnd.2 (h.trans c)⟩

private theorem first_descent : covered_descent := by
  classical
  intro n S hn hs hb all
  have prime_in (p : ℕ) (hp : p.Prime) (le : p≤S) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,all p hp le,hn.ne'⟩
  by_cases small : S ≤ 6
  · obtain ⟨bc,hs5⟩ := small_cofactor (P := n.primeFactors) small
    have s5 := hs5 hb
    have d (p : ℕ) (pp : p.Prime) (le : p≤S) : p ∣ rad n := by
      apply Nat.dvd_of_mem_primeFactors
      rw [rad_factors]; exact prime_in p pp le
    have dr : 15 ∣ rad n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
      (d 3 Nat.prime_three (by omega)) (d 5 (by decide) (by omega))
    have r15 := Nat.le_of_dvd (radpos n) dr
    have first : 3 ≤ f 54 := by decide +kernel
    refine ⟨54,by decide,?_,bc.trans first⟩
    rw [←hs]; nlinarith [Nat.mul_le_mul r15 s5]
  have s7 : 7 ≤ S := by omega
  obtain ⟨p,pp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (S/2) (by omega)
  have p2 : 2 < p := by omega
  have pl : p < S := by
    have oddp := (pp.eq_two_or_odd').resolve_left (by omega)
    obtain ⟨v,hv⟩ := oddp
    omega
  have twoP : S < 2*p := by omega
  have ps : ¬ p ∣ S := fun hd => (ne_of_gt pl) (only_multiple hd (by omega) le_rfl twoP)
  let Q := n.primeFactors.erase p
  let T := ∏ v ∈ Q,v
  have qp (v : ℕ) (hv : v ∈ Q) : v.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hv).2
  have ht : 0<T := Finset.prod_pos fun v hv => (qp v hv).pos
  have htp : T.primeFactors=Q := Nat.primeFactors_prod qp
  have Q2 : 2 ∈ Q := Finset.mem_erase.mpr ⟨by omega,prime_in 2 Nat.prime_two (by omega)⟩
  have Qsmall (d : ℕ) (ds : d≤S) (pn : ¬ p ∣ d) : d.primeFactors ⊆ Q := by
    intro v hv
    have pvd := Nat.dvd_of_mem_primeFactors hv
    refine Finset.mem_erase.mpr ⟨fun e => pn (e ▸ pvd),?_⟩
    exact prime_in v (Nat.prime_of_mem_primeFactors hv) ((Nat.le_of_mem_primeFactors hv).trans ds)
  have doubleQ (d : ℕ) (d0 : 0<d) (hd : d.primeFactors ⊆ Q) : (2*d).primeFactors ⊆ Q := by
    rw [Nat.primeFactors_mul (by decide) d0.ne',Nat.prime_two.primeFactors]
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr Q2) hd
  have q2s := doubleQ S (by omega) (Qsmall S le_rfl ps)
  let m := T*(2*S)
  have hpos : 0 < m := Nat.mul_pos ht (by omega)
  have hm : m.primeFactors=Q := by
    rw [show m=T*(2*S) from rfl,Nat.primeFactors_mul ht.ne' (by omega),htp,Finset.union_eq_left]
    exact q2s
  have rm : rad m=T := by simp [rad,hm,T]
  have rt : p*T=rad n := Finset.mul_prod_erase n.primeFactors id (prime_in p pp pl.le)
  have lt : m < n := by
    have eq : m=2*(T*S) := by dsimp [m]; ring
    rw [eq,←hs,←rt,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right p2 (Nat.mul_pos ht (by omega))
  refine ⟨m,hpos,lt,?_⟩
  rw [smooth_nondivisors hpos (S := 2*S) (by simp [rm,m]),hm]
  obtain ⟨u,upos,ule,uo,up,und⟩ := spare s7 twoP pl
  have pu : ¬p ∣ u := fun du => up (only_multiple du upos ule twoP)
  have und2 : ¬u ∣ 2*S := fun h => und (uo.coprime_two_right.dvd_of_dvd_mul_left h)
  let g (d : ℕ) := if d=p then u else 2*d
  have even_ne (v : ℕ) : u ≠ 2*v := by obtain ⟨w,e⟩ := uo; omega
  apply Finset.card_le_card_of_injOn g
  · intro d hd
    obtain ⟨intv,_,nd⟩ := Finset.mem_filter.mp hd
    obtain ⟨dpos,dle⟩ := Finset.mem_Icc.mp intv
    apply Finset.mem_filter.mpr
    by_cases de : d=p
    · simp only [g,if_pos de]
      exact ⟨Finset.mem_Icc.mpr ⟨upos,by omega⟩,Qsmall u ule pu,und2⟩
    · simp only [g,if_neg de]
      exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        doubleQ d dpos (Qsmall d dle (fun dv => de (only_multiple dv dpos dle twoP))),
        fun h => nd ((Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp h)⟩
  · intro d _ e _ h
    by_cases dp : d=p
    · by_cases ep : e=p
      · exact dp.trans ep.symm
      · exact ((even_ne e) (by simpa only [g,if_pos dp,if_neg ep] using h)).elim
    · by_cases ep : e=p
      · exact ((even_ne d) (by simpa only [g,if_neg dp,if_pos ep] using h.symm)).elim
      · have heq : 2*d=2*e := by simpa only [g,if_neg dp,if_neg ep] using h
        omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360589.main := by
  intro h1 h2 i hi
  let n := a i
  let S := n/rad n
  have hs : rad n*S=n := rad_factor n
  have hrec : IsRecord n := Nat.nth_mem_of_infinite many_records (i-1)
  have incr : StrictMono (fun j => f (Nat.nth IsRecord j)) :=
    fun _ _ hj => (Nat.nth_mem_of_infinite many_records _).2 _
      (Nat.nth_mem_of_infinite many_records _).1 (Nat.nth_strictMono many_records hj)
  have hfi : i-1 ≤ f n := incr.id_le (i-1)
  have hf : 2 ≤ f n := by omega
  have pos : 0 < n := hrec.1
  have hcount := smooth_nondivisors pos hs
  have hb : 2 ≤ (bad n.primeFactors S).card := hcount ▸ hf
  have hnp := no_prime_power (by omega : 0 < f n)
  have ns := nonsquarefree (by omega : 0 < f n)
  have n2 : 2≤n := by
    by_contra! h; have e : n=1 := by omega
    exact ns (by rw [e]; exact squarefree_one)
  have hpbound := record_prime_bound hrec hs
  have smaller : spnd n < S := by
    by_contra! he
    have all (p : ℕ) (pp : p.Prime) (hl : p≤S) : p ∣ n := by
      by_contra hp
      have hmin : spnd n ≤ p := Nat.sInf_le (show p ∈ {v : ℕ | v.Prime ∧ ¬v ∣ n} from ⟨pp,hp⟩)
      have eq : p=S := by omega
      exact hp (eq ▸ hs ▸ dvd_mul_left _ _)
    obtain ⟨m,hm,hlt,le⟩ := first_descent n S pos hs hb all
    have inc := hrec.2 m hm hlt
    omega
  have nt := (Nat.not_isPrimePow_iff_nontrivial_of_two_le n2).mp hnp
  obtain ⟨p,hp,ne⟩ := nt.exists_ne n.minFac
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have minp := Nat.minFac_le_of_dvd pp.two_le pd
  have hq : q2 n ≤ p := Nat.sInf_le (show p ∈ {v : ℕ | v.Prime ∧ v ∣ n ∧ n.minFac < v} from
    ⟨pp,pd,lt_of_le_of_ne minp ne.symm⟩)
  change InA364702 n
  refine ⟨⟨pos,ns,hnp⟩,?_,hq.trans (hpbound p hp),?_⟩
  · calc
      rad n*spnd n < rad n*S := Nat.mul_lt_mul_of_pos_left smaller (radpos n)
      _ = n := hs
  · intro dv
    have dS : rad n ∣ S := by
      have e : rad n*rad n ∣ rad n*S := by simpa only [hs,pow_two] using dv
      exact (Nat.mul_dvd_mul_iff_left (radpos n)).mp e
    have descent : ∃ m, 0 < m ∧ m < n ∧ (bad n.primeFactors S).card ≤ f m := by
      by_cases h : initialSegment n
      · exact h1 n S pos hs dS h hb
      · exact h2 n S pos hs dS h hb
    obtain ⟨m,hm,hlt,le⟩ := descent
    have inc := hrec.2 m hm hlt
    omega
end OMA.R_oeis_a360589_R1

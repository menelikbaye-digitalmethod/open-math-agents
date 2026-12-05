import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1

/-! Cyclotomic divisors of the ternary seed. The unitary balance comes from adammcarter and the parent reduction by zarnab222-dev. ChristFollower873461 observed the obstruction at 49. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1

lemma right_depth (S : Finset ℕ) (hS : ∀ r∈S, r.Prime ∧ 3<r) (k b p : ℕ) :
    (2^k*3^b*∏ r∈S,r).factorization p =
      (if p=2 then k else 0)+(if p=3 then b else 0)+(if p∈S then 1 else 0) := by
  classical
  have nz : ∀ r∈S, r≠0 := fun r hr => (hS r hr).1.ne_zero
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr nz),
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply nz,Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three]
  have sum : (∑ r∈S,r.factorization p) = if p∈S then 1 else 0 := by
    calc _ = ∑ r∈S, (if r=p then 1 else 0) := Finset.sum_congr rfl (fun r hr => by
           rw [(hS r hr).1.factorization]; simp [Finsupp.single_apply])
         _ = _ := by simp
  simp [sum,Finsupp.single_apply,eq_comm]

lemma support_from_completion {D k b : ℕ} {S : Finset ℕ}
    (hS : ∀ q∈S, q.Prime ∧ 3<q)
    (hd : D*(∏ q∈S,(q+1)) ∣ 2^k*3^b*∏ q∈S,q) :
    (∀ p∈D.primeFactors, 3<p → p∈S) ∧ (∀ q∈S, ∀ p∈(q+1).primeFactors, 3<p → p∈S) := by
  have forced {p : ℕ} (hp : p.Prime) (p3 : 3<p) (h : p∣D*∏q∈S,(q+1)) : p∈S := by
    have cop := (((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right k).mul_right
      (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right b)
    obtain ⟨q,hq,e⟩ := (hp.prime.dvd_finsetProd_iff id).mp (cop.dvd_of_dvd_mul_left (h.trans hd))
    exact ((Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp e) ▸ hq
  exact ⟨fun p hp h => forced (Nat.prime_of_mem_primeFactors hp) h ((Nat.dvd_of_mem_primeFactors hp).mul_right _),
    fun q hq p hp h => forced (Nat.prime_of_mem_primeFactors hp) h
      (((Nat.dvd_of_mem_primeFactors hp).trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)⟩

/-- Read the closure, uniqueness and ternary budget from one prime ledger. -/
lemma ledger_data {D k b : ℕ} {T : Finset ℕ} (D0 : D≠0)
    (pr : ∀r∈T, r.Prime ∧ 3<r)
    (eq : D*(∏r∈T,(r+1))=2^k*3^b*(∏r∈T,r)) :
    (∀r : ℕ, r.Prime → 3<r → r∣D → r∈T) ∧
    (∀q∈T, ∀r : ℕ, r.Prime → 3<r → r∣q+1 → r∈T) ∧
    (∀r∈T, ∀i∈T, ∀j∈T, r∣i+1 → r∣j+1 → i=j) ∧
    D.factorization 3 + (∑r∈T,(r+1).factorization 3)=b := by
  classical
  obtain ⟨root,edge⟩ := support_from_completion pr (dvd_of_eq eq)
  have E (t : ℕ) := congrArg (fun k : ℕ => k.factorization t) eq
  have ledger (t : ℕ) : D.factorization t + ∑q∈T,(q+1).factorization t =
      (if t=2 then k else 0)+(if t=3 then b else 0)+(if t∈T then 1 else 0) := by
    have e := E t
    change (D*(∏ q∈T,(q+1))).factorization t = _ at e
    rw [Nat.factorization_mul D0 (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)),
      Finsupp.add_apply,Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q)] at e
    exact e.trans (right_depth T pr _ _ _)
  refine ⟨fun r hp large hd => root r (Nat.mem_primeFactors.mpr ⟨hp,hd,D0⟩) large,
    fun q hq r hr r3 hd => edge q hq _ (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩) r3,?_,?_⟩
  · intro r hr i hi j hj di dj
    by_contra ne
    have l := ledger r
    have r3 := (pr r hr).2
    simp only [show r≠2 by omega,show r≠3 by omega,if_false,hr,if_true] at l
    have vi := (pr r hr).1.factorization_pos_of_dvd (Nat.succ_ne_zero i) di
    have vj := (pr r hr).1.factorization_pos_of_dvd (Nat.succ_ne_zero j) dj
    change 0<(i+1).factorization r at vi
    change 0<(j+1).factorization r at vj
    have hsub : ({i,j}:Finset ℕ)⊆T := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q+1).factorization r) hsub (by simp)
    rw [Finset.sum_pair ne] at h
    omega
  · have no : 3∉T := fun h => (Nat.lt_irrefl 3) (pr 3 h).2
    simpa [no] using ledger 3


lemma strict_edge {q r : ℕ} (hq : q.Prime) (q3 : 3<q) (hr : r.Prime) (r3 : 3<r)
    (dv : r∣q+1) : r<q := by
  have qo := hq.odd_of_ne_two (by omega)
  have ro := hr.odd_of_ne_two (by omega)
  obtain ⟨b,e⟩ := dv
  have hb : 2≤b := by
    by_contra! small
    have h : b=0 ∨ b=1 := by omega
    rcases h with h|h
    · simp [h] at e
    · simp [h] at e
      obtain ⟨i,hi⟩ := qo
      obtain ⟨j,hj⟩ := ro
      omega
  nlinarith


open Polynomial

lemma layer_product :
  let layer (i : ℕ) := ((cyclotomic i ℤ).eval 3).natAbs
  let indices (e : ℕ) := (2*e).divisors \ e.divisors
  ∀ {e : ℕ} (_pos : 0 < e),
    (∏i∈indices e,layer i)=3^e+1 := by
  intro layer indices e pos
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (show e∣2*e by simp) (show 2*e≠0 by omega)
  apply_fun eval (3:ℤ) at h
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at h
  rw [show 2*e=e+e by omega,pow_add] at h
  have hp : 1 < (3:ℤ)^e := one_lt_pow₀ (by decide) (by omega)
  have cancel : (∏i∈indices e,(cyclotomic i ℤ).eval 3)=(3:ℤ)^e+1 := by
    apply mul_left_cancel₀ (show (3:ℤ)^e-1≠0 by omega)
    change ((3:ℤ)^e-1)*(∏i∈(2*e).divisors \ e.divisors,(cyclotomic i ℤ).eval 3)=_
    rw [two_mul,h]; ring
  have eq : (∏i∈indices e,(cyclotomic i ℤ).eval 3)=((3^e+1:ℕ):ℤ) := by
    push_cast; exact cancel
  have res := congrArg Int.natAbsHom eq
  simpa only [map_prod,Int.natAbsHom_apply,Int.natAbs_natCast,layer] using res

lemma index_mem :
  let indices (e : ℕ) := (2*e).divisors \ e.divisors
  ∀ {d e : ℕ} (_od : Odd e) (_dv : d∣e),
    2*d∈indices e := by
  intro indices d e od dv
  have pos := od.pos
  apply Finset.mem_sdiff.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 dv,by omega⟩,?_⟩
  intro bad
  have := (dvd_mul_right 2 d).trans (Nat.mem_divisors.mp bad).1
  exact (Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr this)

lemma no_eight (e : ℕ) : ¬8∣3^e+1 := by
  have h (k : ℕ) : 3^k%8=1 ∨ 3^k%8=3 := by
    induction k with
    | zero => decide
    | succ n ih =>
      rw [pow_succ,Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide
  rcases h e with h|h <;> omega

lemma layer_dvd :
  let layer (i : ℕ) := ((cyclotomic i ℤ).eval 3).natAbs
  let _indices (e : ℕ) := (2*e).divisors \ e.divisors
  ∀ {e d : ℕ} (_od : Odd e) (_dv : d∣e) (_big : 1<d),
    4*layer (2*d) ∣ 3^e+1 := by
  intro layer indices e d od dv big
  have m := index_mem od dv
  have two : 2∈indices e := by simpa only [mul_one] using index_mem od (one_dvd e)
  have dif : 2≠2*d := by omega
  have sub : ({2,2*d}:Finset ℕ)⊆indices e :=
    Finset.insert_subset two (Finset.singleton_subset_iff.mpr m)
  have h := Finset.prod_dvd_prod_of_subset ({2,2*d}:Finset ℕ) (indices e) layer sub
  rw [Finset.prod_pair dif,layer_product od.pos] at h
  have val : layer 2=4 := by norm_num [layer,cyclotomic_two]
  simpa only [val] using h

lemma tame {e q : ℕ} (pq : q.Prime) (q2 : q≠2) (qe : q∣e) (qseed : q∣3^e+1) :
    q^2∣3^e+1 := by
  let : Fact q.Prime := ⟨pq⟩
  obtain ⟨v,rfl⟩ := qe
  have seed : q∣(3^v)^q+1 := by simpa [mul_comm q v,pow_mul] using qseed
  have cast0 := (ZMod.natCast_eq_zero_iff _ q).mpr seed
  push_cast at cast0
  rw [ZMod.pow_card] at cast0
  have div : q∣3^v+1 := (ZMod.natCast_eq_zero_iff _ q).mp (by push_cast; exact cast0)
  have nd : ¬q∣3^v := fun bad => pq.not_dvd_one ((Nat.dvd_add_iff_right bad).mpr div)
  have odd := pq.odd_of_ne_two q2
  have val := padicValNat.pow_add_pow odd div nd odd
  simp only [one_pow] at val
  rw [←Nat.factorization_def _ pq,←Nat.factorization_def _ pq,←Nat.factorization_def _ pq] at val
  have first := pq.factorization_pos_of_dvd (by positivity : 3^v+1≠0) div
  have second := pq.factorization_pos_of_dvd pq.ne_zero (dvd_refl q)
  rw [mul_comm q v,pow_mul]
  exact (pq.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)

lemma primitive_layer :
  let layer (i : ℕ) := ((cyclotomic i ℤ).eval 3).natAbs
  ∀ {e d q : ℕ} (_od : Odd e) (_dv : d∣e) (_big : 1<d)
    (_sqfree : ∀q : ℕ,q.Prime → 3<q → ¬q^2∣3^e+1)
    (_pq : q.Prime) (_factor : q∣layer (2*d)),
    3<q ∧ q∣3^e+1 ∧ orderOf (3 : ZMod q)=2*d ∧ 2*d∣q-1 := by
  intro layer e d q od dv big sqfree pq factor
  let : Fact q.Prime := ⟨pq⟩
  have block := layer_dvd od dv big
  have seed := ((dvd_mul_left (layer (2*d)) 4).trans block)
  have qseed := factor.trans seed
  have n2 : q≠2 := by
    rintro rfl
    exact no_eight _ ((Nat.mul_dvd_mul_left 4 factor).trans block)
  have n3 : q≠3 := by
    rintro rfl
    exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 3 od.pos.ne')).mpr qseed)
  have gt : 3<q := by have := pq.two_le; omega
  have nd : ¬q∣2*d := by
    intro h
    rcases pq.dvd_mul.mp h with h|h
    · exact n2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h)
    · exact sqfree q pq gt (tame pq n2 (h.trans dv) qseed)
  let : NeZero ((2*d:ℕ):ZMod q) := ⟨fun h => nd ((ZMod.natCast_eq_zero_iff _ q).mp h)⟩
  have idv : (q:ℤ)∣(cyclotomic (2*d) ℤ).eval 3 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr factor)
  have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr idv
  have root : IsRoot (cyclotomic (2*d) (ZMod q)) (3:ZMod q) := by
    rw [IsRoot.def]
    have ev := cyclotomic.eval_apply (3:ℤ) (2*d) (Int.castRingHom (ZMod q))
    simp only [Int.coe_castRingHom,Int.cast_ofNat] at ev
    exact ev.trans zz
  have ord := (Polynomial.isRoot_cyclotomic_iff.mp root).eq_orderOf.symm
  refine ⟨gt,qseed,ord,?_⟩
  rw [←ord]
  apply orderOf_dvd_of_pow_eq_one
  apply ZMod.pow_card_sub_one_eq_one
  exact fun h => n3 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast h)))

lemma seed_index {e : ℕ} (h : 7∣3^e+1) : Odd e ∧ 3∣e := by
  have cycle : 3^e % 7=3^(e%6)%7 := by
    calc
      _ = ((3^6)^(e/6)*3^(e%6))%7 := by
        rw [←pow_mul,←pow_add,Nat.div_add_mod]
      _ = _ := by rw [Nat.mul_mod,Nat.pow_mod]; norm_num
  have lt := Nat.mod_lt e (by decide : 0<6)
  have val : e%6=3 := by
    interval_cases k : e%6 <;> norm_num [k] at cycle ⊢ <;> omega
  exact ⟨⟨3*(e/6)+1,by omega⟩,⟨2*(e/6)+1,by omega⟩⟩

lemma layer_big :
  let layer (i : ℕ) := ((cyclotomic i ℤ).eval 3).natAbs
  ∀ {d : ℕ} (_h : 1<d),
    2<layer (2*d) := by
  intro layer d h
  exact Polynomial.sub_one_lt_natAbs_cyclotomic_eval (q:=3) (show 1<2*d by omega) (by decide)


lemma layer_split :
  let layer (i : ℕ) := ((cyclotomic i ℤ).eval 3).natAbs
  let indices (e : ℕ) := (2*e).divisors \ e.divisors
  let otherIndices (e : ℕ) := indices e \ {2,6}
  let highIndices (e : ℕ) := (otherIndices e).filter (fun k => 6∣k)
  let highSeed (e : ℕ) := ∏i∈highIndices e,layer i
  let lowSeed (e : ℕ) := ∏i∈otherIndices e \ highIndices e,layer i
  ∀ {e : ℕ} (_od : Odd e) (_three : 3∣e),
    3^e+1=28*highSeed e*lowSeed e := by
  intro layer indices otherIndices highIndices highSeed lowSeed e od three
  classical
  have m2 : 2∈indices e := by simpa only [mul_one] using index_mem od (one_dvd e)
  have m6 : 6∈indices e := index_mem od three
  have sub : ({2,6}:Finset ℕ)⊆indices e := Finset.insert_subset m2 (Finset.singleton_subset_iff.mpr m6)
  have eq := Finset.prod_sdiff (f:=layer) sub
  rw [layer_product od.pos,Finset.prod_pair (by decide)] at eq
  have v2 : layer 2=4 := by norm_num [layer,cyclotomic_two]
  have v6 : layer 6=7 := by norm_num [layer,Polynomial.cyclotomic_six]
  rw [v2,v6] at eq
  have split := Finset.prod_sdiff (f:=layer) (Finset.filter_subset (fun k : ℕ => 6∣k) (otherIndices e))
  change lowSeed e*highSeed e=_ at split
  change (_ : ℕ)*(4*7)=3^e+1 at eq
  rw [←eq]
  change (∏i∈otherIndices e,layer i)*(4*7)=_
  rw [←split]; ring

lemma signed_indices :
  let layer (i : ℕ) := ((cyclotomic i ℤ).eval 3).natAbs
  let indices (e : ℕ) := (2*e).divisors \ e.divisors
  let otherIndices (e : ℕ) := indices e \ {2,6}
  let highIndices (e : ℕ) := (otherIndices e).filter (fun k => 6∣k)
  let highSeed (e : ℕ) := ∏i∈highIndices e,layer i
  let lowSeed (e : ℕ) := ∏i∈otherIndices e \ highIndices e,layer i
  ∀ {e : ℕ} (_od : Odd e) (_sqfree : ∀q : ℕ,q.Prime → 3<q → ¬q^2∣3^e+1),
    (∀d : ℕ,d∣e → 1<d → d≠3 → ∃q : ℕ,q.Prime ∧ 3<q ∧ orderOf (3:ZMod q)=2*d ∧
      2*d∣q-1 ∧ (if 3∣d then q∣highSeed e else q∣lowSeed e)) ∧
    (∀q : ℕ,q.Prime → q∣highSeed e → 6∣q-1) := by
  intro layer indices otherIndices highIndices highSeed lowSeed e od sqfree
  classical
  constructor
  · intro d dv big n3
    let q := (layer (2*d)).minFac
    have pq := Nat.minFac_prime (show layer (2*d)≠1 by have h : 2<layer (2*d) := layer_big big; omega)
    have df := Nat.minFac_dvd (layer (2*d))
    obtain ⟨gt,_,ord,dm⟩ := primitive_layer od dv big sqfree pq df
    refine ⟨q,pq,gt,ord,dm,?_⟩
    have other : 2*d∈otherIndices e := Finset.mem_sdiff.mpr ⟨index_mem od dv,by simp; omega⟩
    by_cases h : 3∣d
    · rw [if_pos h]
      exact df.trans (Finset.dvd_prod_of_mem layer (Finset.mem_filter.mpr ⟨other,by omega⟩))
    · rw [if_neg h]
      exact df.trans (Finset.dvd_prod_of_mem layer (Finset.mem_sdiff.mpr ⟨other,fun b => h (by
        have := (Finset.mem_filter.mp b).2; omega)⟩))
  · intro q pq dv
    obtain ⟨k,hk,fac⟩ := (pq.prime.dvd_finsetProd_iff layer).mp dv
    obtain ⟨ho,six⟩ := Finset.mem_filter.mp hk
    obtain ⟨v,rfl⟩ := six
    have div := (Nat.mem_divisors.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ho).1).1).1
    have big : 1<3*v := by
      have := Nat.pos_of_dvd_of_pos div (show 0<2*e by have := od.pos; omega)
      omega
    have dv' : 3*v∣e := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      simpa only [←Nat.mul_assoc] using div
    have fc : q∣layer (2*(3*v)) := by simpa only [←Nat.mul_assoc] using fac
    obtain ⟨_,_,_,m⟩ := primitive_layer od dv' big sqfree pq fc
    exact (show 6∣2*(3*v) by exact ⟨v,by ring⟩).trans m

lemma original {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (d5 : 5∣n) (d7 : 7∣n)
    (off : ∀p : ℕ,p.Prime → p∣n → 3<p → ¬7∣p+1) :
    ∃ T : Finset ℕ, (∀r∈T,r.Prime ∧ 3 < r ∧ ¬7∣r+1) ∧ 5∈T ∧ 7∈T ∧
      (2^n.factorization 2+1)*(1+3^n.factorization 3)*(∏r∈T,(r+1))=
        2^(n.factorization 2+1)*3^n.factorization 3*(∏r∈T,r) := by
  classical
  let T := (n.primeFactors.erase 2).filter (fun p => ¬p∈({3}:Finset ℕ))
  have nz := hn.2.ne'
  have d := (dvd_pow_self 3 two_ne_zero).trans ((rep 3).mpr rfl).2.2
  have simple (p : ℕ) (mem : p∈n.primeFactors) (h2 : p≠2) (h3 : p≠3) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors mem
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors mem)
    have cap : ¬2 ≤ n.factorization p := fun h => h3 ((rep p).mp ⟨pp,h2,(pp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge cap)) pos
  obtain ⟨pr,eq⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,nz⟩) (by decide) simple
  have into (p : ℕ) (hp : p.Prime) (d : p∣n) (gt : 3 < p) : p∈T :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨hp,d,nz⟩⟩,by simpa only [Finset.mem_singleton] using (show p≠3 by omega)⟩
  refine ⟨T,?_,into 5 (by decide) d5 (by decide),into 7 (by decide) d7 (by decide),eq⟩
  intro p mem
  obtain ⟨hp,ne⟩ := pr p mem
  have h3 : p≠3 := by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp mem).2
  have gt : 3<p := by have := hp.two_le; omega
  exact ⟨hp,gt,off p hp (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp mem).1).2) gt⟩

lemma no_square {a e : ℕ} {T : Finset ℕ} (pr : ∀r∈T,r.Prime ∧ 3<r)
    (eq : (2^a+1)*(1+3^e)*(∏r∈T,(r+1))=2^(a+1)*3^e*(∏r∈T,r))
    (q : ℕ) (qp : q.Prime) (gt : 3<q) : ¬q^2∣3^e+1 := by
  intro dv
  rw [add_comm] at dv
  have tot := (dv.mul_left (2^a+1)).mul_right (∏r∈T,(r+1))
  rw [eq] at tot
  have nz : 2^(a+1)*3^e*(∏r∈T,r)≠0 := Nat.mul_ne_zero (by positivity)
    (Finset.prod_ne_zero_iff.mpr (fun r hr => (pr r hr).1.ne_zero))
  have val := (qp.pow_dvd_iff_le_factorization nz).mp tot
  rw [right_depth T pr] at val
  simp only [show q≠2 by omega,show q≠3 by omega,if_false,zero_add] at val
  split at val <;> omega

lemma normalize {a e F G : ℕ} {T : Finset ℕ} (ha : 4≤a) (seven : 7∈T)
    (fac : 3^e+1=28*F*G)
    (eq : (2^a+1)*(1+3^e)*(∏r∈T,(r+1))=2^(a+1)*3^e*(∏r∈T,r)) :
    F*((2^a+1)*G)*(∏r∈T.erase 7,(r+1))=2^(a-4)*3^e*(∏r∈T.erase 7,r) := by
  have t : (2:ℕ)^(a+1)=2^(a-4)*32 := by
    rw [show a+1=a-4+5 by omega,pow_add]; norm_num
  rw [←Finset.mul_prod_erase T (fun r : ℕ => r+1) seven,←Finset.mul_prod_erase T (fun r : ℕ => r) seven,
    show 1+3^e=28*F*G by omega,t] at eq
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<224)
  linear_combination eq

lemma sector_price {a e F G : ℕ} {S U : Finset ℕ}
    (ha : 4≤a) (fac : 3^e+1=28*F*G) (sub : U⊆S)
    (eq : F*((2^a+1)*G)*(∏r∈S,(r+1))=2^(a-4)*3^e*(∏r∈S,r)) :
    4*(∏r∈U,(r+1)) < 7*(∏r∈U,r) := by
  have t : (2:ℕ)^a=2^(a-4)*16 := by
    conv_lhs => rw [show a=(a-4)+4 by omega,pow_add]
    norm_num
  have high : 4*(2^(a-4)*3^e)<7*(F*((2^a+1)*G)) := by
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (3^e)) (show 0<(2:ℕ)^a by positivity)
    change 2^a*3^e<2^a*(3^e+1) at h
    rw [fac,t] at h
    rw [t]
    nlinarith only [h,Nat.zero_le (F*G)]
  have sp := Finset.prod_pos (s:=S) (f:=fun r : ℕ => r+1) (fun r _ => Nat.succ_pos r)
  have total : 4*(∏r∈S,(r+1))<7*(∏r∈S,r) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(a-4)*3^e)
    calc
      _ = (4*(2^(a-4)*3^e))*(∏r∈S,(r+1)) := by ring
      _ < (7*(F*((2^a+1)*G)))*(∏r∈S,(r+1)) := Nat.mul_lt_mul_of_pos_right high sp
      _ = _ := by rw [mul_assoc,eq]; ring
  rw [←Finset.prod_sdiff sub (f:=fun r => r+1),←Finset.prod_sdiff sub (f:=fun r : ℕ => r)] at total
  have cmp := Finset.prod_le_prod' (s:=S \ U) (f:=id) (g:=fun r : ℕ => r+1) (fun r _ => Nat.le_succ r)
  have low := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (∏r∈U,(r+1)) cmp)
  apply Nat.lt_of_mul_lt_mul_left (a:=∏r∈S \ U,r)
  simpa only [id_eq,mul_left_comm,mul_comm,mul_assoc] using low.trans_lt total

lemma odd_seed_dvd {e k : ℕ} (od : Odd e) (dv : k∣e) : 3^k+1∣3^e+1 := by
  obtain ⟨v,rfl⟩ := dv
  have vo : Odd v := (Nat.odd_mul.mp od).2
  simpa only [pow_mul,one_pow] using vo.nat_add_dvd_pow_add_pow (x:=3^k) (y:=1)

lemma exponents {a e : ℕ} {T : Finset ℕ} (od : Odd e) (three : 3∣e) (sev : 7∣3^e+1)
    (pr : ∀r∈T,r.Prime ∧ 3<r)
    (eq : (2^a+1)*(1+3^e)*(∏r∈T,(r+1))=2^(a+1)*3^e*(∏r∈T,r)) :
    ∃s : ℕ,e=3*s ∧ Odd s ∧ ¬3∣s ∧ ¬5∣s ∧ ¬7∣s := by
  obtain ⟨s,rfl⟩ := three
  let e := 3*s
  let D := (2^a+1)*(1+3^e)
  obtain ⟨root,_,_,_⟩ := ledger_data (D:=D) (by dsimp [D]; positivity) pr eq
  have inc (u : ℕ) (h : u∣3^e+1) : u∣D := by
    rw [add_comm] at h; exact h.mul_left _
  have exclude (k p q : ℕ) (pp : p.Prime) (qp : q.Prime) (p3 : 3<p) (q3 : 3<q)
      (pd : p∣3^k+1) (qd : q∣3^k+1) (cross : p∣q+1) : ¬k∣e := by
    intro dv
    have ds := odd_seed_dvd od dv
    have qm := root _ qp q3 (inc q (qd.trans ds))
    have sqd := Nat.mul_dvd_mul (inc p (pd.trans ds))
      (cross.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) qm))
    change p*p∣(2^a+1)*(1+3^e)*_ at sqd
    rw [eq,←sq] at sqd
    have val := (pp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by positivity)
      (Finset.prod_ne_zero_iff.mpr (fun r hr => (pr r hr).1.ne_zero)))).mp sqd
    rw [right_depth T pr] at val
    simp only [show p≠2 by omega,show p≠3 by omega,if_false,zero_add] at val
    split at val <;> omega
  have nine := exclude 9 19 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have fifteen := exclude 15 31 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n7 : ¬7∣e := fun h => no_square pr eq 7 (by decide) (by decide) (tame (by decide : Nat.Prime 7) (by decide) h sev)
  dsimp [e] at nine fifteen n7
  exact ⟨s,rfl,(Nat.odd_mul.mp od).2,by omega,by omega,by omega⟩

lemma explicit_seeds :
  let layer (i : ℕ) := ((cyclotomic i ℤ).eval 3).natAbs
  let indices (e : ℕ) := (2*e).divisors \ e.divisors
  let otherIndices (e : ℕ) := indices e \ {2,6}
  let highIndices (e : ℕ) := (otherIndices e).filter (fun k => 6∣k)
  let highSeed (e : ℕ) := ∏i∈highIndices e,layer i
  let lowSeed (e : ℕ) := ∏i∈otherIndices e \ highIndices e,layer i
  ∀ {s : ℕ} (_od : Odd s) (_n3 : ¬3∣s),
    4*lowSeed (3*s)=3^s+1 ∧ 7*highSeed (3*s)+3^s=3^(2*s)+1 := by
  intro layer indices otherIndices highIndices highSeed lowSeed s od n3
  classical
  have od3 : Odd (3*s) := (by decide : Odd 3).mul od
  have sets : otherIndices (3*s) \ highIndices (3*s) = indices s \ {2} := by
    ext k
    have hpos := od.pos
    constructor
    · intro h
      obtain ⟨oth,out⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ind,exc⟩ := Finset.mem_sdiff.mp oth
      obtain ⟨all,notD⟩ := Finset.mem_sdiff.mp ind
      have dk := (Nat.mem_divisors.mp all).1
      have non : ¬k∣3*s := fun dv => notD (Nat.mem_divisors.mpr ⟨dv,by omega⟩)
      have no6 : ¬6∣k := fun h => out (Finset.mem_filter.mpr ⟨oth,h⟩)
      have even : 2∣k := by
        by_contra bad
        have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr bad).symm
        exact non (cop.dvd_of_dvd_mul_left dk)
      have no3 : ¬3∣k := by omega
      have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr no3).symm
      have smaller : k∣2*s := cop.dvd_of_dvd_mul_left (show k∣3*(2*s) by simpa only [mul_left_comm] using dk)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨smaller,by omega⟩,
        fun h => non ((Nat.mem_divisors.mp h).1.mul_left 3)⟩,by simpa using (show k≠2 by intro h; apply exc; simp [h])⟩
    · intro h
      obtain ⟨ind,exc⟩ := Finset.mem_sdiff.mp h
      obtain ⟨all,notD⟩ := Finset.mem_sdiff.mp ind
      have dk := (Nat.mem_divisors.mp all).1
      have no3 : ¬3∣k := fun h => n3 ((Nat.prime_three.dvd_mul.mp (h.trans dk)).resolve_left (by decide))
      have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr no3).symm
      have other : k∈otherIndices (3*s) := by
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨?_,by omega⟩,?_⟩,?_⟩
        · have z := dk.mul_left 3
          simpa only [mul_left_comm] using z
        · intro b
          exact notD (Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_left (Nat.mem_divisors.mp b).1,by omega⟩)
        · simp only [Finset.mem_insert,Finset.mem_singleton] at exc ⊢
          omega
      exact Finset.mem_sdiff.mpr ⟨other,fun h => no3 ((by decide : 3∣6).trans (Finset.mem_filter.mp h).2)⟩
  have two : 2∈indices s := by simpa only [mul_one] using index_mem od (one_dvd s)
  have prod := Finset.prod_sdiff (f:=layer) (Finset.singleton_subset_iff.mpr two)
  rw [Finset.prod_singleton,layer_product od.pos] at prod
  have four : layer 2=4 := by norm_num [layer,cyclotomic_two]
  rw [four] at prod
  have lo : 4*lowSeed (3*s)=3^s+1 := by
    change 4*(∏i∈otherIndices (3*s) \ highIndices (3*s),layer i)=_
    rw [sets,mul_comm]; exact prod
  have all := layer_split od3 (dvd_mul_right 3 s)
  change 3^(3*s)+1=28*highSeed (3*s)*lowSeed (3*s) at all
  rw [show (3:ℕ)^(3*s)=3^s*3^s*3^s by rw [show 3*s=s+s+s by omega,pow_add,pow_add]] at all
  refine ⟨lo,?_⟩
  rw [show 2*s=s+s by omega,pow_add]
  apply Nat.eq_of_mul_eq_mul_left (show 0<3^s+1 by positivity)
  calc
    _ = 7*highSeed (3*s)*(4*lowSeed (3*s))+(3^s+1)*3^s := by rw [lo]; ring
    _ = _ := by nlinarith only [all]

lemma two_classes :
  let layer (i : ℕ) := ((cyclotomic i ℤ).eval 3).natAbs
  let indices (e : ℕ) := (2*e).divisors \ e.divisors
  let otherIndices (e : ℕ) := indices e \ {2,6}
  let highIndices (e : ℕ) := (otherIndices e).filter (fun k => 6∣k)
  let highSeed (e : ℕ) := ∏i∈highIndices e,layer i
  let lowSeed (e : ℕ) := ∏i∈otherIndices e \ highIndices e,layer i
  ∀ {s : ℕ} (_big : 1<s) (_s3 : ¬3∣s) (_od : Odd (3*s))
    (_sqfree : ∀q : ℕ,q.Prime → 3<q → ¬q^2∣3^(3*s)+1),
    (∀v : ℕ,v∣s → 1<v → ∃p q : ℕ,p.Prime ∧ q.Prime ∧ 3<p ∧ 3<q ∧
      p∣lowSeed (3*s) ∧ q∣highSeed (3*s) ∧ orderOf (3:ZMod p)=2*v ∧
      orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1) ∧
    s.divisors.card≤(highSeed (3*s)).primeFactors.card+1 := by
  intro layer indices otherIndices highIndices highSeed lowSeed s big s3 od sqfree
  classical
  have res := (signed_indices od sqfree).1
  have both (v : ℕ) (dv : v∣s) (b : 1<v) : ∃p q : ℕ,p.Prime ∧ q.Prime ∧ 3<p ∧ 3<q ∧
      p∣lowSeed (3*s) ∧ q∣highSeed (3*s) ∧ orderOf (3:ZMod p)=2*v ∧
      orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1 := by
    have v3 : ¬3∣v := fun h => s3 (h.trans dv)
    obtain ⟨p,pp,pg,po,pd,pl⟩ := res v (dv.mul_left 3) b (by rintro rfl; exact v3 (dvd_refl 3))
    obtain ⟨q,qp,qg,qo,qd,qh⟩ := res (3*v) (Nat.mul_dvd_mul_left 3 dv) (by omega) (by omega)
    rw [if_neg v3] at pl
    rw [if_pos (dvd_mul_right 3 v)] at qh
    rw [←Nat.mul_assoc] at qo qd
    exact ⟨p,q,pp,qp,pg,qg,pl,qh,po,qo,pd,qd⟩
  refine ⟨both,?_⟩
  let I := s.divisors.erase 1
  have hpos : 0<highSeed (3*s) := by
    have eq : 3^(3*s)+1=28*highSeed (3*s)*lowSeed (3*s) := layer_split od (dvd_mul_right 3 s)
    by_contra! bad
    have h : highSeed (3*s)=0 := by omega
    simp [h] at eq
  have take (v : I) : ∃q∈(highSeed (3*s)).primeFactors, orderOf (3:ZMod q)=6*(v:ℕ) := by
    obtain ⟨notOne,mem⟩ := Finset.mem_erase.mp v.property
    obtain ⟨p,q,_,qp,_,_,_,qh,_,qo,_,_⟩ := both v (Nat.mem_divisors.mp mem).1
      (by have := Nat.pos_of_mem_divisors mem; omega)
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,qh,hpos.ne'⟩,qo⟩
  let f (v : I) : ↥(highSeed (3*s)).primeFactors := ⟨(take v).choose,(take v).choose_spec.1⟩
  have c : I.card≤(highSeed (3*s)).primeFactors.card := by
    apply Finset.card_le_card_of_injective (f:=f)
    intro u v same
    have hu : orderOf (3:ZMod (f u).val)=6*(u:ℕ) := (take u).choose_spec.2
    have hv : orderOf (3:ZMod (f v).val)=6*(v:ℕ) := (take v).choose_spec.2
    rw [same,hv] at hu
    apply Subtype.ext; omega
  have z := Finset.card_erase_add_one (Nat.one_mem_divisors.mpr (by omega : s≠0))
  change I.card+1=s.divisors.card at z
  omega

lemma windows {s F i j : ℕ} {U S : Finset ℕ}
    (non : U.Nonempty) (sub : U⊆S) (pr : ∀r∈U,0<r) (pos : 0<F)
    (eq : F*(∏r∈U,(r+1))=2^i*3^j*(∏r∈U,r))
    (fac : 7*F+3^s=3^(2*s)+1)
    (price : ∀K⊆S,4*(∏r∈K,(r+1))<7*(∏r∈K,r)) (five : 5∈S) :
    F<2^i*3^j ∧ 4*(2^i*3^j)<7*F ∧ j+2≤2*s ∧
    (5∉U → 24*(2^i*3^j)<35*F) := by
  classical
  have up := price U sub
  have lt := Finset.prod_lt_prod_of_nonempty pr (fun r _ => Nat.lt_succ_self r) non
  have low : F<2^i*3^j := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏r∈U,r)
    rw [←eq]
    exact Nat.mul_lt_mul_of_pos_left lt pos
  have cut (x y : ℕ) (h : x*(∏r∈U,(r+1))<y*(∏r∈U,r)) : x*(2^i*3^j)<y*F := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏r∈U,r)
    calc
      _ = F*(x*(∏r∈U,(r+1))) := by rw [mul_assoc,←eq]; ring
      _ < F*(y*(∏r∈U,r)) := Nat.mul_lt_mul_of_pos_left h pos
      _ = _ := by ring
  have high := cut 4 7 up
  refine ⟨low,high,?_,?_⟩
  · by_contra! bad
    have pow := Nat.pow_le_pow_right (n:=3) (by decide) (show 2*s≤j+1 by omega)
    rw [pow_succ] at pow
    have bi : 1≤(2:ℕ)^i := Nat.one_le_pow i 2 (by decide)
    have z := Nat.mul_le_mul_right (3^j) bi
    have p : 0<(3:ℕ)^s := by positivity
    omega
  · intro off
    have z := price (insert 5 U) (Finset.insert_subset five sub)
    rw [Finset.prod_insert off,Finset.prod_insert off] at z
    exact cut 24 35 (by simpa only [←Nat.mul_assoc] using z)

lemma binary_bill {F i j : ℕ} {U : Finset ℕ} (non : U.Nonempty)
    (pr : ∀r∈U,r.Prime ∧ 3<r) (low : F<2^i*3^j) (up : 4*(2^i*3^j)<7*F)
    (eq : F*(∏r∈U,(r+1))=2^i*3^j*(∏r∈U,r)) :
    i=(F/3^j).log2+1 := by
  obtain ⟨r,rm⟩ := non
  have ro := (pr r rm).1.odd_of_ne_two (by have := (pr r rm).2; omega)
  have de : 2∣r+1 := even_iff_two_dvd.mp ro.add_one
  have all := (de.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) rm)).mul_left F
  rw [eq] at all
  cases i with
  | zero =>
    simp only [pow_zero,one_mul] at all
    rcases Nat.prime_two.dvd_mul.mp all with p|p
    · exact (False.elim ((by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow p)))
    · obtain ⟨q,hm,dq⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp p
      have hq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr q hm).1).mp dq
      have := (pr q hm).2; omega
  | succ k =>
    rw [pow_succ] at up
    have base : 2^k*3^j≤F := by nlinarith only [up]
    have dp : 0<(3:ℕ)^j := by positivity
    have bound := (Nat.le_div_iff_mul_le dp).mpr base
    have cap := (Nat.div_lt_iff_lt_mul dp).mpr low
    have pos : 0<(2:ℕ)^k := by positivity
    rw [(Nat.log2_eq_iff (by omega)).mpr ⟨bound,cap⟩]

/-- A divisor of a seed inherits a whole subproduct, with no increase in either budget. -/
lemma split_seed (T : Finset ℕ) (pr : ∀r∈T,r.Prime ∧ 3 < r) (D K k b : ℕ)
    (eq : D*K*(∏r∈T,(r+1))=2^k*3^b*(∏r∈T,r)) :
    ∃ U⊆T, ∃ a ≤ k, ∃ j ≤ b, D*(∏r∈U,(r+1))=2^a*3^j*(∏r∈U,r) := by
  classical
  induction T using Finset.strongInductionOn generalizing D K with
  | _ T ih =>
    by_cases empty : T=∅
    · subst T
      simp only [Finset.prod_empty,mul_one] at eq
      have dv : D∣2^k*3^b := ⟨K,eq.symm⟩
      obtain ⟨x,y,dx,dy,form⟩ := exists_dvd_and_dvd_of_dvd_mul dv
      obtain ⟨i,ik,hx⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dx
      obtain ⟨j,jb,hy⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dy
      exact ⟨∅,by simp,i,ik,j,jb,by simpa [hx,hy] using form⟩
    have ne := Finset.nonempty_iff_ne_empty.mpr empty
    let p := T.max' ne
    have hp : p∈T := T.max'_mem ne
    have pp := (pr p hp).1
    have large := (pr p hp).2
    have d : p∣D*K*(∏r∈T,(r+1)) := by
      rw [eq]; exact (Finset.dvd_prod_of_mem id hp).mul_left _
    have notSupply : ¬p∣∏r∈T,(r+1) := by
      intro dvd
      obtain ⟨r,hr,dr⟩ := (pp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp dvd
      have mx : r ≤ p := T.le_max' r hr
      have gr := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pp (by omega) (pr r hr).1
        (by have := (pr r hr).2; omega) dr
      omega
    let S := T.erase p
    have smaller : S⊂T := Finset.erase_ssubset hp
    have ps (r : ℕ) (hr : r∈S) := pr r (Finset.mem_erase.mp hr).2
    have succs : (∏r∈T,(r+1))=(p+1)*(∏r∈S,(r+1)) := (Finset.mul_prod_erase _ _ hp).symm
    have vals : (∏r∈T,r)=p*(∏r∈S,r) := (Finset.mul_prod_erase T id hp).symm
    rw [succs,vals] at eq
    rcases pp.dvd_mul.mp ((pp.dvd_mul.mp d).resolve_right notSupply) with dp|kp
    · obtain ⟨z,hz⟩ := dp
      have e : (z*(p+1))*K*(∏r∈S,(r+1))=2^k*3^b*(∏r∈S,r) := by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        rw [hz] at eq; linear_combination eq
      obtain ⟨U,sub,a,ha,j,hj,bal⟩ := ih S smaller ps _ _ e
      have minus : p∉U := fun h => Finset.notMem_erase _ _ (sub h)
      refine ⟨insert p U,Finset.insert_subset hp (sub.trans (Finset.erase_subset _ _)),a,ha,j,hj,?_⟩
      rw [Finset.prod_insert minus,Finset.prod_insert minus,hz]
      linear_combination p*bal
    · obtain ⟨z,hz⟩ := kp
      have e : D*(z*(p+1))*(∏r∈S,(r+1))=2^k*3^b*(∏r∈S,r) := by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        rw [hz] at eq; linear_combination eq
      obtain ⟨U,sub,a,ha,j,hj,bal⟩ := ih S smaller ps _ _ e
      exact ⟨U,sub.trans (Finset.erase_subset _ _),a,ha,j,hj,bal⟩

/-- The complementary seed inherits exactly the unused exponents. -/
lemma complementary {D K a b k h : ℕ} {U T : Finset ℕ} (sub : U⊆T)
    (pr : ∀r∈T, 0 < r) (ak : a≤k) (bh : b≤h)
    (sm : D*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r))
    (eq : D*K*(∏r∈T,(r+1))=2^k*3^h*(∏r∈T,r)) :
    K*(∏r∈T \ U,(r+1))=2^(k-a)*3^(h-b)*(∏r∈T \ U,r) := by
  classical
  have two : 2^k=2^a*2^(k-a) := by rw [←pow_add]; congr 1; omega
  have tri : 3^h=3^b*3^(h-b) := by rw [←pow_add]; congr 1; omega
  rw [←Finset.prod_sdiff sub (f:=fun r => r+1),←Finset.prod_sdiff sub (f:=fun r : ℕ => r),two,tri] at eq
  have pos : 0 < 2^a*3^b*(∏r∈U,r) := Nat.mul_pos (by positivity) (Finset.prod_pos (fun r hr => pr r (sub hr)))
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = D*K*((∏r∈T \ U,(r+1))*(∏r∈U,(r+1))) := by rw [←sm]; ring
    _ = _ := eq.trans (by ring)



lemma root_count :
  let ends (U : Finset ℕ) := U.filter (fun p => ∀q∈U,¬q∣p+1)
  ∀ {D i j : ℕ} {U : Finset ℕ} (_pos : 0<D)
    (_pr : ∀r∈U,r.Prime ∧ 3<r) (_rough : ∀r : ℕ,r.Prime → r∣D → 3<r)
    (_eq : D*(∏r∈U,(r+1))=2^i*3^j*(∏r∈U,r)),
    D.primeFactors.card ≤ (ends U).card := by
  intro ends D i j U pos pr rough eq
  classical
  obtain ⟨root,edge,unique,_⟩ := ledger_data pos.ne' pr eq
  have sub : D.primeFactors⊆U := by
    intro q h
    obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp h
    exact root q qp (rough q qp dv) dv
  have fresh (q r : ℕ) (hq : q∈D.primeFactors) (hr : r∈U) : ¬q∣r+1 := by
    intro bad
    obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have gt := rough q qp dv
    have sqd := Nat.mul_dvd_mul dv (bad.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr))
    rw [eq,←sq] at sqd
    have val := (qp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by positivity)
      (Finset.prod_ne_zero_iff.mpr (fun r hr => (pr r hr).1.ne_zero)))).mp sqd
    rw [right_depth U pr] at val
    simp only [show q≠2 by omega,show q≠3 by omega,if_false,sub hq,if_true] at val
    omega
  let N := U \ ends U
  have pick (r : ℕ) (hr : r∈N) : ∃q∈U \ D.primeFactors,q∣r+1 := by
    obtain ⟨ru,no⟩ := Finset.mem_sdiff.mp hr
    have h : ¬∀q∈U,¬q∣r+1 := fun k => no (Finset.mem_filter.mpr ⟨ru,k⟩)
    push Not at h
    obtain ⟨q,qu,dv⟩ := h
    exact ⟨q,Finset.mem_sdiff.mpr ⟨qu,fun hq => fresh q r hq ru dv⟩,dv⟩
  let f (x : N) : ↥(U \ D.primeFactors) := ⟨(pick x x.property).choose,(pick x x.property).choose_spec.1⟩
  have count : N.card≤(U \ D.primeFactors).card := by
    apply Finset.card_le_card_of_injective (f:=f)
    intro r s he
    have hh : (f r).val=(f s).val := congrArg Subtype.val he
    have ds : (f s).val∣(s:ℕ)+1 := (pick s s.property).choose_spec.2
    rw [←hh] at ds
    apply Subtype.ext
    exact unique _ (Finset.mem_sdiff.mp (f r).property).1 r (Finset.mem_sdiff.mp r.property).1 s
      (Finset.mem_sdiff.mp s.property).1 (pick r r.property).choose_spec.2 ds
  have es : ends U⊆U := Finset.filter_subset _ _
  change (U \ ends U).card≤_ at count
  rw [Finset.card_sdiff_of_subset es,Finset.card_sdiff_of_subset sub] at count
  have := Finset.card_le_card sub
  omega

lemma separated_sums (S : Finset ℕ) : S.card*(S.card-1) ≤ 2*∑v∈S,v := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let m := S.max' h
      have mem : m∈S := S.max'_mem h
      let T := S.erase m
      have sub : T⊆Finset.range m := by
        intro z hz
        obtain ⟨ne,sm⟩ := Finset.mem_erase.mp hz
        have le := S.le_max' z sm
        exact Finset.mem_range.mpr (lt_of_le_of_ne le ne)
      have card := Finset.card_le_card sub
      rw [Finset.card_range] at card
      have c : S.card=T.card+1 := (Finset.card_erase_add_one mem).symm
      have step := ih T (Finset.erase_ssubset mem)
      have sum : (∑v∈S,v)=m+∑v∈T,v := (Finset.add_sum_erase S (fun v : ℕ => v) mem).symm
      rw [c,sum]
      cases t : T.card with
      | zero => simp
      | succ k =>
        rw [t] at step card
        simp only [Nat.succ_sub_one] at step ⊢
        nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma mixed_edge {D i j : ℕ} {U : Finset ℕ} (paid : 0<j)
    (pr : ∀r∈U,r.Prime ∧ 3<r) (clean : ¬3∣D)
    (high : ∀q : ℕ,q.Prime → q∣D → 6∣q-1)
    (eq : D*(∏r∈U,(r+1))=2^i*3^j*(∏r∈U,r)) :
    ∃z∈U, ∃y∈U, ∃b : ℕ, z%6=5 ∧ y%6=1 ∧ b%6=4 ∧ y+1=b*z := by
  classical
  let P := U.filter (fun z => 3∣z+1)
  have someP : P.Nonempty := by
    have dj : 3∣D*(∏r∈U,(r+1)) := by rw [eq]; exact ((dvd_pow_self 3 paid.ne').mul_left _).mul_right _
    obtain ⟨z,mem,dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp
      ((Nat.prime_three.dvd_mul.mp dj).resolve_left clean)
    exact ⟨z,Finset.mem_filter.mpr ⟨mem,dv⟩⟩
  let z := P.max' someP
  obtain ⟨zu,d3⟩ := Finset.mem_filter.mp (P.max'_mem someP)
  obtain ⟨zp,zgt⟩ := pr z zu
  have zo := zp.odd_of_ne_two (by omega)
  have z5 : z%6=5 := by obtain ⟨k,h⟩ := zo; omega
  have nz : ¬z∣D := fun h => by have := high z zp h; omega
  have dz : z∣D*(∏r∈U,(r+1)) := by rw [eq]; exact (Finset.dvd_prod_of_mem (fun r : ℕ => r) zu).mul_left _
  obtain ⟨y,yu,dy⟩ := (zp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp ((zp.dvd_mul.mp dz).resolve_left nz)
  obtain ⟨yp,ygt⟩ := pr y yu
  have lt := strict_edge yp ygt zp zgt dy
  have n3 : ¬3∣y+1 := fun h => (not_le_of_gt lt) (P.le_max' y (Finset.mem_filter.mpr ⟨yu,h⟩))
  have y3 : ¬3∣y := fun h => (by omega : 3≠y) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three yp).mp h)
  have yo := Nat.odd_iff.mp (yp.odd_of_ne_two (by omega))
  have y1 : y%6=1 := by
    have lt := Nat.mod_lt y (by decide : 0<6)
    interval_cases h : y%6 <;> omega
  obtain ⟨b,hb⟩ := dy
  refine ⟨z,zu,y,yu,b,z5,y1,?_,by simpa only [mul_comm] using hb⟩
  have h := congrArg (fun n : ℕ => n%6) hb
  change (y+1)%6=(z*b)%6 at h
  rw [Nat.mul_mod,z5] at h
  omega

lemma leaf_trade :
  let _ends (U : Finset ℕ) := U.filter (fun p => ∀q∈U,¬q∣p+1)
  ∀ {D i j : ℕ} {U : Finset ℕ} (_pos : 0<D)
    (_pr : ∀r∈U,r.Prime ∧ 3<r) (_off : 7∉U) (_rough : ∀r : ℕ,r.Prime → r∣D → 3<r)
    (_eq : D*(∏r∈U,(r+1))=2^i*3^j*(∏r∈U,r)),
    ∃ H : Finset ℕ, (∀ h ∈ H, h.Prime ∧ 5 ≤ h ∧ 2^h-1 ∈ U) ∧
      D.primeFactors.card ≤ H.card + j ∧ H.card * (H.card + 4) ≤ i := by
  intro ends D i j U pos pr off rough eq
  classical
  let L := ends U
  let C := L.filter (fun r => ¬3∣r+1)
  let h (r : ℕ) := (r+1).factorization 2
  have lsub : L⊆U := Finset.filter_subset _ _
  have sub : C⊆L := Finset.filter_subset _ _
  obtain ⟨_,edge,_,v3⟩ := ledger_data pos.ne' pr eq
  have good (r : ℕ) (mem : r∈C) : 2^h r=r+1 ∧ (h r).Prime ∧ 5≤h r := by
    obtain ⟨rl,n3⟩ := Finset.mem_filter.mp mem
    obtain ⟨rp,gt⟩ := pr r (lsub rl)
    let z := ordCompl[2] (r+1)
    have nz : r+1≠0 := by omega
    have one : z=1 := by
      by_contra bad
      have pp := Nat.minFac_prime bad
      have dv := (Nat.minFac_dvd z).trans (Nat.ordCompl_dvd (r+1) 2)
      have n2 : z.minFac≠2 := fun e => (show ¬2∣z from Nat.not_dvd_ordCompl Nat.prime_two nz)
        (by simpa only [←e] using Nat.minFac_dvd z)
      have nthree : z.minFac≠3 := fun e => n3 (e ▸ dv)
      have gt' : 3<z.minFac := by have := pp.two_le; omega
      exact (Finset.mem_filter.mp rl).2 _ (edge r (lsub rl) _ pp gt' dv) dv
    have form := Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
    change 2^h r*z=r+1 at form
    rw [one,mul_one] at form
    have mp : (mersenne (h r)).Prime := by
      have me : mersenne (h r)=r := by unfold mersenne; omega
      simpa only [me] using rp
    have hp := mp.of_mersenne
    have n7 : r≠7 := fun hr => off (hr ▸ lsub rl)
    refine ⟨form,hp,?_⟩
    by_contra! small
    have v : h r=0 ∨ h r=1 ∨ h r=2 ∨ h r=3 ∨ h r=4 := by omega
    rcases v with v|v|v|v|v <;> simp only [v] at form <;> norm_num [v] at hp <;> norm_num at form <;> omega
  have inj : Set.InjOn h (C:Set ℕ) := by
    intro x hx y hy same
    have a := (good x hx).1
    rw [same,(good y hy).1] at a
    omega
  let H := C.image h
  have hc : H.card=C.card := Finset.card_image_of_injOn inj
  have certified (v : ℕ) (hv : v∈H) : v.Prime ∧ 5≤v ∧ 2^v-1∈U := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨pw,hp,low⟩ := good x hx
    exact ⟨hp,low,by simpa only [pw,Nat.add_sub_cancel] using lsub (sub hx)⟩
  have cost : (L \ C).card≤j := by
    have cj : (L \ C).card≤∑r∈L \ C,(r+1).factorization 3 := by
      calc _ = ∑_r∈L \ C,1 := by simp
           _ ≤ _ := Finset.sum_le_sum (fun r hr => by
             obtain ⟨rl,out⟩ := Finset.mem_sdiff.mp hr
             have d : 3∣r+1 := by by_contra bad; exact out (Finset.mem_filter.mpr ⟨rl,bad⟩)
             exact Nat.prime_three.factorization_pos_of_dvd (by omega : r+1≠0) d)
    have inc := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r : ℕ => (r+1).factorization 3)
      ((Finset.sdiff_subset : L \ C⊆L).trans lsub) (by simp)
    omega
  have rc := root_count pos pr rough eq
  change D.primeFactors.card≤L.card at rc
  rw [Finset.card_sdiff_of_subset sub] at cost
  have space : (∑v∈H,v) ≤ i := by
    have vl := congrArg (fun z : ℕ => z.factorization 2) eq
    change (D*(∏r∈U,(r+1))).factorization 2=_ at vl
    rw [Nat.factorization_mul pos.ne' (Finset.prod_ne_zero_iff.mpr (fun r _ => Nat.succ_ne_zero r)),
      Finsupp.add_apply,Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r),right_depth U pr] at vl
    have two : 2∉U := fun hu => (by have := (pr 2 hu).2; omega)
    simp [two] at vl
    have inc := Finset.sum_le_sum_of_subset_of_nonneg (f:=h) (sub.trans lsub) (by simp)
    have exactSum : (∑v∈H,v)=∑r∈C,h r := Finset.sum_image (f:=fun v : ℕ => v) inj
    change D.factorization 2+(∑r∈U,h r)=i at vl
    omega
  let f (v : ℕ) := (v-5)/2
  have val (v : ℕ) (mem : v∈H) : v=2*f v+5 := by
    obtain ⟨hp,low,_⟩ := certified v mem
    obtain ⟨s,hs⟩ := hp.odd_of_ne_two (by omega)
    dsimp [f]; omega
  have fi : Set.InjOn f (H:Set ℕ) := fun x hx y hy same => by
    have ax := val x hx
    rw [same] at ax
    exact ax.trans (val y hy).symm
  have sum : (∑v∈H,v)=2*(∑z∈H.image f,z)+5*H.card := by
    rw [Finset.sum_image fi,Finset.mul_sum]
    calc _ = ∑v∈H,(2*f v+5) := Finset.sum_congr rfl val
         _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm]
  have pack := separated_sums (H.image f)
  rw [Finset.card_image_of_injOn fi] at pack
  refine ⟨H,certified,by omega,?_⟩
  cases c : H.card with
  | zero => simp
  | succ k =>
    rw [c] at sum pack
    simp only [Nat.succ_sub_one] at pack
    nlinarith

/-- The sector of orders divisible by six uses a pure binary budget. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a s F G : ℕ, 4≤a → 266<s → Odd s → (¬3∣s) → (¬5∣s) → (¬7∣s) →
    (∀d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),(3*s)%(2*d)≠d) →
    (∀d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),a%(2*d)≠d) →
    4*G=3^s+1 → 7*F+3^s=3^(2*s)+1 →
    let i := F.log2+1
    i≤a-4 → F<2^i → 24*2^i<35*F →
    ∀ U V : Finset ℕ, Disjoint U V → 5∈V →
    (∀r∈U∪V,r.Prime ∧ 3<r ∧ r≠7 ∧ ¬7∣r+1) →
    (∀v : ℕ,v∣s → 1<v → ∃p∈V,∃q∈U,p∣G ∧ q∣F ∧
      orderOf (3:ZMod p)=2*v ∧ orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1) →
    (∀q : ℕ,q.Prime → q∣F → 6∣q-1) →
    s.divisors.card≤F.primeFactors.card+1 →
    (∃ H : Finset ℕ, (∀h∈H,h.Prime ∧ 5≤h ∧ 2^h-1∈U) ∧
      F.primeFactors.card≤H.card ∧ H.card*(H.card+4) ≤ i) →
    (∀r∈U,r%3=1) →
    F*(∏r∈U,(r+1))=2^i*(∏r∈U,r) →
    (2^a+1)*G*(∏r∈V,(r+1))=2^(a-4-i)*3^(3*s)*(∏r∈V,r) → a≤A

/-- A ternary charge in the order-six sector forces a fourfold supplier edge. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a s F G j : ℕ, 4≤a → 266<s → Odd s → (¬3∣s) → (¬5∣s) → (¬7∣s) →
    (∀d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),(3*s)%(2*d)≠d) →
    (∀d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),a%(2*d)≠d) →
    4*G=3^s+1 → 7*F+3^s=3^(2*s)+1 →
    0<j → j+2≤2*s →
    let i := (F/3^j).log2+1
    i≤a-4 → F<(2^i*3^j) → 4*(2^i*3^j)<7*F →
    ∀ U V : Finset ℕ, Disjoint U V → (5∈U ∨ 5∈V) →
    (∀r∈U∪V,r.Prime ∧ 3<r ∧ r≠7 ∧ ¬7∣r+1) →
    (∀v : ℕ,v∣s → 1<v → ∃p∈V,∃q∈U,p∣G ∧ q∣F ∧
      orderOf (3:ZMod p)=2*v ∧ orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1) →
    (∀q : ℕ,q.Prime → q∣F → 6∣q-1) →
    s.divisors.card≤F.primeFactors.card+1 →
    (∃ H : Finset ℕ, (∀h∈H,h.Prime ∧ 5≤h ∧ 2^h-1∈U) ∧
      F.primeFactors.card≤H.card+j ∧ H.card*(H.card+4) ≤ i) →
    (∃z∈U, ∃y∈U, ∃b : ℕ, z%6=5 ∧ y%6=1 ∧ b%6=4 ∧ y+1=b*z) →
    F*(∏r∈U,(r+1))=(2^i*3^j)*(∏r∈U,r) →
    (2^a+1)*G*(∏r∈V,(r+1))=2^(a-4-i)*3^(3*s-j)*(∏r∈V,r) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1.H1 := by
  classical
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max 3 (max A B),?_⟩
  intro n hn rep d5 bigE se sa d7 sev off
  let a := n.factorization 2
  let e := n.factorization 3
  have pad : padicValNat 2 n=a := (Nat.factorization_def n Nat.prime_two).symm
  rw [pad] at sa ⊢
  change 800<e at bigE
  by_cases large : 4≤a
  case neg => exact (show a≤3 by omega).trans (le_max_left _ _)
  obtain ⟨T,pt,five,seven,eq⟩ := original hn rep d5 d7 off
  have pr (r : ℕ) (mem : r∈T) := And.intro (pt r mem).1 (pt r mem).2.1
  change (2^a+1)*(1+3^e)*(∏r∈T,(r+1))=2^(a+1)*3^e*(∏r∈T,r) at eq
  have div : 7∣3^e+1 := by simpa only [add_comm] using sev
  obtain ⟨od,three⟩ := seed_index div
  obtain ⟨s,es,oddS,s3,s5,s7⟩ := exponents od three div pr eq
  have sb : 266<s := by omega
  change ∀ d ∈ _, e%(2*d)≠d at se
  rw [es] at se eq od
  have sqfree := no_square pr eq
  let layer (i : ℕ) := ((cyclotomic i ℤ).eval 3).natAbs
  let indices (e : ℕ) := (2*e).divisors \ e.divisors
  let otherIndices (e : ℕ) := indices e \ {2,6}
  let highIndices (e : ℕ) := (otherIndices e).filter (fun k => 6∣k)
  let highSeed (e : ℕ) := ∏i∈highIndices e,layer i
  let lowSeed (e : ℕ) := ∏i∈otherIndices e \ highIndices e,layer i
  let F := highSeed (3*s)
  let G := lowSeed (3*s)
  have fac : 3^(3*s)+1=28*F*G := layer_split od (dvd_mul_right 3 s)
  have fp : 0<F := by
    by_contra! bad
    have z : F=0 := by omega
    simp [z] at fac
  have gp : 0<G := by
    by_contra! bad
    have z : G=0 := by omega
    simp [z] at fac
  obtain ⟨lo,hi⟩ := explicit_seeds oddS s3
  change 4*G=3^s+1 at lo
  change 7*F+3^s=3^(2*s)+1 at hi
  obtain ⟨pair,card⟩ := two_classes (show 1<s by omega) s3 od sqfree
  change s.divisors.card≤F.primeFactors.card+1 at card
  have high : ∀q : ℕ,q.Prime → q∣F → 6∣q-1 := (signed_indices od sqfree).2
  have rough (q : ℕ) (qp : q.Prime) (dv : q∣F) : 3<q := by
    have h := high q qp dv
    have := qp.two_le
    omega
  have clean : ¬3∣F := fun h => (by decide : ¬3<3) (rough _ Nat.prime_three h)
  let S := T.erase 7
  have ps (r : ℕ) (mem : r∈S) := pr r (Finset.mem_erase.mp mem).2
  have fs : 5∈S := Finset.mem_erase.mpr ⟨by decide,five⟩
  let K := (2^a+1)*G
  have norm : F*K*(∏r∈S,(r+1))=2^(a-4)*3^(3*s)*(∏r∈S,r) := normalize large seven fac eq
  obtain ⟨U,us,i,ia,j,je,eu⟩ := split_seed S ps F K _ _ norm
  let V := S \ U
  have vs : V⊆S := Finset.sdiff_subset
  have pv (r : ℕ) (mem : r∈V) := ps r (vs mem)
  have pu (r : ℕ) (mem : r∈U) := ps r (us mem)
  have ev : K*(∏r∈V,(r+1))=2^(a-4-i)*3^(3*s-j)*(∏r∈V,r) :=
    complementary us (fun r hr => (ps r hr).1.pos) ia je eu norm
  have ku : K≠0 := Nat.mul_ne_zero (by positivity) gp.ne'
  have ru := (ledger_data fp.ne' pu eu).1
  have rv := (ledger_data ku pv ev).1
  have forces (v : ℕ) (dv : v∣s) (vb : 1<v) : ∃p∈V,∃q∈U,p∣G ∧ q∣F ∧
      orderOf (3:ZMod p)=2*v ∧ orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1 := by
    obtain ⟨p,q,pp,qp,pg,qg,pl,qh,po,qo,pd,qd⟩ := pair v dv vb
    exact ⟨p,rv _ pp pg (pl.mul_left _),q,ru _ qp qg qh,pl,qh,po,qo,pd,qd⟩
  obtain ⟨_,_,q,qu,_⟩ := forces s (dvd_refl s) (by omega)
  have non : U.Nonempty := ⟨q,qu⟩
  have ds : Disjoint U V := Finset.disjoint_left.mpr (fun _ hu hv => (Finset.mem_sdiff.mp hv).2 hu)
  have fiveUV : 5∈U ∨ 5∈V := by by_cases mem : 5∈U; exact Or.inl mem; exact Or.inr (Finset.mem_sdiff.mpr ⟨fs,mem⟩)
  have all (r : ℕ) (mem : r∈U∪V) : r.Prime ∧ 3<r ∧ r≠7 ∧ ¬7∣r+1 := by
    have hs : r∈S := (Finset.mem_union.mp mem).elim (@us r) (@vs r)
    obtain ⟨ne,mt⟩ := Finset.mem_erase.mp hs
    exact ⟨(pt r mt).1,(pt r mt).2.1,ne,(pt r mt).2.2⟩
  have off7 : 7∉U := fun mem => Finset.notMem_erase 7 T (us mem)
  obtain ⟨low,up,cap,fprice⟩ := windows non us (fun r hr => (pu r hr).1.pos) fp eu hi
    (fun _ sub => sector_price large fac sub norm) fs
  have idx := binary_bill non pu low up eu
  obtain ⟨H,hp,count,pack⟩ := leaf_trade fp pu off7 rough eu
  by_cases zero : j=0
  · subst j
    simp only [pow_zero,Nat.div_one] at idx
    subst i
    simp only [pow_zero,mul_one,Nat.sub_zero] at eu ev low
    have mod3 (r : ℕ) (hr : r∈U) : r%3=1 := by
      have nd : ¬3∣r+1 := by
        intro d
        have z := (d.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left F
        rw [eu] at z
        rcases Nat.prime_three.dvd_mul.mp z with d|d
        · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d)
        · obtain ⟨t,tm,dt⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp d
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pu t tm).1).mp dt
          have := (pu t tm).2; omega
      have nd' : ¬3∣r := fun d => (by have := (pu r hr).2; omega : 3≠r)
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pu r hr).1).mp d)
      omega
    have foff : 5∉U := fun mem => (by decide : 5%3≠1) (mod3 5 mem)
    have tight := fprice foff
    simp only [pow_zero,mul_one] at tight
    have ans := ha a s F G large sb oddS s3 s5 s7 se sa lo hi ia low tight U V ds
      (fiveUV.resolve_left foff) all forces high card ⟨H,hp,by omega,pack⟩ mod3 eu ev
    exact ans.trans ((le_max_left A B).trans (le_max_right 3 _))
  · have paid : 0<j := by omega
    have bridge := mixed_edge paid pu clean high eu
    subst i
    have ans := hb a s F G j large sb oddS s3 s5 s7 se sa lo hi paid cap ia low up U V ds
      fiveUV all forces high card ⟨H,hp,count,pack⟩ bridge eu ev
    exact ans.trans ((le_max_right A B).trans (le_max_right 3 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1

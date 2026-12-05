import OMAStatements.S_oeis_a027854

/-! Corneth’s conjecture and the Meyers interval obstruction. The formulation for Meyers is due to Antti Karttunen (A003961, 29 March 2021). Sorenson and Webster, Research in Number Theory 11 (2025), 4, verify the consecutive-square input through the cutoff below. -/


namespace Corneth
open OMA.S_oeis_a027854

theorem successor_spec {p : ℕ} (hp : 0 < p) :
    (successorPrime p).Prime ∧ p < successorPrime p ∧
      ∀ q, q.Prime → p<q → successorPrime p ≤ q := by
  obtain ⟨q,hq,hpq,hqb⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne'
  have ex : ∃ k : ℕ, p<k ∧ k.Prime := ⟨q,hpq,hq⟩
  let s := Nat.find ex
  have hs : p<s ∧ s.Prime := Nat.find_spec ex
  have bound : s≤q := Nat.find_min' ex ⟨hpq,hq⟩
  have he : ((List.range (2*p+1)).find? fun r => p<r && r.Prime) = some s := by
    apply List.find?_range_eq_some.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq,List.mem_range,Bool.not_eq_true',
      Bool.and_eq_false_iff,decide_eq_false_iff_not,not_lt]
    refine ⟨hs,by omega,?_⟩
    intro j hj
    by_cases hjp : p<j
    · exact Or.inr (fun h => (Nat.find_min ex hj) ⟨hjp,h⟩)
    · exact Or.inl (by omega)
  unfold successorPrime
  rw [he]
  exact ⟨hs.2,hs.1,fun _ hq' hp' => Nat.find_min' ex ⟨hp',hq'⟩⟩

theorem successor_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p<q) :
    successorPrime p < successorPrime q :=
  lt_of_le_of_lt ((successor_spec hp.pos).2.2 q hq h) (successor_spec hq.pos).2.1

private theorem factors_perm (l : List ℕ) (prime : ∀ q∈l, Nat.Prime q) :
    l.Perm l.prod.primeFactorsList := Nat.primeFactorsList_unique rfl prime

theorem shift_prod (l : List ℕ) (prime : ∀ q∈l, Nat.Prime q) :
    shift l.prod = (l.map successorPrime).prod := by
  exact ((factors_perm l prime).map successorPrime).prod_eq.symm

private theorem test (l : List ℕ) {p : ℕ} (mem : p∈l) (prime : ∀ q∈l, Nat.Prime q)
    (maxi : ∀ q∈l, q≤p) :
    mutinous l.prod ↔ p < (l.filter fun q => q != p).prod := by
  let perm := factors_perm l prime
  have mem' := perm.mem_iff.mp mem
  have nz := List.ne_nil_of_mem mem'
  have max' : l.prod.primeFactorsList.max nz=p :=
    (List.max_eq_iff nz).2 ⟨mem',fun q hq => maxi q (perm.mem_iff.mpr hq)⟩
  have one := (prime p mem).one_le
  have pos : 1<l.prod := (Nat.primeFactorsList_ne_nil _).mp nz
  simp only [mutinous,List.foldl_max_eq_max nz,max',max_eq_right one,Bool.and_eq_true,
    decide_eq_true_eq,pos,true_and]
  rw [(perm.filter (fun q => q != p)).prod_eq]

private theorem filtered_shift (l : List ℕ) {p : ℕ} (hp : p.Prime)
    (prime : ∀ q∈l, Nat.Prime q) (maxi : ∀ q∈l, q≤p) :
    (l.map successorPrime).filter (fun q => q != successorPrime p) =
      (l.filter fun q => q != p).map successorPrime := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ip := ih (fun q hq => prime q (by simp [hq])) (fun q hq => maxi q (by simp [hq]))
    by_cases eq : a=p
    · simp [eq,ip]
    · have ne : successorPrime a ≠ successorPrime p :=
        ne_of_lt (successor_lt (prime a (by simp)) hp (lt_of_le_of_ne (maxi a (by simp)) eq))
      simp [eq,ne,ip]

theorem shifted_test (l : List ℕ) {p : ℕ} (mem : p∈l) (prime : ∀ q∈l, Nat.Prime q)
    (maxi : ∀ q∈l, q≤p) :
    mutinous (shift l.prod) ↔ successorPrime p < shift ((l.filter fun q => q != p).prod) := by
  have hp := prime p mem
  rw [shift_prod l prime, test (l.map successorPrime) (List.mem_map.mpr ⟨p,mem,rfl⟩) (by
    rintro _ hq
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp hq
    exact (successor_spec (prime q member).pos).1) (by
    rintro _ hq
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp hq
    rcases (maxi q member).eq_or_lt with rfl|lt
    · exact le_rfl
    · exact (successor_lt (prime q member) hp lt).le),filtered_shift l hp prime maxi]
  rw [shift_prod _ (fun q hq => prime q (List.mem_filter.mp hq).1)]

private def IntervalProperty : Prop := ∀ c : ℕ, 1 < c → ¬ c.Prime →
  ∃ q : ℕ, q.Prime ∧ c<q ∧ q<shift c

theorem describe {m : ℕ} (hm : mutinous m) :
    ∃ p c : ℕ, m.primeFactorsList.foldl max 1=p ∧ p.Prime ∧ p<c ∧ ¬c.Prime ∧ p*c ≤ m ∧
      (mutinous (shift m) ↔ successorPrime p < shift c) := by
  have mpos : 1 < m := by
    have h := hm
    simp only [mutinous,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  let l := m.primeFactorsList
  have nz : l≠[] := (Nat.primeFactorsList_ne_nil _).mpr mpos
  let p := l.max nz
  have mem : p∈l := List.max_mem nz
  have prime : ∀ q∈l, Nat.Prime q := fun _ => Nat.prime_of_mem_primeFactorsList
  have hp := prime p mem
  have maxi : ∀ q∈l, q≤p := fun _ => List.le_max_of_mem
  have prod : l.prod=m := Nat.prod_primeFactorsList (by omega)
  rw [←prod] at hm
  let a := l.filter fun q => q != p
  have cgt : p<a.prod := (test l mem prime maxi).1 hm
  have comp : ¬a.prod.Prime := by
    intro hprime
    have pp := factors_perm a (fun q hq => prime q (List.mem_filter.mp hq).1)
    rw [Nat.primeFactorsList_prime hprime] at pp
    have hh : a.prod ∈ a := pp.mem_iff.mpr (by simp)
    exact (not_le_of_gt cgt) (maxi a.prod (List.mem_filter.mp hh).1)
  let r := l.filter (fun q => q == p)
  have split : r.prod*a.prod=m := by
    have hh := (List.filter_append_perm (fun q => q == p) l).prod_eq
    have he : (fun x : ℕ => !(x == p)) = (fun x : ℕ => x != p) := by
      funext q
      apply Bool.eq_iff_iff.mpr
      simp
    simpa only [List.prod_append,prod,he,r,a] using hh
  have md : p∈r := List.mem_filter.mpr ⟨mem,by simp⟩
  have rd : 0<r.prod := List.prod_pos (fun q hq => (prime q (List.mem_filter.mp hq).1).pos)
  have pc := Nat.mul_le_mul_right a.prod (Nat.le_of_dvd rd (List.dvd_prod md))
  have bound : p*a.prod ≤ m := split ▸ pc
  have maximum : m.primeFactorsList.foldl max 1=p := by
    rw [List.foldl_max_eq_max nz]
    exact max_eq_right hp.one_le
  exact ⟨p,a.prod,maximum,hp,cgt,comp,bound,prod ▸ shifted_test l mem prime maxi⟩

theorem from_intervals (H : IntervalProperty) : type_of% @OMA.S_oeis_a027854.main := by
  intro m hm
  obtain ⟨p,c,_,hp,cgt,comp,_,concl⟩ := describe hm
  obtain ⟨q,hq,cq,qs⟩ := H c (hp.one_lt.trans cgt) comp
  exact concl.2 (lt_of_le_of_lt ((successor_spec hp.pos).2.2 _ hq (cgt.trans cq)) qs)

theorem to_intervals (H : type_of% @OMA.S_oeis_a027854.main) : IntervalProperty := by
  intro c cpos composite
  obtain ⟨r,hr,lower,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (c/2) (by omega)
  have rlt : r<c := lt_of_le_of_ne (by omega) (fun e => composite (e ▸ hr))
  let s := (Finset.range c).filter Nat.Prime
  have memr : r∈s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr rlt,hr⟩
  let p := s.max' ⟨r,memr⟩
  have pm : p∈s := Finset.max'_mem .. 
  obtain ⟨pmem,pp⟩ := Finset.mem_filter.mp pm
  have pcl := Finset.mem_range.mp pmem
  have rp : r≤p := Finset.le_max' s _ memr
  let l := c.primeFactorsList
  have lp : ∀ q∈l, Nat.Prime q := fun _ => Nat.prime_of_mem_primeFactorsList
  have prod : l.prod=c := Nat.prod_primeFactorsList (by omega)
  have below (q : ℕ) (hq : q∈l) : q<p := by
    have qprime := lp q hq
    obtain ⟨j,hj⟩ := Nat.dvd_of_mem_primeFactorsList hq
    have jj : 2≤j := by
      by_contra! h
      interval_cases j <;> simp_all
    have bound := Nat.mul_le_mul_left q jj
    omega
  have prime : ∀ q∈p::l, Nat.Prime q := by simpa using And.intro pp lp
  have maxi : ∀ q∈p::l, q≤p := by
    simp only [List.forall_mem_cons,le_refl,true_and]
    exact fun q hq => (below q hq).le
  have filt : (p::l).filter (fun q => q != p) = l := by
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply List.filter_eq_self.mpr
    intro q hq
    simpa using (below q hq).ne
  have good := (test (p::l) (by simp) prime maxi).2 (by simpa [filt,prod] using pcl)
  have larger := (shifted_test (p::l) (by simp) prime maxi).1 (H _ good)
  rw [filt,prod] at larger
  obtain ⟨sp,ps,_⟩ := successor_spec pp.pos
  refine ⟨successorPrime p,sp,?_,larger⟩
  by_contra! le
  have lt := lt_of_le_of_ne le (fun eq => composite (eq ▸ sp))
  exact (not_le_of_gt ps) (Finset.le_max' s _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,sp⟩))

theorem source_iff_interval : (type_of% @OMA.S_oeis_a027854.main) ↔ IntervalProperty :=
  ⟨to_intervals,from_intervals⟩

end Corneth

namespace Corneth
open OMA.S_oeis_a027854

theorem shift_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) : shift (a*b) = shift a*shift b := by
  have hp := ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map successorPrime).prod_eq
  simpa [shift] using hp

private theorem list_ge (l : List ℕ) (hp : ∀ q∈l, Nat.Prime q) :
    l.prod ≤ (l.map successorPrime).prod ∧
      (l≠[] → l.prod < (l.map successorPrime).prod) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have lp : ∀ q∈l, Nat.Prime q := fun q hq => hp q (by simp [hq])
    have ht := (ih lp).1
    have gt := Nat.mul_lt_mul_of_pos_right (successor_spec (hp p (by simp)).pos).2.1
      (List.prod_pos (fun q hq => (lp q hq).pos))
    have h := gt.trans_le (Nat.mul_le_mul_left _ ht)
    exact ⟨h.le,fun _ => h⟩

theorem shift_gt {c : ℕ} (hc : 1 < c) : c < shift c := by
  have h := (list_ge c.primeFactorsList (fun _ => Nat.prime_of_mem_primeFactorsList)).2
    ((Nat.primeFactorsList_ne_nil _).mpr hc)
  rwa [Nat.prod_primeFactorsList (by omega)] at h

theorem shift_odd (c : ℕ) : Odd (shift c) := by
  have h (l : List ℕ) (all : ∀ q∈l, Nat.Prime q) : Odd (l.map successorPrime).prod := by
    induction l with
    | nil => exact odd_one
    | cons p l ih =>
      have hp := all p (by simp)
      obtain ⟨pr,gt,_⟩ := successor_spec hp.pos
      exact (pr.odd_of_ne_two (by have := hp.two_le; omega)).mul (ih (fun q hq => all q (by simp [hq])))
  exact h _ (fun _ => Nat.prime_of_mem_primeFactorsList)

private theorem shift_odd_le {c : ℕ} (hc : 1<c) (odd : Odd c) : c+2 ≤ shift c := by
  have gt := shift_gt hc
  obtain ⟨u,hu⟩ := odd
  obtain ⟨v,hv⟩ := shift_odd c
  omega

theorem square_bound {c : ℕ} (cpos : 1 < c) (large : Odd c ∨ 100≤c) (comp : ¬ c.Prime) : (c.sqrt+2)^2 ≤ shift c := by
  have sq := Nat.sqrt_le' c
  rcases Nat.even_or_odd c with even|odd
  · have bigc := large.resolve_left (Nat.not_odd_iff_even.mpr even)
    obtain ⟨k,hk⟩ := even
    have hh : c=2*k := by omega
    have hgt := shift_gt (c:=k) (by omega)
    have eq := shift_mul (a:=2) (b:=k) (by decide) (by omega)
    rw [←hh] at eq
    have two : shift 2=3 := by
      simp [shift,Nat.primeFactorsList_two]
      decide
    rw [two] at eq
    have big : 10≤c.sqrt := Nat.le_sqrt.mpr (by omega)
    nlinarith [Nat.mul_le_mul (show 8≤c.sqrt by omega) (show 0≤c.sqrt-8 from Nat.zero_le _) ,
      Nat.mul_le_mul_left c.sqrt (show 10≤c.sqrt by omega)]
  · obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤c)).1 comp
    have ap : 1<a := by by_contra! h; interval_cases a <;> simp_all
    have bp : 1<b := by by_contra! h; interval_cases b <;> simp_all
    have abodd := Nat.odd_mul.mp (hab ▸ odd : Odd (a*b))
    have hprod := Nat.mul_le_mul (shift_odd_le ap abodd.1) (shift_odd_le bp abodd.2)
    rw [←shift_mul (by omega) (by omega),hab] at hprod
    have amgm : 2*c.sqrt ≤ a+b := by
      by_contra! contra
      have hsq := Nat.mul_self_lt_mul_self contra
      zify at hab sq hsq ⊢
      nlinarith [sq_nonneg ((a:ℤ)-b)]
    nlinarith

set_option maxRecDepth 10000 in
private theorem small_check : ∀ i : Fin 100, 1 < i.val →
    ∃ q : Fin 151, q.val.Prime ∧ i.val < q.val ∧ q.val < 3*(i.val/2+1) := by decide

theorem local_legendre {p c : ℕ} (hp : p.Prime) (pc : p<c) (comp : ¬c.Prime)
    (square : ∃ q : ℕ, (p.sqrt+1)^2<q ∧ q<(p.sqrt+2)^2 ∧ q.Prime) :
    successorPrime p < shift c := by
  by_cases large : Odd c ∨ 100≤c
  · obtain ⟨q,lower,upper,hq⟩ := square
    have pr := (successor_spec hp.pos).2.2 q hq ((Nat.lt_succ_sqrt' p).trans lower)
    have mono := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sqrt_le_sqrt pc.le) 2) 2
    exact lt_of_le_of_lt pr (upper.trans_le (mono.trans (square_bound (hp.one_lt.trans pc) large comp)))
  · have cpos := hp.one_lt.trans pc
    obtain ⟨ck,even⟩ := Nat.not_odd_iff_even.mp (fun h => large (.inl h))
    have hc : c=2*ck := by omega
    have two : shift 2=3 := by
      simp [shift,Nat.primeFactorsList_two]
      decide
    have hck : 1<ck := by
      by_contra! lt
      interval_cases ck <;> simp_all [Nat.prime_two]
    have eq := shift_mul (a:=2) (b:=ck) (by decide) (by omega)
    rw [←hc,two] at eq
    obtain ⟨q,hq,cq,qu⟩ := small_check ⟨c,by have hh : ¬100≤c := fun h => large (.inr h); omega⟩ cpos
    have gt := shift_gt hck
    exact lt_of_le_of_lt ((successor_spec hp.pos).2.2 _ hq (pc.trans cq)) (by dsimp at qu; omega)

end Corneth

namespace Corneth
open OMA.S_oeis_a027854

private def SquaresTo (K : ℕ) := ∀ b : ℕ, 2 ≤ b → b ≤ K →
    ∃ q : ℕ, b^2 < q ∧ q < (b+1)^2 ∧ q.Prime

theorem bounded_largest {K m : ℕ} (H : SquaresTo K) (hm : mutinous m)
    (hb : m.primeFactorsList.foldl max 1 < K^2) : mutinous (shift m) := by
  obtain ⟨p,c,mp,hp,pc,com,_,ht⟩ := describe hm
  rw [mp] at hb
  have pk : p.sqrt<K := Nat.sqrt_lt.mpr (by simpa [pow_two] using hb)
  have ppos : 1≤p.sqrt := Nat.le_sqrt.mpr (by have := hp.two_le; omega)
  exact ht.2 (local_legendre hp pc com (H (p.sqrt+1) (by omega) (by omega)))

theorem bounded_input {K m : ℕ} (H : SquaresTo K) (hm : mutinous m) (bound : m≤K^4) :
    mutinous (shift m) := by
  obtain ⟨p,c,mp,hp,pc,_,pm,_⟩ := describe hm
  apply bounded_largest H hm
  rw [mp]
  have psm := Nat.mul_lt_mul_of_pos_left pc hp.pos
  apply Nat.mul_self_lt_mul_self_iff.mp
  nlinarith only [psm,pm,bound]

theorem from_legendre (leg : ∀ b ≥ 1, ∃ q ∈ Set.Ioo (b^2) ((b+1)^2), Nat.Prime q) :
    type_of% @OMA.S_oeis_a027854.main := by
  intro m hm
  obtain ⟨p,c,_,hp,pc,comp,_,ht⟩ := describe hm
  obtain ⟨q,lb,hq⟩ := leg (p.sqrt+1) (by omega)
  exact ht.2 (local_legendre hp pc comp ⟨q,lb.1,lb.2,hq⟩)

theorem from_bounded_and_tail {K : ℕ} (H : SquaresTo K)
    (tail : ∀ c : ℕ, K^2 < c → 1<c → ¬c.Prime → shift c < 2*c →
      ∃ q : ℕ, q.Prime ∧ c<q ∧ q<shift c) : type_of% @OMA.S_oeis_a027854.main := by
  intro m hm
  by_cases small : m.primeFactorsList.foldl max 1<K^2
  · exact bounded_largest H hm small
  obtain ⟨p,c,mp,hp,pc,comp,_,h⟩ := describe hm
  rw [mp] at small
  by_cases short : shift c < 2*c
  · obtain ⟨q,hq,cq,qs⟩ := tail c (by omega) (hp.one_lt.trans pc) comp short
    exact h.2 (lt_of_le_of_lt ((successor_spec hp.pos).2.2 _ hq (pc.trans cq)) qs)
  · obtain ⟨q,hq,hpq,ub⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    exact h.2 (lt_of_le_of_lt ((successor_spec hp.pos).2.2 _ hq hpq) (by omega))
end Corneth

namespace OMA.R_oeis_a027854_R1
open OMA.S_oeis_a027854

def H1 : Prop := ∀ b : ℕ, 2 ≤ b → b ≤ 70500000000000 →
  ∃ q : ℕ, b^2 < q ∧ q < (b+1)^2 ∧ q.Prime

def H2 : Prop := ∀ c : ℕ, 70500000000000^2 < c → 1 < c → ¬c.Prime →
  shift c < 2*c → ∃ q : ℕ, q.Prime ∧ c < q ∧ q < shift c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027854.main :=
  Corneth.from_bounded_and_tail (K:=70500000000000)
end OMA.R_oeis_a027854_R1

import OMAStatements.S_oeis_a354929

/-! Nested CRT idempotents give a bound for the first consecutive pair whose product is a multiple of k. Comparing it with the product formula for the unitary totient leaves only twice an odd prime power among the stipulated composite numbers. -/

namespace OMA.A354929

/-- Among t distinct residues modulo k, two have positive forward spacing at most k/t. -/
theorem cyclic_gap {t k : ℕ} (ht : 2 ≤ t) (hk : 0 < k)
    (f : Fin t → ZMod k) (hf : Function.Injective f) :
    ∃ i j : Fin t, i ≠ j ∧ ∃ d : ℕ, 0 < d ∧ t*d ≤ k ∧ f j = f i + (d : ZMod k) := by
  let : NeZero k := ⟨hk.ne'⟩
  let g (u : Fin t × Fin (k/t+1)) := f u.1 + (u.2.val : ZMod k)
  have size : Fintype.card (ZMod k) < Fintype.card (Fin t × Fin (k/t+1)) := by
    simp only [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    have h := Nat.mod_add_div k t
    have hl := Nat.mod_lt k (by omega : 0<t)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨⟨i,a⟩,⟨j,b⟩,hne,hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g size
  change f i+(a.val : ZMod k) = f j+(b.val : ZMod k) at hg
  have forward (u v : Fin t) (x y : Fin (k/t+1)) (lt : y.val < x.val)
      (eq : f u + (x.val : ZMod k) = f v + (y.val : ZMod k)) :
      u ≠ v ∧ ∃ d : ℕ, 0 < d ∧ t*d ≤ k ∧ f v = f u + (d : ZMod k) := by
    let d := x.val-y.val
    have pos : 0<d := Nat.sub_pos_of_lt lt
    have upper : d≤k/t := by have := x.isLt; dsimp [d]; omega
    have dlt := upper.trans_lt (Nat.div_lt_self hk (by omega : 1<t))
    have spacing : f v = f u + (d : ZMod k) := by
      dsimp [d]
      rw [Nat.cast_sub lt.le]
      linear_combination -eq
    have distinct : u ≠ v := by
      rintro rfl
      have zero : (d : ZMod k)=0 := by linear_combination -spacing
      exact Nat.not_dvd_of_pos_of_lt pos dlt ((ZMod.natCast_eq_zero_iff d k).mp zero)
    exact ⟨distinct,d,pos,(Nat.mul_le_mul_left t upper).trans (Nat.mul_div_le k t),spacing⟩
  rcases lt_trichotomy a.val b.val with lt|eq|gt
  · exact ⟨j,i,forward j i b a lt hg.symm⟩
  · have ab := Fin.ext eq
    subst b
    have ij := hf (add_right_cancel hg)
    subst j
    exact (hne rfl).elim
  · exact ⟨i,j,forward i j a b gt hg⟩

end OMA.A354929

namespace OMA.A354929
open OMA.S_oeis_a354929

theorem card_mul_min_le {k : ℕ} (hk : 0<k) (hc : 2≤k.primeFactors.card) :
    k.primeFactors.card * oblongMin k ≤ k := by
  classical
  let t := k.primeFactors.card
  let E := ZMod.equivPi k hk.ne'
  let e : k.primeFactors ≃ Fin t := Fintype.equivFinOfCardEq (by simp [t])
  let flag (i : Fin t) (p : k.primeFactors) : ZMod ((p:ℕ)^k.factorization p) :=
    if e p < i then 1 else 0
  let f (i : Fin t) : ZMod k := E.symm (flag i)
  have nontr (p : k.primeFactors) : Fact (1 < (p:ℕ)^k.factorization p) := by
    refine ⟨Nat.one_lt_pow ?_ (Nat.mem_primeFactors.mp p.property).1.one_lt⟩
    exact Finsupp.mem_support_iff.mp p.property
  have diff (i j : Fin t) (hij : i<j) :
      (f j - f i) * (f j - f i - 1) = 0 ∧ f j - f i ≠ 1 ∧ f j ≠ f i := by
    have coords (i : Fin t) : E (f i) = flag i := E.apply_symm_apply _
    constructor
    · apply E.injective
      ext p
      simp only [map_mul, map_sub, map_zero, map_one, coords, Pi.mul_apply,
        Pi.sub_apply, Pi.one_apply, Pi.zero_apply, flag]
      by_cases a : e p < i
      · simp [a,a.trans hij]
      · by_cases b : e p < j <;> simp [a,b]
    constructor
    · intro he
      let p := e.symm j
      let : Fact (1 < (p:ℕ)^k.factorization p) := nontr p
      have h := congrArg (fun z => E z p) he
      simp only [map_sub, map_one, coords, Pi.sub_apply, Pi.one_apply, flag] at h
      simp [p, not_lt_of_ge hij.le] at h
    · intro he
      let p := e.symm i
      let : Fact (1 < (p:ℕ)^k.factorization p) := nontr p
      have h := congrArg (fun z => E z p) he
      simp only [coords,flag] at h
      simp [p,hij] at h
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim ((diff i j a).2.2 h.symm)
    · exact a
    · exact False.elim ((diff j i a).2.2 h)
  obtain ⟨i,j,hij,d,hd,hle,eq⟩ := cyclic_gap hc hk f inj
  suffices hb : oblongMin k ≤ d from (Nat.mul_le_mul_left t hb).trans hle
  have hd' : f j - f i = (d : ZMod k) := by rw [eq]; abel
  rcases lt_or_gt_of_ne hij with lt|gt
  · obtain ⟨idem,neq,_⟩ := diff i j lt
    rw [hd'] at idem neq
    have hd1 : 1 < d := by
      by_contra! small
      have : d=1 := by omega
      simp [this] at neq
    have dv : k ∣ (d-1)*((d-1)+1) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.sub_add_cancel (by omega : 1≤d), Nat.cast_mul, Nat.cast_sub (by omega : 1≤d),
        Nat.cast_one, mul_comm]
      exact idem
    have hm : oblongMin k ≤ d-1 := Nat.sInf_le (s := {x : ℕ | 0<x ∧ k ∣ x*(x+1)}) ⟨by omega,dv⟩
    omega
  · have idem := (diff j i gt).1
    have e' : f i - f j = -(d : ZMod k) := by rw [← hd']; abel
    rw [e'] at idem
    have dv : k ∣ d*(d+1) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination idem
    exact Nat.sInf_le (s := {x : ℕ | 0<x ∧ k ∣ x*(x+1)}) ⟨hd,dv⟩

end OMA.A354929

namespace OMA.A354929
open Finset OMA.S_oeis_a354929

theorem product_lower (s : Finset ℕ) (hs : ∀ x ∈ s, 3 ≤ x) :
    2 * (∏ x ∈ s, x) ≤ (s.card+2) * ∏ x ∈ s, (x-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha := hs a (mem_insert_self a s)
    have hS (x) (hx : x ∈ s) := hs x (mem_insert_of_mem hx)
    have hbound := card_le_card (show s ⊆ Ico 3 a from fun x hx => mem_Ico.mpr ⟨hS x hx, hmax x hx⟩)
    rw [Nat.card_Ico] at hbound
    have hlarge : s.card+3 ≤ a := by omega
    have hnew : (s.card+2)*a ≤ (s.card+3)*(a-1) := by
      have he : a-1+1 = a := by omega
      nlinarith only [hlarge, congrArg (fun t => (s.card+2)*t) he, he]
    have hnot : a ∉ s := fun h => lt_irrefl a (hmax a h)
    rw [card_insert_of_notMem hnot, prod_insert hnot, prod_insert hnot]
    calc
      _ = (2*(∏ x ∈ s,x))*a := by ring
      _ ≤ ((s.card+2)*(∏ x ∈ s,(x-1)))*a := Nat.mul_le_mul_right a (ih hS)
      _ = ((s.card+2)*a)*(∏ x ∈ s,(x-1)) := by ring
      _ ≤ ((s.card+3)*(a-1))*(∏ x ∈ s,(x-1)) := Nat.mul_le_mul_right _ hnew
      _ = _ := by ring

theorem powers_injective (k : ℕ) :
    Set.InjOn (fun p => p ^ k.factorization p) (k.primeFactors : Set ℕ) := by
  intro p hp q hq eq
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hqP := Nat.prime_of_mem_primeFactors hq
  have he := hpP.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp)
  change p^k.factorization p = q^k.factorization q at eq
  have hdiv : p ∣ q^k.factorization q := by rw [← eq]; exact dvd_pow_self p he.ne'
  exact (Nat.prime_dvd_prime_iff_eq hpP hqP).mp (hpP.dvd_of_dvd_pow hdiv)

theorem uphi_lower {k : ℕ} (hk : 0 < k) (hb : ∀ p ∈ k.primeFactors, 3 ≤ p^k.factorization p) :
    2*k ≤ (k.primeFactors.card+2)*uphi k := by
  classical
  let f (p : ℕ) := p ^ k.factorization p
  have hinj := powers_injective k
  have h := product_lower (k.primeFactors.image f) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact hb p hp)
  rw [card_image_of_injOn hinj, prod_image hinj, prod_image hinj] at h
  change 2*(∏ p ∈ k.primeFactors,p^k.factorization p) ≤
    (k.primeFactors.card+2)*(∏ p ∈ k.primeFactors,(p^k.factorization p-1)) at h
  rw [← Nat.prod_primeFactors_pow_factorization hk.ne'] at h
  change 2*k ≤ (k.primeFactors.card+2)*(∏ p ∈ k.factorization.support,(p^k.factorization p-1))
  rw [Nat.support_factorization]
  exact h

theorem two_mul_min_lt {k : ℕ} (hk : 1<k) (hc : 2 ≤ k.primeFactors.card) : 2*oblongMin k < k := by
  have hb := (Nat.mul_le_mul_right (oblongMin k) hc).trans (card_mul_min_le (by omega) hc)
  apply lt_of_le_of_ne hb
  intro eq
  let m := oblongMin k
  change 2*m = k at eq
  have hk2 : k ≠ 2 := by
    rintro rfl
    norm_num [Nat.prime_two.primeFactors] at hc
  have hm : 1 < m := by omega
  let T := {x : ℕ | 0<x ∧ k ∣ x*(x+1)}
  have hne : T.Nonempty := ⟨k, by omega, dvd_mul_right k (k+1)⟩
  have hmem : m ∈ T := Nat.sInf_mem hne
  have hd : k ∣ m*(m+1) := hmem.2
  have he : (m-1)*m+k = m*(m+1) := by
    have hc' : m-1+1=m := by omega
    nlinarith only [eq, congrArg (fun z => z*m) hc']
  have ht : m-1 ∈ T := ⟨by omega, by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact (Nat.dvd_add_left (dvd_refl k)).mp (he.symm ▸ hd)⟩
  have : m ≤ m-1 := Nat.sInf_le ht
  omega

theorem multi_strict {k : ℕ} (hk : 1<k) (hc : 2≤k.primeFactors.card)
    (hb : ∀ p ∈ k.primeFactors, 3≤p^k.factorization p) : oblongMin k < uphi k := by
  have lower := uphi_lower (by omega) hb
  have hpair := two_mul_min_lt hk hc
  have havg := card_mul_min_le (by omega) hc
  by_contra! h
  have hsmall := Nat.mul_le_mul_left (k.primeFactors.card+2) h
  nlinarith

end OMA.A354929

namespace OMA.A354929
open OMA.S_oeis_a354929

theorem uphi_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) : uphi (p^e) = p^e-1 := by
  rw [uphi,Finsupp.prod,Nat.support_factorization,Nat.primeFactors_prime_pow he.ne' hp,
    Finset.prod_singleton,hp.factorization_pow,Finsupp.single_eq_same]

/-- Consecutive integers are coprime, so one of them absorbs the entire
prime power. The first such pair starts at one less than that power. -/
theorem oblong_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    oblongMin (p^e) = p^e-1 := by
  have large : 1 < p^e := one_lt_pow₀ hp.one_lt he.ne'
  have show_mem : 0 < p^e-1 ∧ p^e ∣ (p^e-1)*(p^e-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p^e)]
    exact ⟨by omega,dvd_mul_left ..⟩
  unfold oblongMin
  apply Nat.le_antisymm (Nat.sInf_le show_mem)
  have hm := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ p^e ∣ m*(m+1)}) ⟨_,show_mem⟩
  obtain ⟨mp,div⟩ := hm
  have pp : IsPrimePow (p^e) := (isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,rfl⟩
  rcases ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).isPrimePow_dvd_mul pp).mp div with left | right
  · have := Nat.le_of_dvd mp left
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos _) right
    omega

end OMA.A354929

namespace OMA.A354929
open OMA.S_oeis_a354929

theorem uphi_twice_odd {v : ℕ} (ho : Odd v) : uphi (2*v)=uphi v := by
  have nz : v≠0 := by have := Nat.odd_iff.mp ho; omega
  have dis := (Nat.coprime_two_left.mpr ho).disjoint_primeFactors
  unfold uphi
  rw [Nat.factorization_mul (by decide : 2≠0) nz,
    Finsupp.prod_add_index_of_disjoint (by simpa only [Nat.support_factorization] using dis)]
  have unit : (2:ℕ).factorization.prod (fun p e => p^e-1)=1 := by
    simpa only [pow_one,uphi] using uphi_prime_pow (e:=1) Nat.prime_two (by decide)
  rw [unit,one_mul]

theorem oblong_twice_odd {v : ℕ} (ho : Odd v) : oblongMin (2*v)=oblongMin v := by
  unfold oblongMin
  congr 1
  ext m
  change (0 < m ∧ 2*v ∣ m*(m+1)) ↔ (0 < m ∧ v ∣ m*(m+1))
  constructor
  · exact fun h => ⟨h.1,(dvd_mul_left v 2).trans h.2⟩
  · intro h
    exact ⟨h.1,(Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (Nat.even_mul_succ_self m)) h.2⟩

private theorem large_block {v p : ℕ} (hv : 0<v) (hp : p∈v.primeFactors)
    (h2 : p≠2) : 3≤p^v.factorization p := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have le := Nat.le_self_pow (prime.factorization_pos_of_dvd hv.ne' (Nat.dvd_of_mem_primeFactors hp)).ne' p
  have := prime.two_le
  omega

private theorem count_ge_two {v : ℕ} (hv : 1<v) (hn : ¬IsPrimePow v) :
    2 ≤ v.primeFactors.card :=
  Finset.one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hv).mp hn)

private theorem split_once {k : ℕ} (hk : 1<k) (heq : uphi k=oblongMin k)
    (hnot : ¬IsPrimePow k) : ∃ v : ℕ, k=2*v ∧ Odd v := by
  have hbad : ¬∀ p∈k.primeFactors, 3≤p^k.factorization p := by
    exact fun all => (multi_strict hk (count_ge_two hk hnot) all).ne heq.symm
  push Not at hbad
  obtain ⟨p,pm,small⟩ := hbad
  have two : p=2 := by
    by_contra ne
    exact (Nat.not_lt_of_le (large_block (by omega) pm ne)) small
  subst p
  have div := Nat.dvd_of_mem_primeFactors pm
  have nf : ¬4∣k := by
    intro four
    have ev := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : k≠0)).mp
      (show 2^2∣k from four)
    have := Nat.pow_le_pow_right (by decide : 0<2) ev
    omega
  obtain ⟨v,rfl⟩ := div
  refine ⟨v,rfl,Nat.odd_iff.mpr ?_⟩
  omega

theorem classification (k : ℕ) (hk : 1<k) :
    ((uphi k=oblongMin k ∧ InA265128 k) ↔
      ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 2≤e ∧ k=2*p^e) := by
  constructor
  · rintro ⟨heq,notp,notpow,nottwice⟩
    obtain ⟨v,rfl,odd⟩ := split_once hk heq notpow
    have hv : 1<v := by
      by_contra! low
      interval_cases v <;> simp_all [Nat.prime_two]
    have eqv : uphi v=oblongMin v := by rwa [uphi_twice_odd odd,oblong_twice_odd odd] at heq
    have powv : IsPrimePow v := by
      by_contra no
      apply (multi_strict hv (count_ge_two hv no) ?_).ne eqv.symm
      intro p hp
      apply large_block (by omega) hp
      rintro rfl
      have dv := Nat.dvd_of_mem_primeFactors hp
      have := Nat.odd_iff.mp odd
      omega
    obtain ⟨p,e,prime,pos,pe⟩ := (isPrimePow_nat_iff v).mp powv
    have oddp : Odd p := odd.of_dvd_nat (pe ▸ dvd_pow_self p pos.ne')
    have he : 2≤e := by
      by_contra! less
      have one : e=1 := by omega
      rw [one,pow_one] at pe
      exact nottwice ⟨p,prime,by rw [pe]⟩
    exact ⟨p,e,prime,oddp,he,by rw [pe]⟩
  · rintro ⟨p,e,hp,odd,he,rfl⟩
    have ne : e≠0 := by omega
    have vp := Nat.one_lt_pow ne hp.one_lt
    have op : Odd (p^e) := odd.pow
    refine ⟨?_,Nat.not_prime_mul (by decide) vp.ne',?_,?_⟩
    · rw [uphi_twice_odd op,oblong_twice_odd op,uphi_prime_pow hp (by omega),oblong_prime_pow hp (by omega)]
    · intro h
      obtain ⟨q,a,hq,_,eq⟩ := (isPrimePow_nat_iff _).mp h
      have d2 := Nat.prime_two.dvd_of_dvd_pow (eq.symm ▸ dvd_mul_right 2 (p^e))
      have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp d2
      have pd : p∣q^a := eq.symm ▸ (dvd_pow_self p ne).trans (dvd_mul_left (p^e) 2)
      have h1 := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow pd)
      have := Nat.odd_iff.mp odd
      omega
    · rintro ⟨q,hq,h⟩
      have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h
      exact Nat.Prime.not_prime_pow he (eq ▸ hq)

end OMA.A354929

theorem OMA.solution : type_of% @OMA.S_oeis_a354929.main := OMA.A354929.classification
